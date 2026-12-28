"""Hardened verification runner for emela-web.

Lives inside `verification/` so `emela-ai/tools/evidence.py`'s `snapshot(project)`
hashes the actual verifier implementation alongside the Lean models and sources.
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

WEB_ROOT = Path(__file__).resolve().parents[1]
EMELA_AI = WEB_ROOT.parent / "emela-ai"
sys.path.insert(0, str(EMELA_AI / "tools"))

import catalog  # noqa: E402
import evidence  # noqa: E402
import proofdocs  # noqa: E402

catalog.DEFAULT = (WEB_ROOT, EMELA_AI / "data")
catalog.TARGET = WEB_ROOT / "target"
catalog.TARGET.mkdir(exist_ok=True)
evidence.TOOLS = EMELA_AI / "tools"

BACKENDS = ("js", "native", "wasm")

CASE_DOMAIN_MAP = {
    "normalize_segments": "Router.normalize_segments",
    "resolve": "Router.resolve",
    "page_bounds": "Page.page_bounds",
    "check_window": "Limit.check_window",
}

MUTATIONS = [
    (
        "router_allow_dotdot",
        "src/router.emel",
        r'if seg == "." || seg == ".." || String.contains(seg, "/") || String.contains(seg, "\\") {',
        r'if seg == "." || String.contains(seg, "/") || String.contains(seg, "\\") {',
        "Router.normalize_segments",
    ),
    (
        "router_allow_encoded_slash",
        "src/router.emel",
        r'if seg == "." || seg == ".." || String.contains(seg, "/") || String.contains(seg, "\\") {',
        r'if seg == "." || seg == ".." || String.contains(seg, "\\") {',
        "Router.normalize_segments",
    ),
    (
        "router_keep_empty",
        "src/router.emel",
        'if seg == "" {\n        normalize_loop(rest, acc)',
        'if seg == "__never__" {\n        normalize_loop(rest, acc)',
        "Router.normalize_segments",
    ),
    (
        "router_skip_405",
        "src/router.emel",
        "MethodNotAllowed(canonical_methods(allowed))",
        "NotFound",
        "Router.resolve",
    ),
    (
        "router_skip_first_route",
        "src/router.emel",
        "if spec.method == method {\n            Matched(index, params)",
        "if spec.method == method && index > 0 {\n            Matched(index, params)",
        "Router.resolve",
    ),
    (
        "router_literal_starts_with",
        "src/router.emel",
        "if expected == actual {",
        "if String.starts_with(actual, expected) {",
        "Router.resolve",
    ),
    (
        "page_off_by_one_total_pages",
        "src/page.emel",
        "total_pages = if total == 0 { 0 } else { (total - 1) / limit + 1 }",
        "total_pages = if total == 0 { 0 } else { total / limit + 1 }",
        "Page.page_bounds",
    ),
    (
        "page_allow_zero_page",
        "src/page.emel",
        "if total < 0 || page < 1 || limit < 1 {",
        "if total < 0 || page < 0 || limit < 1 {",
        "Page.page_bounds",
    ),
    (
        "limit_off_by_one_elapsed",
        "src/limit.emel",
        "if elapsed >= window_size {",
        "if elapsed > window_size {",
        "Limit.check_window",
    ),
    (
        "limit_wrong_retry_after",
        "src/limit.emel",
        "retry_after: window_size - elapsed,",
        "retry_after: window_size,",
        "Limit.check_window",
    ),
]


def log(msg: str) -> None:
    print(msg, flush=True)


def run_cmd(args: list[str], cwd: Path = WEB_ROOT, timeout: int = 240) -> str:
    return catalog.output(args, cwd=cwd, timeout=timeout)


def parse_cases(text: str, label: str) -> dict[str, str]:
    parsed: dict[str, str] = {}
    for line in text.splitlines():
        fields = line.split("\t")
        if len(fields) != 2 or not all(fields) or fields[0] in parsed:
            raise ValueError(f"{label}: malformed or duplicate case line: {line[:120]}")
        parsed[fields[0]] = fields[1]
    if not parsed:
        raise ValueError(f"{label}: empty case output")
    return parsed


def compare_cases(reference: dict[str, str], actual: dict[str, str], label: str) -> None:
    if reference.keys() != actual.keys():
        missing = sorted(reference.keys() - actual.keys())[:3]
        extra = sorted(actual.keys() - reference.keys())[:3]
        raise ValueError(f"{label}: key mismatch missing={missing} extra={extra}")
    for key, expected in reference.items():
        if actual[key] != expected:
            raise ValueError(f"{label} · {key}: Lean={expected!r} Emela={actual[key]!r}")


def run_emela_tests(emela: str, root: Path, target: str) -> int:
    text = run_cmd([emela, "test", "--reporter", "agent", "--target", target], cwd=root)
    m = re.search(r"test result: ok\. (\d+) passed; 0 failed; 0 filtered out", text)
    if not m:
        raise ValueError(f"Unexpected test result for {root} ({target}): {text[:500]}")
    count = int(m[1])
    if count < 1:
        raise ValueError(f"Zero tests ran for {root} ({target})")
    return count


def audit_lean(ver_dir: Path, model: str) -> dict[str, str]:
    template = (EMELA_AI / "tools/Audit.lean.in").read_text(encoding="utf-8")
    content = template.replace("__MODEL__", model)
    with TemporaryDirectory(dir=catalog.TARGET) as tmp:
        audit = Path(tmp) / "Audit.lean"
        audit.write_text(content, encoding="utf-8")
        text = run_cmd(
            ["lake", "env", "lean", "-DwarningAsError=true", str(audit)],
            cwd=ver_dir,
            timeout=180,
        )
    theorems: dict[str, str] = {}
    for line in text.splitlines():
        parts = line.split()
        if len(parts) != 4 or parts[0] != "theorem":
            raise ValueError(f"Unexpected Audit.lean output: {line[:160]}")
        _, name, module, lineno = parts
        if not name.startswith(model + ".") or not lineno.isdigit():
            raise ValueError(f"Unexpected theorem entry: {line[:160]}")
        src = Path("verification", *module.split(".")).with_suffix(".lean")
        if not (WEB_ROOT / src).is_file():
            raise ValueError(f"Missing Lean source file: {src}")
        theorems[name] = f"{src.as_posix()}:{lineno}"
    if not theorems:
        raise ValueError("No public Lean theorems found")
    return theorems


def verify_proof_inventory(
    project: catalog.Pome,
    cards: dict[str, dict],
    contract: dict,
    theorems: dict[str, str],
) -> None:
    model = contract["module"]
    covered: dict[str, list[str]] = {}
    referenced: set[str] = set()
    for name, card in cards.items():
        if not name.startswith(project.module + ".") or not card.get("proofs"):
            continue
        project.find_symbol(name)
        for sec in card.get("sections", []):
            if sec not in proofdocs.LINKS:
                raise ValueError(f"{name}: unknown spec section anchor {sec!r}")
        for short in card["proofs"]:
            full = f"{model}.{short}"
            if full not in theorems:
                raise ValueError(f"{name}: missing audited Lean theorem {full}")
            referenced.add(full)
        covered[name.removeprefix(project.module + ".")] = card["proofs"]
    if covered.keys() != contract["cases"].keys():
        raise ValueError(
            f"Proof cards and contract cases differ: {sorted(covered.keys() ^ contract['cases'].keys())}"
        )
    orphaned = sorted(set(theorems.keys()) - referenced)
    if orphaned:
        raise ValueError(f"Audited Lean theorems missing from cards.json: {orphaned}")


def run_mutations(emela: str, reference: dict[str, str]) -> dict[str, list[dict[str, str]]]:
    detected: dict[str, list[dict[str, str]]] = {}
    data_abs = (EMELA_AI / "data").resolve().as_posix()
    for name, rel_path, target, replacement, domain in MUTATIONS:
        with TemporaryDirectory(dir=catalog.TARGET) as tmp:
            copy_root = Path(tmp) / "emela-web"
            shutil.copytree(
                WEB_ROOT,
                copy_root,
                ignore=shutil.ignore_patterns(
                    "target", ".lake", "__pycache__", ".git", "examples"
                ),
            )
            for manifest_rel, old_path in (
                ("Pome.toml", "../emela-ai/data"),
                ("verification/runner/Pome.toml", "../../../emela-ai/data"),
            ):
                manifest = copy_root / manifest_rel
                mtext = manifest.read_text(encoding="utf-8")
                expected_line = f'"github.com/Nyanziba/emela-data" = {{ path = "{old_path}" }}'
                if mtext.count(expected_line) != 1:
                    raise ValueError(
                        f"Mutation {name}: expected emela-data replace line in {manifest_rel}"
                    )
                manifest.write_text(
                    mtext.replace(
                        expected_line,
                        f'"github.com/Nyanziba/emela-data" = {{ path = "{data_abs}" }}',
                        1,
                    ),
                    encoding="utf-8",
                )
            src = copy_root / rel_path
            text = src.read_text(encoding="utf-8")
            if text.count(target) != 1:
                raise ValueError(
                    f"Mutation {name}: target snippet matched {text.count(target)} times in {rel_path}"
                )
            src.write_text(text.replace(target, replacement, 1), encoding="utf-8")
            runner_dir = copy_root / "verification/runner"
            chk = subprocess.run(
                [emela, "check"],
                cwd=runner_dir,
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            if chk.returncode != 0:
                detail = (chk.stderr or chk.stdout).strip()
                raise ValueError(f"Mutation {name} failed to compile: {detail}")
            proc = subprocess.run(
                [emela, "run", "--target", "js"],
                cwd=runner_dir,
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
            if proc.returncode != 0:
                detail = (proc.stderr or proc.stdout).strip()
                raise ValueError(f"Mutation {name} crashed unexpectedly at runtime: {detail}")
            actual = parse_cases(proc.stdout, f"mutation:{name}")
            if actual.keys() != reference.keys():
                missing = sorted(reference.keys() - actual.keys())[:3]
                extra = sorted(actual.keys() - reference.keys())[:3]
                raise ValueError(
                    f"Mutation {name}: changed case key set missing={missing} extra={extra}"
                )
            affected: set[str] = set()
            for k, exp in reference.items():
                if actual[k] != exp:
                    raw_domain = k.split(" ", 1)[0]
                    if raw_domain not in CASE_DOMAIN_MAP:
                        raise ValueError(
                            f"Mutation {name}: unknown domain prefix {raw_domain!r} in {k!r}"
                        )
                    affected.add(CASE_DOMAIN_MAP[raw_domain])
            if affected != {domain}:
                raise ValueError(
                    f"Mutation {name}: expected affected domain {{{domain}}}, got {sorted(affected)}"
                )
            diff_key = next(
                (
                    k
                    for k, exp in reference.items()
                    if CASE_DOMAIN_MAP[k.split(" ", 1)[0]] == domain and actual[k] != exp
                ),
                None,
            )
            if diff_key is None:
                raise ValueError(f"Mutation {name} was NOT caught in domain {domain}!")
            detected.setdefault(domain, []).append(
                {
                    "mutation": name,
                    "target": "js",
                    "input": diff_key,
                    "expected": reference[diff_key],
                    "actual": actual[diff_key],
                }
            )
            log(f"Rejected · {name} · {diff_key} · {reference[diff_key]} vs {actual[diff_key]}")
    return detected


def write_proofs_doc(
    ver_dir: Path,
    version: str,
    theorems: dict[str, str],
    totals: dict[str, int],
    mutations: dict[str, list[dict[str, str]]],
) -> None:
    lines = [
        "# WebProof 形式検証と照合の対応表",
        "",
        f"照合コンパイラ: `{version}` / Lean 4.37.0（`autoImplicit = false`、`warningAsError = true`、外部依存なし）。",
        "",
        "## 検証サマリ",
        "",
        "| 領域 | 照合入力数 | JS 検出誤実装 |",
        "| --- | ---: | ---: |",
    ]
    for domain, count in sorted(totals.items()):
        lines.append(f"| `{domain}` | {count:,} | {len(mutations.get(domain, []))} |")
    lines.append(
        f"| **合計** | **{sum(totals.values()):,}** | **{sum(len(v) for v in mutations.values())}** |"
    )
    lines += [
        "",
        f"監査済み公開定理数: **{len(theorems)}**（使用公理: `Classical.choice`、`Quot.sound`、`propext` のみ）。",
        "",
        "## 公開定理一覧",
        "",
        "| 定理 | 場所 |",
        "| --- | --- |",
    ]
    for name, loc in sorted(theorems.items()):
        rel, lineno = loc.rsplit(":", 1)
        lines.append(f"| `{name}` | [{rel}:{lineno}](../{rel}#L{lineno}) |")
    lines += [
        "",
        "## 意図的誤実装（Mutation）の検出記録",
        "",
        "| 誤実装名 | 領域 | 検出キー | 正しい値 | 誤実装の値 |",
        "| --- | --- | --- | --- | --- |",
    ]
    for domain, items in sorted(mutations.items()):
        for item in items:
            lines.append(
                f"| `{item['mutation']}` | `{domain}` | `{item['input']}` | `{item['expected']}` | `{item['actual']}` |"
            )
    lines.append("")
    out = WEB_ROOT / "docs/PROOFS.md"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text("\n".join(lines), encoding="utf-8")


def run_python_tests(skip_recorded_proof: bool = False) -> None:
    prev = os.environ.get("EMELA_WEB_SKIP_RECORDED_PROOF_TEST")
    try:
        if skip_recorded_proof:
            os.environ["EMELA_WEB_SKIP_RECORDED_PROOF_TEST"] = "1"
        else:
            os.environ.pop("EMELA_WEB_SKIP_RECORDED_PROOF_TEST", None)
        loader = unittest.TestLoader()
        suite = loader.discover(str(WEB_ROOT / "tests"), pattern="test_*.py")
        runner = unittest.TextTestRunner(verbosity=1)
        result = runner.run(suite)
        if not result.wasSuccessful():
            raise RuntimeError("Python tool tests failed")
        log("Tool tests passed" + (" (pre-record)" if skip_recorded_proof else ""))
    finally:
        if prev is None:
            os.environ.pop("EMELA_WEB_SKIP_RECORDED_PROOF_TEST", None)
        else:
            os.environ["EMELA_WEB_SKIP_RECORDED_PROOF_TEST"] = prev


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--quick", action="store_true", help="JS tests and tool tests only (no Lean)")
    mode.add_argument("--target", choices=BACKENDS, help="Verify a single Emela target")
    parser.add_argument("--fresh", action="store_true", help="Run leanchecker --fresh")
    parser.add_argument("--mutations", action="store_true", help="Run mutation tests in temp copies")
    parser.add_argument(
        "--record",
        action="store_true",
        help="Record verification/results.json and docs/PROOFS.md",
    )
    args = parser.parse_args()
    if args.quick and (args.fresh or args.mutations or args.record):
        parser.error("--quick cannot be combined with --fresh, --mutations, or --record")

    emela = catalog.compiler()
    version = run_cmd([emela, "--version"]).strip()
    log(version)
    targets = ("js",) if args.quick else ((args.target,) if args.target else BACKENDS)

    run_python_tests(skip_recorded_proof=bool(args.record))

    for proj in (WEB_ROOT, WEB_ROOT / "examples/std-server", WEB_ROOT / "examples/bun-sqlite"):
        if proj.is_dir():
            run_cmd([emela, "fmt", "--check"], cwd=proj)
            run_cmd([emela, "check"], cwd=proj)

    core_tests: dict[str, int] = {}
    for target in targets:
        n = run_emela_tests(emela, WEB_ROOT, target)
        core_tests[target] = n
        log(f"Web · {target} · {n} tests")

    std_server = WEB_ROOT / "examples/std-server"
    for target in targets:
        n = run_emela_tests(emela, std_server, target)
        log(f"std-server · {target} · {n} tests")
    bun_sqlite = WEB_ROOT / "examples/bun-sqlite"
    n_bun = run_emela_tests(emela, bun_sqlite, "js")
    log(f"bun-sqlite · js · {n_bun} tests")

    eval_out = run_cmd([sys.executable, "-B", "tools/eval_web.py", "--verify-ref"], cwd=WEB_ROOT)
    log(eval_out.strip().splitlines()[-1] if eval_out.strip() else "eval_web --verify-ref ok")

    if args.quick:
        return 0

    ver_dir = WEB_ROOT / "verification"
    project = catalog.Pome.open(WEB_ROOT)
    contract = evidence.contract(project)
    cards = catalog.read_cards(project.cards_file)
    model = contract["module"]
    if not evidence.bound(project):
        raise ValueError(
            "verification/sources.json does not match project.source_hashes(); "
            "review source changes and rebind with evidence.bind(project)"
        )
    fingerprint = evidence.snapshot(project)
    run_cmd([sys.executable, "-B", "verification/bridge.py"], cwd=WEB_ROOT)
    log("Web · Lean build, kernel replay and axiom audit")
    run_cmd(["lake", "build", model], cwd=ver_dir, timeout=360)
    checker_args = ["lake", "env", "leanchecker"]
    if args.fresh:
        checker_args.append("--fresh")
    checker_args.append(model)
    run_cmd(checker_args, cwd=ver_dir, timeout=360)
    theorems = audit_lean(ver_dir, model)
    verify_proof_inventory(project, cards, contract, theorems)

    case_out = run_cmd(["lake", "env", "lean", "--run", "Cases.lean"], cwd=ver_dir, timeout=180)
    reference = parse_cases(case_out, "Cases.lean")
    totals: dict[str, int] = {}
    for key in reference:
        raw_domain = key.split(" ", 1)[0]
        if raw_domain not in CASE_DOMAIN_MAP:
            raise ValueError(f"Cases.lean: unknown domain prefix {raw_domain!r} in {key!r}")
        domain = CASE_DOMAIN_MAP[raw_domain]
        totals[domain] = totals.get(domain, 0) + 1
    if totals != contract["cases"]:
        raise ValueError(f"Case count mismatch: actual={totals} contract={contract['cases']}")
    log(f"{model} · {len(theorems)} theorems, {len(totals)} domains, {len(reference)} cases")

    runner_dir = ver_dir / "runner"
    run_cmd([emela, "fmt", "--check"], cwd=runner_dir)
    run_cmd([emela, "check"], cwd=runner_dir)
    for target in targets:
        actual_text = run_cmd([emela, "run", "--target", target], cwd=runner_dir, timeout=180)
        actual = parse_cases(actual_text, f"runner:{target}")
        compare_cases(reference, actual, target)
        log(f"Runner · {target} · {len(actual)} Lean cases matched")

    faults: dict[str, list[dict[str, str]]] = {}
    if args.mutations:
        faults = run_mutations(emela, reference)

    if args.record:
        evidence.record(
            project,
            fingerprint,
            version,
            list(targets),
            theorems,
            totals,
            core_tests,
            args.fresh,
            faults if args.mutations else None,
        )
        saved = catalog.read_json(ver_dir / "results.json")
        saved_faults = saved["runs"][version].get("counterexamples", {})
        write_proofs_doc(ver_dir, version, theorems, totals, saved_faults)
        log("Recorded verification/results.json and docs/PROOFS.md")
        run_python_tests(skip_recorded_proof=False)

    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as err:
        print(str(err), file=sys.stderr)
        raise SystemExit(1)
