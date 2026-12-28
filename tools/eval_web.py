"""6-task paired A/B benchmark harness for emela-web backend endpoints.

Note: grading untrusted candidate code requires OS-level sandboxing in addition
to `_check_web_policy`'s static import allowlist.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

WEB_ROOT = Path(__file__).resolve().parents[1]
EMELA_AI = WEB_ROOT.parent / "emela-ai"
sys.path.insert(0, str(EMELA_AI / "tools"))

import catalog  # noqa: E402
import eval_ab  # noqa: E402

catalog.DEFAULT = (WEB_ROOT, EMELA_AI / "data")
catalog.TARGET = WEB_ROOT / "target"
catalog.TARGET.mkdir(exist_ok=True)

DEFAULT_TASKS = WEB_ROOT / "bench/web_tasks.json"


def _write_web_pome(folder: Path, code: str) -> None:
    manifest = (
        '[pome]\n'
        'name = "github.com/local/candidate"\n'
        'version = "0.1.0"\n'
        'emela = "0.29.2"\n'
        '\n'
        '[dependencies]\n'
        '"github.com/Nyanziba/emela-web" = "v0.1.0"\n'
        '"github.com/Nyanziba/emela-data" = "v0.2.0"\n'
        '\n'
        '[replace]\n'
        f'"github.com/Nyanziba/emela-web" = {{ path = "{WEB_ROOT.as_posix()}" }}\n'
        f'"github.com/Nyanziba/emela-data" = {{ path = "{(EMELA_AI / "data").as_posix()}" }}\n'
    )
    (folder / "Pome.toml").write_text(manifest, encoding="utf-8")
    src = folder / "src"
    src.mkdir(exist_ok=True)
    (src / "lib.emel").write_text(eval_ab._with_trailing_newline(code), encoding="utf-8")


_WEB_ALLOWED_IMPORTS = frozenset(
    {
        "Std.Dynamic",
        "Std.Dynamic.Number",
        "Std.Json",
        "Std.Http.Request",
        "Std.Http.Response",
        "Std.Map",
        "Std.Set",
        "Std.Array",
        "Std.List",
        "Std.Option",
        "Std.Result",
        "Std.Int",
        "Std.Int64",
        "Std.String",
        "Std.Bool",
        "Std.Char",
        "Std.Clock",
        "Std.Instant",
        "Std.State",
        "Std.Task",
        "Std.Semaphore",
        "Web",
        "Web.Router",
        "Web.Page",
        "Web.Limit",
        "Web.Auth",
        "Web.Log",
        "Web.TestClient",
        "Data",
        "Data.JsonLines",
        "Data.Contract",
        "Lib",
    }
)
_WEB_IMPORT_RE = re.compile(
    r"\bimport\s+([A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*)(\.\{[^}]*\})?"
)
_WEB_FORBIDDEN_RE = re.compile(
    r"\bStd\.(?:FileSystem|Process|Env|Tcp)\b"
    r"|\bStd\.Http\.(?:SystemHttp|Http|send|get|post|serve|request|Client)\b"
    r"|@(?:external|intrinsic|entry)\b"
)


def _check_web_policy(code: str) -> str | None:
    stripped = eval_ab._strip_comments(code)
    normalized = re.sub(r"\s*\.\s*", ".", stripped)
    for im in _WEB_IMPORT_RE.finditer(normalized):
        module = im.group(1)
        if module not in _WEB_ALLOWED_IMPORTS:
            return f"Policy violation: import `{module}` is not in the web allowlist"
    m = _WEB_FORBIDDEN_RE.search(normalized)
    if m:
        return f"Policy violation: forbidden capability or attribute `{m.group(0)}`"
    return None


def grade_web_solution(emela: str, task: dict, code: str, mode: str) -> dict:
    policy_err = _check_web_policy(code)
    if policy_err:
        return eval_ab._result_dict(
            task["id"], mode, "compile", False, False, False, feedback=policy_err
        )
    eta_flag = False
    code_tests = eval_ab._count_test_fns(code)
    with TemporaryDirectory(prefix="emela-web-eval-") as tmp:
        folder = Path(tmp)
        _write_web_pome(folder, code)
        inst = eval_ab._run_subprocess([emela, "pome", "install"], cwd=folder)
        if inst["infra_error"] or inst["timed_out"] or inst["returncode"] != 0:
            return eval_ab._result_dict(
                task["id"],
                mode,
                "infra",
                False,
                False,
                False,
                feedback=eval_ab._combine_streams(inst["stdout"], inst["stderr"]),
                infra_error=True,
            )
        (
            compile_ok,
            compile_out,
            codes,
            compile_timed_out,
            compile_infra,
            eta_flag,
        ) = eval_ab._check_compile(emela, folder, mode, projects=catalog.select())
        if compile_infra:
            return eval_ab._result_dict(
                task["id"], mode, "infra", False, False, False, feedback=compile_out, infra_error=True
            )
        if not compile_ok:
            out = eval_ab._result_dict(
                task["id"],
                mode,
                "compile",
                False,
                False,
                False,
                feedback=compile_out,
                error_codes=codes,
                timed_out=compile_timed_out,
            )
            out["explicit_type_args"] = eta_flag
            return out

        test_dir = folder / "test"
        test_dir.mkdir(exist_ok=True)
        pub_key = "public_test_enhanced" if mode == "enhanced" else "public_test_baseline"
        pub_src = task[pub_key]
        (test_dir / "public_test.emel").write_text(
            eval_ab._with_trailing_newline(pub_src), encoding="utf-8"
        )
        pub = eval_ab._run_subprocess(
            [emela, "test", "--target", "js", "--reporter", "agent", "."], cwd=folder
        )
        pub_raw = eval_ab._strip_ansi(eval_ab._combine_streams(pub["stdout"], pub["stderr"], truncate=False))
        if pub["infra_error"]:
            out = eval_ab._result_dict(
                task["id"],
                mode,
                "infra",
                True,
                False,
                False,
                feedback=eval_ab._truncate_text(pub_raw),
                infra_error=True,
            )
            out["hidden_feedback"] = ""
            out["explicit_type_args"] = eta_flag
            return out
        pub_expected = eval_ab._count_test_fns(pub_src)
        public_ok = (not pub["timed_out"]) and pub["returncode"] == 0 and eval_ab._parse_test_ok(
            pub_raw, expected_min=max(1, pub_expected), expected_exact=pub_expected + code_tests
        )

        (test_dir / "public_test.emel").unlink()
        hid_src = task["hidden_test"]
        (test_dir / "hidden_test.emel").write_text(
            eval_ab._with_trailing_newline(hid_src), encoding="utf-8"
        )
        hid = eval_ab._run_subprocess(
            [emela, "test", "--target", "js", "--reporter", "agent", "."], cwd=folder
        )
        hid_raw = eval_ab._strip_ansi(eval_ab._combine_streams(hid["stdout"], hid["stderr"], truncate=False))
        if hid["infra_error"]:
            out = eval_ab._result_dict(
                task["id"],
                mode,
                "infra",
                True,
                public_ok,
                False,
                feedback="" if public_ok else eval_ab._truncate_text(pub_raw),
                infra_error=True,
            )
            out["hidden_feedback"] = eval_ab._truncate_text(hid_raw)
            out["explicit_type_args"] = eta_flag
            return out
        hid_expected = eval_ab._count_test_fns(hid_src)
        hidden_ok = (not hid["timed_out"]) and hid["returncode"] == 0 and eval_ab._parse_test_ok(
            hid_raw, expected_min=max(1, hid_expected), expected_exact=hid_expected + code_tests
        )

        if eval_ab.is_pass(True, public_ok, hidden_ok):
            stage = "pass"
        elif not public_ok:
            stage = "public"
        else:
            stage = "hidden"
        out = eval_ab._result_dict(
            task["id"],
            mode,
            stage,
            True,
            public_ok,
            hidden_ok,
            feedback="" if public_ok else eval_ab._truncate_text(pub_raw),
            timed_out=bool(pub["timed_out"] or hid["timed_out"]),
        )
        out["hidden_feedback"] = "" if hidden_ok else eval_ab._truncate_text(hid_raw)
        out["explicit_type_args"] = eta_flag
        return out


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-ref", action="store_true")
    parser.add_argument("--tasks", default=str(DEFAULT_TASKS))
    args = parser.parse_args()
    tasks = eval_ab.load_tasks(args.tasks)
    if args.verify_ref:
        emela = catalog.compiler()
        ok = True
        passed = 0
        total = 0
        for task in tasks:
            for mode in eval_ab.MODES:
                total += 1
                res = grade_web_solution(emela, task, task["reference_solution"], mode)
                status = "PASS" if res["stage"] == "pass" else f"FAIL ({res['stage']})"
                print(f"{task['id']} [{mode}]: {status}")
                if res["stage"] == "pass":
                    passed += 1
                else:
                    ok = False
                    if res["feedback"]:
                        print(res["feedback"], file=sys.stderr)
        print(f"Verified {passed}/{total} web benchmark reference runs")
        return 0 if ok else 1
    parser.error("Specify --verify-ref")
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
