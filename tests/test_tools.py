"""Unit tests for emela-web CLI, cards, diagnostics, bridge, and A/B harness."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

WEB_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(WEB_ROOT / "tools"))

import api_web  # noqa: E402
import eval_web  # noqa: E402


def _read_raw(path: Path) -> str:
    with path.open("r", encoding="utf-8", newline="") as fp:
        return fp.read()


class WebToolTests(unittest.TestCase):
    def test_cards_valid_and_generic_call_hints_present(self):
        cards = api_web.catalog.read_cards(WEB_ROOT / "cards.json")
        self.assertGreaterEqual(len(cards), 60)
        for name in ("Web.read_json", "Web.read_jsonl", "Web.TestClient.decode_json"):
            self.assertIn("call", cards[name])
            self.assertIn("omit [A]", cards[name]["call"])

    def test_api_lookup_and_brief_call_hint(self):
        proc = subprocess.run(
            [str(WEB_ROOT / "api"), "Web.read_json", "--brief"],
            cwd=WEB_ROOT,
            capture_output=True,
            text=True,
            timeout=60,
            check=True,
        )
        self.assertIn("call:", proc.stdout)
        self.assertIn("omit [A]", proc.stdout)

        jp = subprocess.run(
            [str(WEB_ROOT / "api"), "ページネーション", "--hint"],
            cwd=WEB_ROOT,
            capture_output=True,
            text=True,
            timeout=60,
            check=True,
        )
        self.assertIn("Web.Page.page_bounds", jp.stdout)

    def test_api_check_detects_explicit_type_args(self):
        code = (
            "import Std.Http.Request.{Request}\n"
            "import Web\n"
            "import Web.{HttpError}\n"
            "pub fn f(req: Request) -> Int fails HttpError {\n"
            "  Web.read_json[Int](req)\n"
            "}\n"
        )
        proc = subprocess.run(
            [str(WEB_ROOT / "api"), "check", "-", "--json"],
            cwd=WEB_ROOT,
            input=code,
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        self.assertNotEqual(proc.returncode, 0)
        payload = json.loads(proc.stdout)
        self.assertFalse(payload["ok"])
        diag = payload["diagnostics"][0]
        self.assertEqual(diag["code"], "E1109")
        self.assertEqual(diag["detail"]["kind"], "explicit_type_args")
        self.assertEqual(diag["repairs"][0]["action"], "omit_type_args")

    def test_eval_tasks_schema(self):
        data = json.loads((WEB_ROOT / "bench/web_tasks.json").read_text(encoding="utf-8"))
        self.assertEqual(data["version"], 1)
        self.assertEqual(len(data["tasks"]), 6)

    def test_eval_web_policy_filters_capabilities(self):
        blocked_samples = [
            "import Std.FileSystem\npub fn f() -> Int { 0 }\n",
            "import Std . Env\npub fn f() -> Int { 0 }\n",
            "import Std . { Process }\npub fn f() -> Int { 0 }\n",
            "import Std.Tcp\npub fn f() -> Int { 0 }\n",
            "import Std.Http\npub fn f() -> Int { 0 }\n",
            "import Std.Http.{send}\npub fn f() -> Int { 0 }\n",
            "import Std.Http.{serve}\npub fn f() -> Int { 0 }\n",
            "import Std.Http.SystemHttp\npub fn f() -> Int { 0 }\n",
            "import Bun.Sqlite\npub fn f() -> Int { 0 }\n",
            "pub fn f() -> Int { Std.Http.send(x) }\n",
            "@external(\"js\", \"foo\")\npub fn f() -> Int { 0 }\n",
            "@intrinsic(\"bar\")\npub fn f() -> Int { 0 }\n",
            "@entry(Http.serve)\npub fn f() -> Int { 0 }\n",
        ]
        for sample in blocked_samples:
            with self.subTest(sample=sample.strip()):
                self.assertIsNotNone(eval_web._check_web_policy(sample))

        allowed_samples = [
            "import Std.Http.Request.{Get, Request}\nimport Std.Http.Response.{Response}\n",
            "import Web\nimport Web.Router\nimport Web.Limit.{RateLimiter}\n",
            "# Std.FileSystem in a comment is allowed\n## @external doc comment\npub fn f() -> Int { 0 }\n",
        ]
        for sample in allowed_samples:
            with self.subTest(sample=sample.strip()):
                self.assertIsNone(eval_web._check_web_policy(sample))

    def test_bridge_extract_and_fail_closed(self):
        sys.path.insert(0, str(WEB_ROOT / "verification"))
        import bridge  # noqa: E402

        router_src = _read_raw(WEB_ROOT / "src/router.emel")
        page_src = _read_raw(WEB_ROOT / "src/page.emel")
        limit_src = _read_raw(WEB_ROOT / "src/limit.emel")
        extracted = _read_raw(WEB_ROOT / "verification/WebProof/Extracted.lean")
        self.assertEqual(bridge.extract(router_src, page_src, limit_src), extracted)

        with self.assertRaises(ValueError):
            bridge.extract("import Evil.Mod\n" + router_src, page_src, limit_src)
        with self.assertRaises(ValueError):
            bridge.extract("import Std\n" + router_src, page_src, limit_src)
        with self.assertRaises(ValueError):
            bridge.extract(router_src, page_src + "\nfn page_bounds() -> Int { 0 }\n", limit_src)
        with self.assertRaises(ValueError):
            bridge.extract(
                router_src + "\nfn resolve(specs: List[Int]) -> Int { 0 }\n", page_src, limit_src
            )
        with self.assertRaises(ValueError):
            bridge.extract(
                router_src,
                page_src.replace(
                    "pub fn page_bounds(total: Int, page: Int, limit: Int) -> PageMeta fails InvalidPage",
                    "pub fn page_bounds(total: Int, page: Int, limit: Int, extra: Int) -> PageMeta fails InvalidPage",
                    1,
                ),
                limit_src,
            )
        with self.assertRaises(ValueError):
            bridge.extract(
                router_src,
                page_src,
                limit_src.replace("if elapsed >= window_size {", "if elapsed > window_size {", 1),
            )
        with self.assertRaises(ValueError):
            bridge.extract(
                router_src.replace(
                    r'if seg == "." || seg == ".." || String.contains(seg, "/") || String.contains(seg, "\\") {',
                    r'if seg == "." || String.contains(seg, "/") || String.contains(seg, "\\") {',
                    1,
                ),
                page_src,
                limit_src,
            )
        # Triple-quoted decoy hiding a real function + selective shadow import
        hidden_fn = router_src.replace(
            "fn contains_method(",
            'const _decoy = """\nfn contains_method(',
            1,
        ).replace(
            "fn canonical_methods(",
            '"""\nfn canonical_methods(',
            1,
        )
        with self.assertRaises(ValueError):
            bridge.extract("import Lib.{contains_method}\n" + hidden_fn, page_src, limit_src)
        with self.assertRaises(ValueError):
            bridge.extract(router_src, "import Data.{page_bounds}\n" + page_src, limit_src)
        # Bridged data/error field type drift must fail closed
        with self.assertRaises(ValueError):
            bridge.extract(
                router_src,
                page_src.replace("total_pages: Int,", "total_pages: Int64,", 1),
                limit_src,
            )
        # CRLF tampering in Extracted.lean must fail closed
        with TemporaryDirectory() as tmp:
            crlf_path = Path(tmp) / "Extracted.lean"
            with crlf_path.open("w", encoding="utf-8", newline="") as fp:
                fp.write(extracted.replace("\n", "\r\n"))
            with self.assertRaises(SystemExit):
                bridge.compare(crlf_path, extracted, write=False)

    def test_verify_impl_is_in_snapshot_and_checks_inventory(self):
        sys.path.insert(0, str(WEB_ROOT / "verification"))
        import verify_impl  # noqa: E402

        project = api_web.catalog.Pome.open(WEB_ROOT)
        self.assertTrue((project.verification / "verify_impl.py").is_file())
        contract = api_web.evidence.contract(project)
        cards = api_web.catalog.read_cards(project.cards_file)
        res_path = project.verification / "results.json"
        if res_path.is_file() and os.environ.get("EMELA_WEB_SKIP_RECORDED_PROOF_TEST") != "1":
            theorems = api_web.catalog.read_json(res_path)["theorems"]
            verify_impl.verify_proof_inventory(project, cards, contract, theorems)
            trimmed = dict(theorems)
            trimmed.pop("WebProof.check_window_bounds")
            with self.assertRaises(ValueError):
                verify_impl.verify_proof_inventory(project, cards, contract, trimmed)
        else:
            all_names = {
                f"{contract['module']}.{short}": "verification/WebProof/Path.lean:1"
                for card in cards.values()
                for short in card.get("proofs", [])
            }
            verify_impl.verify_proof_inventory(project, cards, contract, all_names)
            all_names.pop("WebProof.check_window_bounds")
            with self.assertRaises(ValueError):
                verify_impl.verify_proof_inventory(project, cards, contract, all_names)

    def test_api_proof_reports_verified_models(self):
        if os.environ.get("EMELA_WEB_SKIP_RECORDED_PROOF_TEST") == "1":
            self.skipTest("pre-record run")
        has_results = (WEB_ROOT / "verification/results.json").is_file()
        targets = (
            "Web.Router.normalize_segments",
            "Web.Router.resolve",
            "Web.Page.page_bounds",
            "Web.Limit.check_window",
        )
        checked = targets if has_results else ("Web.Page.page_bounds",)
        for name in checked:
            with self.subTest(name=name):
                proc = subprocess.run(
                    [str(WEB_ROOT / "api"), name, "--proof"],
                    cwd=WEB_ROOT,
                    capture_output=True,
                    text=True,
                    timeout=60,
                    check=True,
                )
                if has_results:
                    self.assertIn("Lean model ·", proc.stdout)
                    self.assertNotIn("未検証", proc.stdout)
                    self.assertNotIn("要照合", proc.stdout)
                    self.assertIn("反例 (js)", proc.stdout)


if __name__ == "__main__":
    unittest.main()
