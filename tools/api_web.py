"""AI-friendly API lookup and structured diagnostics CLI for emela-web."""

from __future__ import annotations

import sys
from pathlib import Path

WEB_ROOT = Path(__file__).resolve().parents[1]
EMELA_AI = WEB_ROOT.parent / "emela-ai"
sys.path.insert(0, str(EMELA_AI / "tools"))

import catalog  # noqa: E402
import evidence  # noqa: E402
import search  # noqa: E402

catalog.DEFAULT = (WEB_ROOT, EMELA_AI / "data")
catalog.TARGET = WEB_ROOT / "target"
catalog.TARGET.mkdir(exist_ok=True)
evidence.TOOLS = EMELA_AI / "tools"

if __name__ == "__main__":
    raise SystemExit(search.main())
