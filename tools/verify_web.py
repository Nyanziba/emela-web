"""Thin wrapper delegating to `verification/verify_impl.py`."""

from __future__ import annotations

import sys
from pathlib import Path

VER_DIR = Path(__file__).resolve().parents[1] / "verification"
sys.path.insert(0, str(VER_DIR))

import verify_impl  # noqa: E402

if __name__ == "__main__":
    raise SystemExit(verify_impl.main())
