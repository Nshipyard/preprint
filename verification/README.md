# Reproduction

Use Lean 4.32.0 with prebuilt Mathlib at revision 81a5d257c8e410db227a6665ed08f64fea08e997. Set LEAN_PROJECT to the absolute path of that initialized Lake project. Run from the repository root:

    python3 -B verification/replay.py --check detection
