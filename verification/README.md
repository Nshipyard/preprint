# Reproduction

Use Lean 4.32.0 with prebuilt Mathlib at revision 81a5d257c8e410db227a6665ed08f64fea08e997. Set LEAN_PROJECT to the absolute path of that initialized Lake project. Run from the repository root:

    python3 -B verification/replay.py --check detection

The v0.5 verification update includes 32 Lean modules. Attainment.lean proves existence of the true maximum and strict separation of the supremum outside the sharp region. The replay checks 126 public theorems together. The receipt contains 94 selected axiom reports. The results concern the stated mathematical model. Experimental applications and priority require separate review.
