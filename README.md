# Complete-law identification of a quartic thermal network

This Lean 4.36.0 formalization proves Theorem 1 of Mark Gladden's
*Exact identification and weak-nonlinearity limits of a thermal network
coordinate*, using the included C173 post-critic final manuscript.

For the finite Gibbs-started quartic diffusion in Eqs. (1)–(3), equality
of the stationary unweighted scalar laws on any interval of positive
length is equivalent to equality of dimension and temperature and one
common relabeling of the quartic strengths, total quadratic matrix and
field. The theorem permits repeated strengths and any symmetric real
quadratic matrix. Equality of all finite-dimensional laws specifies
the continuous scalar law. The theorem takes stationary adapted
realizations and independent Gibbs initialization as inputs.

`C173.Palomar.complete_law_identification` is the selected theorem.
`Challenge.lean` contains both the model and the statement.
`Solution.lean` proves it using the same model and the proof library.
The proof develops the exact generator word identity, the quadratic
extractor, and the joint invariant certificate. A pathwise uniqueness
argument transfers the law across separate realizations for the converse.

Build the Solution and axiom audit with `lake build Solution Audit`.
The Comparator selects the theorem with Lean and NanoDa and an empty
definition allowance list. The included manuscript has SHA-256
`f8e93be9c6cf7ea301a54f73581e505f6bf4f102bf8fdcba7f6b9433729ed7a2`.

Research and maintenance by Mark Gladden (VanGogh7777), EQP AI.
AI systems assisted the research and wrote Lean proofs under human direction.
The included manuscript and AbPh-owned code are licensed Apache-2.0.
