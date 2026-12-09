# Fixed-window weak-nonlinearity limits of a thermal network coordinate

The Lean files formalize the selected fixed-window Theorems 4–6 of Mark
Gladden's *Exact identification and weak-nonlinearity limits of a thermal
network coordinate*. The exact adopted post-critic manuscript has SHA-256
`f8e93be9c6cf7ea301a54f73581e505f6bf4f102bf8fdcba7f6b9433729ed7a2`.
The dated verification note explains the scope added after Appendix I was
written.

- [Adopted manuscript](paper/C173_POSTCRITIC_FINAL_20261106.pdf)
- [Dated native verification note](paper/NATIVE_COVERAGE_20261209.md)
- [Same manuscript in the immutable earlier public source](https://github.com/VanGogh7777/c173-lean/blob/bea8a3daae28c0f1068848636218dcfa651613de/paper/c173_manuscript.pdf)

Theorem 4 gives a common finite observed approximation on nonempty regular
graph pairs with the stated bounded-treewidth homomorphism agreement. The
actual density remainders are of order `g^(w+2)` in L² and the unhalved
squared Hellinger integral is of order `g^(2w+4)`. Theorem 5 conditions
the actual centered fourth Rook–Shrikhande path coefficient on the initial
scalar observation, identifies it with the static Hermite expression,
and proves the positive fixed-window Hellinger coefficient. The companion
declarations establish Eq. (30), its static limit and the unit-parameter
coefficients. Theorem 6 constructs a master rectangle at each positive
baseline and fixed positive horizon, then proves that the leading
Hellinger cost over the entire physical search box is the square of the
attained positive three-column Hilbert residual.

The statements use existing Gibbs-started diffusion families with the
literal physical path equation and the stated independent harmonic start.
The model keeps the original observation map and original graph and
coupling parameters. The profile uses square-root-density columns, with
the factor of one half relative to the corresponding likelihood and
score columns as described in the verification note. The scope is the
fixed-window theory. Equation (48), duration-uniform and long-record
consequences, and construction of the input diffusion families are
outside it.

The specialist context is diffusion observation, graph homomorphism
counts and local statistical identification. Dell, Grohe and Rattan
relate finite treewidth homomorphism counts to Weisfeiler–Leman
equivalence. Their result supplies graph-theoretic context for the
hypothesis in Theorem 4. The native proof uses the stipulated
homomorphism agreement to match the finite physical path coefficients.
Dacunha-Castelle and Gassiat give the locally conic statistical context
for projecting out nuisance directions in a singular local model. Here
the checked derivative columns and infimum are specific to the physical
Rook–Shrikhande path comparison.

- [Lovász meets Weisfeiler and Leman](https://doi.org/10.4230/LIPIcs.ICALP.2018.40)
- [Testing in locally conic models, and application to mixture models](https://doi.org/10.1051/ps:1997111)

`src/Challenge.lean` presents the model and seven compared statements.
`src/Solution.lean` imports the native proofs. The Solution uses Lean
4.36.0 with the exact Mathlib and Tau Ceti pins in the Lake lockfile.
The Challenge imports only pinned Mathlib. Mark Gladden directed the
research and maintains the formalization. The manuscript and the metadata
describe AI contributions to the research, proof construction and review.

The AbPh-owned Lean code, manuscript PDF and verification note are released
under Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE). Mathlib and
Tau Ceti retain their respective source notices and license terms.
