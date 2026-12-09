# C173 / MX010-05 — native verification continuation, 9 December 2026

Status: all three selected native headlines pass strict focused Lean builds, the combined saved-source cold and fresh independent joined scientific review. Venue checks are pending. This note records the new coverage; it does not change the manuscript.

The primary source is the unchanged 18-page `C173_POSTCRITIC_FINAL_20261106.pdf`, SHA-256 `f8e93be9c6cf7ea301a54f73581e505f6bf4f102bf8fdcba7f6b9433729ed7a2`. Its Appendix I describes the bounded formalization available when that edition was written. The present continuation checks the selected fixed-window Theorems 4–6, including the physical fixed-window profile interfaces relevant to Theorem 6. Appendix I's separate filtering and entropy gaps are outside this continuation.

## Checked native statements

**Theorem 4.** `C173.Hierarchy.native_regular_hierarchy_theorem4_joint` uses one actual physical graph pair and a common harmonic observed law. It covers arbitrary nonempty finite simple graphs of the same size and common regular degree, with homomorphism agreement for every finite source graph of treewidth at most `w`, represented by a rooted decomposition, `w ≥ 2`. The normalized observed approximation through order `w+1` is common to both graphs; each actual density has an L² remainder of order `g^(w+2)`. The actual unhalved squared Hellinger integral is bounded by `C g^(2w+4)`. The fixed observation window can be any positive length. Disconnected graphs, degree zero and one-site graphs are included. The finite geometric normalization can contain higher powers; the statement does not identify two infinite series.

**Theorem 5.** `C173.RookPath.actual_rook_shrikhande_theorem5` binds the actual centered fourth path coefficient `q₄` to its initial observation on the same common harmonic law `Q`:

\[
\mathbb E_Q[q_4\mid Y_0]
 = (T/\alpha^2)^4 F_{\kappa/\alpha}
   \left(Y_0/\sqrt{16T/\alpha}\right).
\]

The equality holds between the actual L² classes, and the initial coefficient's norm is bounded by the path coefficient's norm. For the actual Rook and Shrikhande observed path laws, the unhalved Hellinger integral divided by `g^8` tends to `∫q₄² dQ / 4 > 0`. The static Eq. (30) expansion and coefficient are also checked. At `α = κ = T = 1`, the coefficients of `H₂(y/4)` and `H₄(y/4)` are `8/307546875` and `1/205031250`. The static squared Hellinger divided by `g^8` tends to `91/189170160644531250`.

**Theorem 6.** `C173.Call47.nativeProfile_actual_theorem6` takes arbitrary positive trap, spring, temperature and fixed window, together with the original physical path families. It constructs a valid master rectangle and clock margin internally. For every sufficiently small fixed physical search box about the baseline, its cost is the infimum over every competing triple in that box. The competitors may depend arbitrarily on the coupling. The scaled infimum tends to the square of the attained, strictly positive three-column Hilbert residual minimum, with the corresponding eventual positive lower bound. Attainment here concerns the linear Hilbert residual, not a minimizer of the nonlinear cost. No numerical box certificate, fitted competitor path, Taylor expansion, optimizer or nonspan certificate is supplied as a premise.

## Root coordinates and the printed quarter factor

The native profile theorem uses the actual normalized square-root density jets. Write `F = exp((J(a) + uL₁(a,k) + u²L₂(a,k) + …)/2)` using the manuscript's coefficient conventions. Here `J` is independent of `k`; at the baseline `F = 1` and `J_a = Sα`. With `vκ` the dark-variance derivative, the native columns at that baseline are

\[
q=q_4/2,\quad A=S_\alpha/2,\quad U_0=S_g/2,\quad
K_{\rm root}=F_{uuk}/2-3v_\kappa F_{ua}.
\]

The coefficient conversion is

\[
\begin{aligned}
K_{\rm root}
&=\tfrac12(L_2)_k+\tfrac14 L_1(L_1)_k
 -3v_\kappa\bigl(\tfrac12(L_1)_a+\tfrac14S_\alpha L_1\bigr)\\
&=\tfrac12\bigl((L_2)_k-3v_\kappa(L_1)_a\bigr)
 =K_{\rm paper}/2,
\end{aligned}
\]

using `(L₁)k = 3vκ Sα`. The supporting native readbacks are `native_spring_common_root_L2_and_first_score`, `native_spring_common_observed_second_log`, `nativeProfile_E2_trap_root_word`, `nativeProfile_E1_score_shear` and `nativeProfile_darkVariance_spring_deriv`. `C173.SpringProfile.spring_product_cancellation` checks the last algebraic cancellation. This identifies the native residual square with the manuscript's quarter of the residual square in its three score columns. The formal headline exposes the root-column expression; this note does not claim a separately exported, single Lean identity for the entire log-coordinate conversion.

## Model inputs and remaining scope

The hypotheses are the original Gibbs-started diffusion records, their literal drift/noise/path equation and the stated independent harmonic initialization. They are inputs representing the physical experiments. The continuation does not claim an unconditional Lean construction of every such diffusion family from bare scalar parameters.

The nonlinear duration-uniform Eq. (48), the operational single-long-record conclusion, and additional DRE5 stochastic results remain outside these selected theorems. Passing Lean verifies these formal statements under their hypotheses; it does not certify novelty or physical realizability.

The preserved focused receipts are `theorem4-joint-20261209`, `theorem5-joint-20261209` and `theorem6-joint-20261209` under `checks/C173_ROUND3_INTEGRATION_20261206`. The combined `ALL_SAVED_MODULES` run is `cases/C173/checks/runs/20261209T204829Z-qqfz8eft`: all 564 inputs compiled with warnings as errors and zero reuse, all 608 axiom audits passed, and all 218 scientific source pins matched before and after. Elapsed time was 1601.611477 seconds. The 564 inputs include 58 unchanged upstream dependency rebuilds, which receive no new scientific credit. The final source manifest is `8e477040c8d8e804e3991af050a212a5021dc101d3a0b1b8d44e8b5438565cad`. Fresh independent review is retained in `cases/C173/checks/FINAL_JOINED_SCIENTIFIC_REVIEW_20261209.md`. Venue-stage receipts will be added after those gates finish. Public operations belong to AOS.

Copyright 2026 AbPh contributors. Released under Apache-2.0. Original third-party notices and source credits remain applicable.
