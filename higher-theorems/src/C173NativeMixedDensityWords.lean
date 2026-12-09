/-
Copyright (c) 2026 AbPh contributors. Released under Apache 2.0.
-/
module

public import C173FixedWindowModel
public import C173NativeMixedActionHessian
public import C173NativeNormalizedDirectionalScore
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-! # Actual mixed-word derivatives of the native full-path B5 likelihood -/
@[expose] public section
noncomputable section

open Set
open MeasureTheory

namespace C173.Call47
open Pathwise RootDensity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]



/-- The original Gibbs partition is strictly positive at every physical
graph coordinate with positive trap and nonnegative spring and quartic. -/
theorem nativeGraphMixedPartitionJet_nil_pos {T : ℝ} (hT : 0 < T) (θ : NativeGraphParams)
    (ha : 0 < θ.1) (hk : 0 ≤ θ.2.1) (hu : 0 ≤ θ.2.2) :
    0 < nativeGraphMixedPartitionJet G T [] θ := by
  have h := native_graph_affine_partition_pos_and_derivative G hT ha
    (convex_singleton (0 : ℝ)) (mem_singleton 0)
    (a := θ.1) (k := θ.2.1) (u := θ.2.2) (da := 0) (dk := 0) (du := 0)
    (fun _ _ ↦ by simpa only [mul_zero,add_zero] using ⟨le_rfl,hk,hu⟩)
  simpa only [nativeGraphMixedPartitionJet_nil,zero_mul,add_zero] using h.1

/-- The exact signed quotient rule for a mixed Gibbs partition ratio. -/
theorem nativeGraphPartitionRatio_segment_deriv {T amin : ℝ}
    (hT : 0 < T) (ha : 0 < amin) (w : List NativeGraphParams) {s : Set ℝ} (hs : Convex ℝ s)
    (a v : NativeGraphParams) {t : ℝ} (ht : t ∈ s)
    (hBox : ∀ z ∈ s, amin ≤ (a+z • v).1 ∧ 0 ≤ (a+z • v).2.1 ∧ 0 ≤ (a+z • v).2.2) :
    HasDerivWithinAt (fun z : ℝ ↦ nativeGraphPartitionRatio G T w (a+z • v))
      (nativeGraphPartitionRatio G T (v::w) (a+t • v)-
        nativeGraphPartitionRatio G T w (a+t • v)*nativeGraphPartitionRatio G T [v] (a+t • v)) s t := by
  obtain ⟨h₁,h₂,h₃⟩ := hBox t ht
  have hp := nativeGraphMixedPartitionJet_nil_pos G hT (a+t • v) (ha.trans_le h₁) h₂ h₃
  have hd := nativeGraphMixedPartitionJet_segment_deriv G hT ha w hs a v ht hBox
  have hb := nativeGraphMixedPartitionJet_segment_deriv G hT ha [] hs a v ht hBox
  apply (hd.fun_div hb hp.ne').congr_deriv
  unfold nativeGraphPartitionRatio
  field_simp [hp.ne']

private theorem action_cross_self {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (T : ℝ) (v : NativeGraphParams) :
    nativeGraphActionCross G hH p T v v =
      2*mixedActionQuadraticScore (harmonicGraphMatrix G v.1 v.2.1)
        T v.2.2 H (extendPath hH p) := by
  simp only [nativeGraphActionCross,mixedActionQuadraticScore,pow_two]
  ring

/-- The exact signed action differentiates to its physical chart slope
on any affine segment. Only the polynomial action, not a probability
model for nonphysical parameters, is used outside the physical chart. -/
theorem nativeGraphFullAction_segment_deriv {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (K₀ : ι → ι → ℝ) {T : ℝ} (hT : 0 < T) (a v : NativeGraphParams) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun z : ℝ ↦ nativeGraphFullAction G hH p K₀ T (a+z • v))
      (nativeGraphActionSlope G hH p K₀ T (a+t • v) v) s t := by
  let L := nativeGraphActionSlope G hH p K₀ T a v
  let Q := mixedActionQuadraticScore (harmonicGraphMatrix G v.1 v.2.1) T v.2.2 H (extendPath hH p)
  have hl : HasDerivWithinAt (fun z ↦ nativeGraphFullAction G hH p K₀ T a+z*L) L s t := by
    simpa only [id_eq,one_mul] using
      ((hasDerivWithinAt_id t s).mul_const L).const_add (nativeGraphFullAction G hH p K₀ T a)
  have hq : HasDerivWithinAt (fun z ↦ z^2*Q) (2*t*Q) s t := by
    simpa only [Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,one_mul,mul_one] using
      ((hasDerivWithinAt_id t s).pow 2).mul_const Q
  have hfun (z : ℝ) : nativeGraphFullAction G hH p K₀ T (a+z • v) =
      nativeGraphFullAction G hH p K₀ T a+z*L+z^2*Q := by
    have hmat : harmonicGraphMatrix G (a+z • v).1 (a+z • v).2.1 =
        affineStiffness (harmonicGraphMatrix G a.1 a.2.1) (harmonicGraphMatrix G v.1 v.2.1) z :=
      (harmonicGraphMatrix_affine G a.1 a.2.1 v.1 v.2.1 z).symm
    have hu : (a+z • v).2.2 = a.2.2+z*v.2.2 := rfl
    unfold nativeGraphFullAction
    rw [hmat,hu]
    exact mixedFullAction_affine_exact hH p K₀ (harmonicGraphMatrix G a.1 a.2.1)
      (harmonicGraphMatrix G v.1 v.2.1) hT a.2.2 v.2.2 z
  apply ((hl.fun_add hq).congr (fun z _ ↦ hfun z) (hfun t)).congr_deriv
  rw [nativeGraphActionSlope_affine_cross,action_cross_self]
  unfold L Q
  ring

/-- The original normalized B5 density differentiates along the
physical segment as (R(L_v-Z_v/Z_
arnothing)). -/
theorem nativeGraphPathDensity_segment_deriv {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (K₀ : ι → ι → ℝ) {T amin : ℝ} (hT : 0 < T) (ha : 0 < amin) {s : Set ℝ}
    (hs : Convex ℝ s) (a v : NativeGraphParams) {t : ℝ} (ht : t ∈ s)
    (hBox : ∀ z ∈ s, amin ≤ (a+z • v).1 ∧ 0 ≤ (a+z • v).2.1 ∧ 0 ≤ (a+z • v).2.2) :
    HasDerivWithinAt (fun z : ℝ ↦ nativeGraphPathDensity G hH p K₀ T (a+z • v))
      (nativeGraphPathDensity G hH p K₀ T (a+t • v) *
        (nativeGraphActionSlope G hH p K₀ T (a+t • v) v-
          nativeGraphPartitionRatio G T [v] (a+t • v))) s t := by
  let Z (z : ℝ) := nativeGraphMixedPartitionJet G T [] (a+z • v)
  let Zd := nativeGraphMixedPartitionJet G T [v] (a+t • v)
  let Z₀ := gibbsNormalizer 0 0 K₀ T
  let A (z : ℝ) := nativeGraphFullAction G hH p K₀ T (a+z • v)
  let L := nativeGraphActionSlope G hH p K₀ T (a+t • v) v
  obtain ⟨h₁,h₂,h₃⟩ := hBox t ht
  have hp : 0 < Z t := nativeGraphMixedPartitionJet_nil_pos G hT (a+t • v) (ha.trans_le h₁) h₂ h₃
  have hZ : HasDerivWithinAt Z Zd s t :=
    nativeGraphMixedPartitionJet_segment_deriv G hT ha [] hs a v ht hBox
  have hA : HasDerivWithinAt A L s t := nativeGraphFullAction_segment_deriv G hH p K₀ hT a v s t
  have hQ := ((hasDerivWithinAt_const t s Z₀).fun_div hZ hp.ne').fun_mul hA.exp
  have hFn (z : ℝ) : nativeGraphPathDensity G hH p K₀ T (a+z • v) =
      (Z₀/Z z)*Real.exp (A z) := by
    simp only [nativeGraphPathDensity,mixedFullStatePathDensityReal,Z,nativeGraphMixedPartitionJet_nil,Z₀,
      A,nativeGraphFullAction]
  apply (hQ.congr (fun z _ ↦ hFn z) (hFn t)).congr_deriv
  rw [hFn]
  change ((0*Z t-Z₀*Zd)/(Z t)^2)*Real.exp (A t)+(Z₀/Z t)*(Real.exp (A t)*L) =
    (Z₀/Z t)*Real.exp (A t)*(L-Zd/Z t)
  field_simp [hp.ne']; ring


namespace NativeMixedScorePoly




/-- The declared polynomial derivation gives the actual scalar segment
derivative under the precise slope and partition quotient rules. -/
theorem eval_hasDerivWithinAt (p : NativeMixedScorePoly) (v : NativeGraphParams)
    {s : Set ℝ} {t : ℝ} {L : ℝ → NativeGraphParams → ℝ}
    {C : NativeGraphParams → NativeGraphParams → ℝ} {Z : ℝ → List NativeGraphParams → ℝ}
    (hL : ∀ w, HasDerivWithinAt (fun z ↦ L z w) (C w v) s t)
    (hZ : ∀ w, HasDerivWithinAt (fun z ↦ Z z w) (Z t (v::w)-Z t w*Z t [v]) s t) :
    HasDerivWithinAt (fun z ↦ p.eval (L z) C (Z z)) ((p.diff v).eval (L t) C (Z t)) s t := by
  induction p with
  | coeff c => exact hasDerivWithinAt_const t s c
  | slope w => exact hL w
  | cross w u => exact hasDerivWithinAt_const t s (C w u)
  | ratio w => exact hZ w
  | neg _ hp => exact hp.fun_neg
  | add _ _ hp hq => exact hp.fun_add hq
  | mul _ _ hp hq => exact hp.fun_mul hq

end NativeMixedScorePoly


/-- Genuine mixed full-path likelihood derivative: a new signed
direction inserts at the head of an arbitrary word of directions,
with the same exact B5 model. No assertion is made that mere
directional differentiability gives joint Fréchet smoothness. -/
theorem nativeGraphPathMixedDensityJet_segment_deriv {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (K₀ : ι → ι → ℝ) {T amin : ℝ} (hT : 0 < T) (ha : 0 < amin) {s : Set ℝ}
    (hs : Convex ℝ s) (a v : NativeGraphParams) (w : List NativeGraphParams) {t : ℝ} (ht : t ∈ s)
    (hBox : ∀ z ∈ s, amin ≤ (a+z • v).1 ∧ 0 ≤ (a+z • v).2.1 ∧ 0 ≤ (a+z • v).2.2) :
    let J (w : List NativeGraphParams) (z : ℝ) := nativeGraphPathDensity G hH p K₀ T (a+z • v) *
      nativeGraphPathMixedScore G hH p K₀ T w (a+z • v)
    HasDerivWithinAt (J w) (J (v::w) t) s t := by
  have hR := nativeGraphPathDensity_segment_deriv G hH p K₀ hT ha hs a v ht hBox
  have hP := (NativeMixedScorePoly.score w).eval_hasDerivWithinAt v
    (fun w ↦ nativeGraphActionSlope_hasDerivWithinAt_cross G hH p K₀ T a w v s t)
    (fun w ↦ nativeGraphPartitionRatio_segment_deriv G hT ha w hs a v ht hBox)
  apply (hR.fun_mul hP).congr_deriv
  simp only [nativeGraphPathMixedScore,NativeMixedScorePoly.score,NativeMixedScorePoly.eval]
  ring

end C173.Call47
