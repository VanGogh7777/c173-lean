/-
Copyright (c) 2026 Mark Gladden and AbPh contributors.
Released under Apache 2.0 as described in LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp


/-! # Physical model for the fixed-window Theorems 4–6

The horizon, state, Gibbs law, native graph maps, action coefficients and
profile jet below are the literal models from the proof library. The native
path records supply the original Gibbs-started diffusion families.
-/
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Matrix Set Function
open scoped NNReal ENNReal BigOperators Topology Nat Interval ProbabilityTheory

namespace C173
variable {ι : Type*} [Fintype ι]
/-- The centered quartic potential of Eq. (2). -/
noncomputable def quarticPotential (g h : ι → ℝ) (K : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, K i j * x i * x j) / 2 + (∑ i, g i * x i ^ 4) / 4 + ∑ i, h i * x i

/-- The unnormalized Gibbs density from Section 2. -/
noncomputable def gibbsWeight (g h : ι → ℝ) (K : ι → ι → ℝ) (T : ℝ) (x : ι → ℝ) : ℝ :=
  Real.exp (-quarticPotential g h K x / T)

/-- The real Gibbs normalization. -/
noncomputable def gibbsNormalizer (g h : ι → ℝ) (K : ι → ι → ℝ) (T : ℝ) : ℝ :=
  ∫ x, gibbsWeight g h K T x

/-- The normalized Gibbs law with respect to Lebesgue measure. -/
noncomputable def gibbsMeasure (g h : ι → ℝ) (K : ι → ι → ℝ) (T : ℝ) : Measure (ι → ℝ) :=
  volume.withDensity fun x => ENNReal.ofReal (gibbsWeight g h K T x / gibbsNormalizer g h K T)
end C173
namespace C173.Pathwise
variable {ι : Type*} [Fintype ι]
/-- The physical drift from Eq. (1). -/
noncomputable def drift (K : ι → ι → ℝ) (g h x : ι → ℝ) (i : ι) : ℝ :=
  -(∑ j, K i j * x j) - g i * x i ^ 3 - h i
end C173.Pathwise
namespace C173
variable {ι : Type*} [Fintype ι]
variable {Ω : Type*} [MeasurableSpace Ω]
/-- The additive Brownian forcing with amplitude √(2T). -/
noncomputable def additiveNoise (W : ι → ℝ≥0 → Ω → ℝ) (T : ℝ) (w : Ω) (s : ℝ) (i : ι) : ℝ :=
  Real.sqrt (2 * T) * W i s.toNNReal w

/-- The continuous adapted Gibbs-started realization in Eqs. (1)–(3). -/
structure GibbsQuarticPath (μ : Measure Ω) (K : ι → ι → ℝ) (g h : ι → ℝ) (T : ℝ) where
  /-- The Brownian driver indexed by spatial coordinate. -/
  noise : ι → ℝ≥0 → Ω → ℝ
  /-- The state after subtracting the additive Brownian forcing. -/
  shifted : Ω → ℝ → ι → ℝ
  brownian : ∀ i, IsPreBrownianReal (noise i) μ
  independentCoordinates : iIndepFun (fun i w t ↦ noise i t w) μ
  initial : HasLaw (fun w ↦ shifted w 0) (gibbsMeasure g h K T) μ
  /-- The sigma-algebra of events observable at each time. -/
  past : ℝ → MeasurableSpace Ω
  past_mono : MonotoneOn past (Ici 0)
  past_le : ∀ t, 0 ≤ t → past t ≤ (inferInstance : MeasurableSpace Ω)
  adapted : ∀ t, 0 ≤ t → Measurable[past t] (fun w ↦ shifted w t + additiveNoise noise T w t)
  future_independent : ∀ t, 0 ≤ t → ∀ s, 0 < s → Indep (past t)
    (MeasurableSpace.comap (fun w ↦ additiveNoise noise T w (t+s) - additiveNoise noise T w t)
      inferInstance) μ
  noise_joint : ∀ H, 0 < H →
    AEStronglyMeasurable (fun z : Ω × ℝ ↦ additiveNoise noise T z.1 z.2)
      (μ.prod (volume.restrict (Ioc 0 H)))
  state_joint : ∀ H, 0 < H →
    AEStronglyMeasurable (fun z : Ω × ℝ ↦ shifted z.1 z.2 + additiveNoise noise T z.1 z.2)
      (μ.prod (volume.restrict (Ioc 0 H)))
  pathwise : ∀ H, 0 < H → ∀ᵐ w ∂μ, ContinuousOn (additiveNoise noise T w) (Icc 0 H) ∧
    ∀ s ∈ Icc 0 H, ∀ i, HasDerivAt (fun v ↦ shifted w v i)
      (Pathwise.drift K g h (shifted w s + additiveNoise noise T w s) i) s
end C173
namespace C173.GibbsQuarticPath
variable {ι : Type*} [Fintype ι]
variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} {K : ι → ι → ℝ} {g h : ι → ℝ} {T : ℝ}
/-- The usual independent Brownian input to the initial Gibbs draw. -/
def InitialNoiseIndependent (P : GibbsQuarticPath μ K g h T) : Prop :=
  IndepFun (fun w ↦ P.shifted w 0) (fun w i t ↦ P.noise i t w) μ
end C173.GibbsQuarticPath
namespace C173
variable {ι : Type*} [Fintype ι]
/-- Squared Euclidean radius in the coordinates of Eq. (2). -/
noncomputable def radiusSq (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2
end C173
namespace C173
variable {ι : Type*} [Fintype ι]
/-- The literal vector force in Eq. (1), before the negative sign in the drift. -/
noncomputable def quarticForce (K : ι → ι → ℝ) (g h x : ι → ℝ) : ι → ℝ :=
  fun i ↦ (∑ j, K i j * x j) + g i * x i ^ 3 + h i
end C173
namespace C173.Call33
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P : Measure Ω} {K₀ : ι → ι → ℝ} {T : ℝ}
/-- The new linear force ΔK x at a site on the original state path. -/
def deltaForce (K₀ K : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, (K i j - K₀ i j)*x j
end C173.Call33
namespace C173.Pathwise
variable {ι : Type*} [Fintype ι]
/-- A fixed interval of times, including both endpoints. -/
abbrev Horizon (H : ℝ) := ↥(Icc (0 : ℝ) H)

/-- A continuous state or forcing path on the observation interval. -/
abbrev StatePath (ι : Type*) (H : ℝ) := C(Horizon H, ι → ℝ)

/-- Extend a continuous path constantly outside its time interval. -/
def extendPath {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H) (t : ℝ) : ι → ℝ :=
  p (projIcc 0 H hH t)

/-- The continuous unweighted sum of the state coordinates. -/
def unweightedReadout : C(ι → ℝ, ℝ) :=
  ⟨fun x ↦ ∑ i, x i, by fun_prop⟩
end C173.Pathwise
namespace C173.GibbsQuarticPath
open Pathwise (Horizon StatePath extendPath)
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} {K : ι → ι → ℝ} {g h : ι → ℝ} {T : ℝ}
/-- Restrict a coordinate path to the selected real-time horizon. -/
def segment (H : ℝ) (F : Ω → ℝ → ι → ℝ) (w : Ω) : StatePath ι H := by
  classical
  exact if hc : Continuous (fun t : Horizon H ↦ F w t) then ⟨_, hc⟩ else 0

/-- Continuous segment of the physical shifted path on the prescribed horizon. -/
def shiftedSegment (P : GibbsQuarticPath μ K g h T) (H : ℝ) : Ω → StatePath ι H :=
  segment H P.shifted

/-- Continuous segment of the scaled additive Brownian forcing. -/
def forcingSegment (P : GibbsQuarticPath μ K g h T) (H : ℝ) : Ω → StatePath ι H :=
  segment H (additiveNoise P.noise T)
end C173.GibbsQuarticPath
namespace C173.RootDensity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- The printed harmonic stiffness, using Mathlib's degree-minus-adjacency Laplacian. -/
def harmonicGraphMatrix (G : SimpleGraph ι) [DecidableRel G.Adj] (α κ : ℝ) :
    Matrix ι ι ℝ :=
  α • 1 + κ • G.lapMatrix ℝ
end C173.RootDensity
namespace C173.Call46
open Call33 (deltaForce)
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P : Measure Ω} {K₀ : ι → ι → ℝ} {T : ℝ}
/-- The physical extra force, with the signed matrix difference and literal
homogeneous cubic term, evaluated on the true path. -/
def extraForce (K₀ K : ι → ι → ℝ) (u : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  deltaForce K₀ K x i + u*(x i)^3
end C173.Call46
namespace C173
open Pathwise
variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {P : Measure Ω} {K : ι → ι → ℝ} {g h : ι → ℝ} {T : ℝ}
/-- The bundled physical state is the sum of the original shifted and
additive-forcing segments. -/
def GibbsQuarticPath.stateSegment (path : GibbsQuarticPath P K g h T) (H : ℝ) (w : Ω) :
    StatePath ι H :=
  path.shiftedSegment H w + path.forcingSegment H w
end C173
namespace C173.Call46
open Pathwise
open Call33 (deltaForce)
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P : Measure Ω} {K₀ : ι → ι → ℝ} {T : ℝ}
/-- The printed unrestricted B5 exponent. The trace part of the
Laplacian integral has been integrated exactly over the full horizon.
Both endpoints use the actual difference of the two Gibbs potentials. -/
def mixedFullAction (K₀ K : ι → ι → ℝ) (T u H : ℝ) (x : ℝ → ι → ℝ) : ℝ :=
  let W (v : ι → ℝ) := quarticPotential (fun _ ↦ u) 0 K v - quarticPotential 0 0 K₀ v
  show ℝ from -(W (x 0) + W (x H))/(2*T) +
    H*(∑ i, (K i i - K₀ i i))/2 +
    (3*u/2)*(∫ s in 0..H, ∑ i, (x s i)^2) -
    (∫ s in 0..H, ∑ i, extraForce K₀ K u (x s) i * quarticForce K₀ 0 0 (x s) i)/(2*T) -
    (∫ s in 0..H, ∑ i, (extraForce K₀ K u (x s) i)^2)/(4*T)
end C173.Call46
namespace C173
open Finset
/-- In the q-th exponential term, j quadratic action factors contribute
total degree q+j in the physical coupling. -/
def actionJetRow (a b : ℝ) (q j : ℕ) : ℝ :=
  (-a)^(q-j) * (-b)^j * (q.choose j : ℝ) / (q ! : ℝ)

/-- All coupling powers through the requested order, with the quadratic
action factors counted twice. -/
def physicalActionJet (n : ℕ) (a b u : ℝ) : ℝ :=
  ∑ q ∈ range (n+1), ∑ j ∈ range (q+1),
    if q+j ≤ n then actionJetRow a b q j * u^(q+j) else 0
end C173
namespace C173
open Pathwise RootDensity
variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {P : Measure Ω} {K : ι → ι → ℝ} {T : ℝ}
/-- Equation (20), with both physical endpoints and the literal force. -/
def physicalActionA (K : ι → ι → ℝ) (T H : ℝ) (X : ℝ → ι → ℝ) : ℝ :=
  (∑ i, (((X 0 i)^4+(X H i)^4) +
    4 * (∫ s in 0..H, (X s i)^3 * quarticForce K 0 0 (X s) i) -
    12*T * (∫ s in 0..H, (X s i)^2))) / (8*T)

/-- Equation (21), the nonnegative integrated sixth power. -/
def physicalActionB (T H : ℝ) (X : ℝ → ι → ℝ) : ℝ :=
  (∑ i, (∫ s in 0..H, (X s i)^6)) / (4*T)
end C173
namespace C173.Call47
open Pathwise Call46
variable {ι : Type*} [Fintype ι]
/-- The force in a direction consisting of a signed matrix shift and a
signed change of the common onsite quartic coefficient. -/
def mixedDirectionalForce (D : ι → ι → ℝ) (du : ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  (∑ j, D i j * z j) + du * (z i)^3

/-- Directional derivative coefficient of the exact B5 action, before the
partition-function ratio. The force term includes both the baseline and
the current signed perturbing force. -/
def mixedActionLinearScore (K₀ K D : ι → ι → ℝ) (T u du H : ℝ)
    (x : ℝ → ι → ℝ) : ℝ :=
  -(quarticPotential (fun _ ↦ du) 0 D (x 0) +
    quarticPotential (fun _ ↦ du) 0 D (x H))/(2*T) +
    H*(∑ i, D i i)/2 + (3*du/2)*(∫ t in 0..H, radiusSq (x t)) -
    (∫ t in 0..H, ∑ i, mixedDirectionalForce D du (x t) i *
      (quarticForce K₀ 0 0 (x t) i + extraForce K₀ K u (x t) i))/(2*T)
end C173.Call47
namespace C173.Call47
open RootDensity
/-- Native trap, graph spring and centered quartic parameters, in the
order ((a,k,u)) of the frozen physical chart. -/
abbrev NativeGraphParams := ℝ × ℝ × ℝ
end C173.Call47
namespace C173.Call47
open RootDensity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]
/-- The actual centered graph potential, also used for a signed
direction when it appears as a polynomial multiplier, not as a law. -/
def nativeGraphPotential (θ : NativeGraphParams) (x : ι → ℝ) : ℝ :=
  quarticPotential (fun _ ↦ θ.2.2) 0 (harmonicGraphMatrix G θ.1 θ.2.1) x

/-- The product of signed direction potentials accompanying a word of
mixed differentiations of the original Boltzmann weight. -/
def nativeGraphPartitionMultiplier (T : ℝ) : List NativeGraphParams → (ι → ℝ) → ℝ
  | [] => fun _ ↦ 1
  | v :: w => fun x ↦ (-nativeGraphPotential G v x/T)*nativeGraphPartitionMultiplier T w x

/-- Actual mixed Gibbs partition jet. An ordered word lists the
inserted differentiation directions, which may be distinct. -/
def nativeGraphMixedPartitionJet (T : ℝ) (w : List NativeGraphParams)
    (θ : NativeGraphParams) : ℝ :=
  ∫ x, nativeGraphPartitionMultiplier G T w x *
    gibbsWeight (fun _ ↦ θ.2.2) 0 (harmonicGraphMatrix G θ.1 θ.2.1) T x
end C173.Call47
namespace C173.Call47
open Pathwise RootDensity Call46
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]
/-- Signed first action derivative in a separate chart direction.
The endpoints and trace keep the signs of the unrestricted likelihood. -/
def nativeGraphActionSlope {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (K₀ : ι → ι → ℝ) (T : ℝ) (θ v : NativeGraphParams) : ℝ :=
  mixedActionLinearScore K₀ (harmonicGraphMatrix G θ.1 θ.2.1)
    (harmonicGraphMatrix G v.1 v.2.1) T θ.2.2 v.2.2 H (extendPath hH p)

/-- Exact cross Hessian of the signed B5 action, with coefficient
(-1/(2T)) multiplying the integrated signed force inner product. It
is independent of the base chart point; the action has no higher
multivariate coefficients. -/
def nativeGraphActionCross {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (T : ℝ) (v w : NativeGraphParams) : ℝ :=
  -(∫ t in 0..H, ∑ i, mixedDirectionalForce (harmonicGraphMatrix G v.1 v.2.1)
      v.2.2 (extendPath hH p t) i *
    mixedDirectionalForce (harmonicGraphMatrix G w.1 w.2.1)
      w.2.2 (extendPath hH p t) i)/(2*T)
end C173.Call47
namespace C173.Call47
open Call46 Pathwise
variable {ι : Type*} [Fintype ι]
/-- Real representative of the exact audited full-state B5 density,
with the actual two Gibbs partition functions. -/
def mixedFullStatePathDensityReal {H : ℝ} (hH : 0 ≤ H)
    (K₀ K : ι → ι → ℝ) (T u : ℝ) (p : StatePath ι H) : ℝ :=
  (gibbsNormalizer 0 0 K₀ T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
    Real.exp (mixedFullAction K₀ K T u H (extendPath hH p))
end C173.Call47
namespace C173.Call47
open Pathwise RootDensity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]
/-- The unchanged real full-state B5 density on the actual graph chart,
with the harmonic reference matrix and original Gibbs normalization. -/
def nativeGraphPathDensity {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (K₀ : ι → ι → ℝ) (T : ℝ) (θ : NativeGraphParams) : ℝ :=
  mixedFullStatePathDensityReal hH K₀ (harmonicGraphMatrix G θ.1 θ.2.1) T θ.2.2 p

/-- Normalized Gibbs partition coefficient for an arbitrary mixed word. -/
def nativeGraphPartitionRatio (T : ℝ) (w : List NativeGraphParams)
    (θ : NativeGraphParams) : ℝ :=
  nativeGraphMixedPartitionJet G T w θ / nativeGraphMixedPartitionJet G T [] θ

/-- Algebraic mixed likelihood score expressions. Each action slope or
Hessian atom retains its two chart directions; partition atoms retain
the full ordered word of directions. -/
inductive NativeMixedScorePoly where
  | coeff (c : ℝ)
  | slope (v : NativeGraphParams)
  | cross (v w : NativeGraphParams)
  | ratio (w : List NativeGraphParams)
  | neg (p : NativeMixedScorePoly)
  | add (p q : NativeMixedScorePoly)
  | mul (p q : NativeMixedScorePoly)
end C173.Call47
namespace C173.Call47.NativeMixedScorePoly
open Pathwise RootDensity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]
/-- Evaluation in the native path slope, signed Hessian and partition
ratios. -/
def eval (L : NativeGraphParams → ℝ) (C : NativeGraphParams → NativeGraphParams → ℝ)
    (Z : List NativeGraphParams → ℝ) : NativeMixedScorePoly → ℝ
  | .coeff c => c
  | .slope v => L v
  | .cross v w => C v w
  | .ratio w => Z w
  | .neg p => -(p.eval L C Z)
  | .add p q => p.eval L C Z+q.eval L C Z
  | .mul p q => p.eval L C Z*q.eval L C Z

/-- Exact derivative of the mixed score polynomial along the new
direction (v). The Hessian is constant in the base parameter. -/
def diff (v : NativeGraphParams) : NativeMixedScorePoly → NativeMixedScorePoly
  | .coeff _ => .coeff 0
  | .slope w => .cross w v
  | .cross _ _ => .coeff 0
  | .ratio w => .add (.ratio (v::w)) (.neg (.mul (.ratio w) (.ratio [v])))
  | .neg p => .neg (p.diff v)
  | .add p q => .add (p.diff v) (q.diff v)
  | .mul p q => .add (.mul (p.diff v) q) (.mul p (q.diff v))

/-- Native normalized score recurrence for a word. A new derivative
inserts its direction at the head. -/
def score : List NativeGraphParams → NativeMixedScorePoly
  | [] => .coeff 1
  | v::w => .add ((score w).diff v) (.mul (score w) (.add (.slope v) (.neg (.ratio [v]))))
end C173.Call47.NativeMixedScorePoly
namespace C173.Call47
open Pathwise RootDensity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]
/-- The literal normalized mixed word coefficient, evaluated at an
actual physical graph point and the same full path. -/
def nativeGraphPathMixedScore {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (K₀ : ι → ι → ℝ) (T : ℝ) (w : List NativeGraphParams) (θ : NativeGraphParams) : ℝ :=
  (NativeMixedScorePoly.score w).eval (nativeGraphActionSlope G hH p K₀ T θ)
    (nativeGraphActionCross G hH p T) (fun w ↦ nativeGraphPartitionRatio G T w θ)
end C173.Call47
namespace C173.Call47
open Pathwise RootDensity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]
/-- The three ordinary coordinate vectors of the physical
trap/spring/quartic chart, in its original order. -/
def nativeGraphBasis : Fin 3 → NativeGraphParams :=
  ![(1,0,0),(0,1,0),(0,0,1)]
end C173.Call47
namespace C173.Call47
open Pathwise RootDensity Call46
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
variable [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
/-- The actual mixed observed density jet, using the same fixed kernel
of the native unweighted physical readout as for the unrestricted law. -/
def nativeGraphConditionalMixedJet {H : ℝ} (hH : 0 ≤ H)
    (μ : Measure (StatePath ι H)) [IsFiniteMeasure μ] (K₀ : ι → ι → ℝ) (T : ℝ)
    (w : List NativeGraphParams) (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) : ℝ :=
  let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  ∫ p, nativeGraphPathDensity G hH p K₀ T θ *
    nativeGraphPathMixedScore G hH p K₀ T w θ ∂condDistrib id obs μ y
end C173.Call47
namespace C173.Call47.NativeMixedScorePoly
open Pathwise RootDensity Call46
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
/-- Universal mixed root score after factoring out the square root of the
original observed density. A new direction inserts at the head; each
ratio leaf keeps its actual word of possibly distinct directions. -/
def observedScore : List NativeGraphParams → NativeMixedScorePoly
  | [] => .coeff 1
  | v::w => .add ((observedScore w).diff v)
      (.mul (.mul (.coeff (1/2)) (.ratio [v])) (observedScore w))
end C173.Call47.NativeMixedScorePoly
namespace C173.Call47
open Pathwise RootDensity Call46
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
variable [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
/-- The actual off-diagonal mixed root coefficient of the original native
observed graph law, as a scalar representative on the fixed kernel. -/
def nativeGraphConditionalMixedRootJet {H : ℝ} (hH : 0 ≤ H)
    (μ : Measure (StatePath ι H)) [IsFiniteMeasure μ] (K₀ : ι → ι → ℝ) (T : ℝ)
    (w : List NativeGraphParams) (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) : ℝ :=
  let r := nativeGraphConditionalMixedJet G hH μ K₀ T
  √(r [] θ y)*(NativeMixedScorePoly.observedScore w).eval (fun _ ↦ 0) (fun _ _ ↦ 0)
    (fun j ↦ r j θ y/r [] θ y)
end C173.Call47
namespace C173.Call38
/-- The two literal frozen graph models, using the same site order. -/
inductive PairGraph
  | rook
  | shrikhande
  deriving DecidableEq

/-- Sites 4x+y on the 4×4 grid and the corresponding Cayley graph. -/
abbrev Site := Fin 16

/-- The native 0/1 adjacency test of the adopted Rook/Shrikhande pair. -/
def adj (G : PairGraph) (i j : Site) : Bool :=
  match G with
  | .rook => i.val != j.val &&
      (i.val/4 == j.val/4 || i.val%4 == j.val%4)
  | .shrikhande =>
    let dx := (i.val/4+4-j.val/4)%4
    let dy := (i.val%4+4-j.val%4)%4
    (dx == 1 && dy == 0) || (dx == 3 && dy == 0) ||
    (dx == 0 && dy == 1) || (dx == 0 && dy == 3) ||
    (dx == 1 && dy == 1) || (dx == 3 && dy == 3)

/-- Identity matrix encoded over integers. -/
def diag (i j : Site) : Int := if i = j then 1 else 0

/-- The matrix of the native adjacency indicator. -/
def A (G : PairGraph) (i j : Site) : Int := if adj G i j then 1 else 0
end C173.Call38
namespace C173.Call38
/-- The real stiffness of the literal 16-site graph table. -/
def pairStiffness (G : PairGraph) (α κ : ℝ) : Matrix Site Site ℝ :=
  fun i j ↦ (α+6*κ)*(diag i j : ℝ)-κ*(A G i j : ℝ)
end C173.Call38
namespace C173.Call34
open C173.Pathwise
variable {ι : Type*} [Fintype ι] {H : ℝ}
/-- Scalar continuous paths on the same horizon as the full native path. -/
abbrev BrightPath (H : ℝ) := C(Horizon H, ℝ)
end C173.Call34
namespace C173.Call34
open C173.Pathwise
variable {ι : Type*} [Fintype ι] {H : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
/-- The actual observation is the unweighted sum of full path coordinates. -/
def observe (x : StatePath ι H) : BrightPath H := unweightedReadout.comp x

/-- Lift the scalar path into the constant-vector line using the true inverse
site count. Site count positivity is needed for interpreting this as projection. -/
def brightLift (y : BrightPath H) : StatePath ι H :=
  (⟨fun r : ℝ => fun _ : ι => r / (Fintype.card ι : ℝ),
     continuous_pi (fun _ => continuous_id.div_const _)⟩ : C(ℝ, ι → ℝ)).comp y

/-- Bright lifting and dark translation reconstruct a full path. -/
def translatePath (p : BrightPath H × StatePath ι H) : StatePath ι H :=
  p.2 + brightLift p.1

/-- The fixed dark law translated by the observed bright path, as an actual kernel. -/
def shiftedDarkKernel (ν : Measure (StatePath ι H)) : Kernel (BrightPath H) (StatePath ι H) :=
  (Kernel.id ×ₖ Kernel.const (BrightPath H) ν).map translatePath

/-- Subtract the native constant-line lift pointwise from the full path. -/
def darkProject (x : StatePath ι H) : StatePath ι H :=
  x - brightLift (observe x)
end C173.Call34
namespace C173.StaticEq30
open Call38 (PairGraph Site pairStiffness)
open Pathwise
/-- The untransformed adjacency coefficient from the two optical rates. -/
def initialCovA (α κ T : ℝ) : ℝ := (T/(α+4*κ)-T/(α+8*κ))/4

/-- The untransformed constant coefficient from the two optical rates. -/
def initialCovJ (α κ T : ℝ) : ℝ := (T/(α+8*κ)-2*(T/(α+4*κ)))/16
end C173.StaticEq30
namespace C173.Call04
/-- Finite vertex set, without deciding cardinalities or identifying vertices
that happen to have the same target image. -/
def Listed (A : Type) : Prop := ∃ s : List A, ∀ a, a ∈ s

/-- Reach a fixed common bag along parent edges while staying in the bags
containing this vertex; in a rooted tree this is the running-intersection property. -/
inductive UpHits {B V : Type} (root : B) (par : B → B) (bags : B → List V) (x : V) :
    B → B → Prop
  | refl {b} (hx : x ∈ bags b) : UpHits root par bags x b b
  | step {b t} (hx : x ∈ bags b) (hn : b ≠ root)
      (h : UpHits root par bags x (par b) t) : UpHits root par bags x b t

/-- Rooted finite presentation of treewidth ≤w for a relation. Finite nodes,
a unique descending parent edge off the root, vertex/edge coverage and
running intersection are explicit, rather than folded into a diagram oracle. -/
structure RootedTD {V : Type} (A : V → V → Prop) (w : Nat) where
  B : Type
  finite : Listed B
  root : B
  par : B → B
  par_root : par root = root
  level : B → Nat
  descent : ∀ b, b ≠ root → level (par b) < level b
  bags : B → List V
  small : ∀ b, (bags b).length ≤ w+1
  topBag : V → B
  covers : ∀ x, x ∈ bags (topBag x)
  edge : ∀ x y, A x y → ∃ b, x ∈ bags b ∧ y ∈ bags b
  connected : ∀ x b, x ∈ bags b → UpHits root par bags x b (topBag x)

/-- Cardinal presentation. For finite A this is exactly the set containing
its usual cardinal number. This interface avoids any dependency on Mathlib's
Fintype or SimpleGraph; it counts maps, not injective embeddings. -/
def SizeSet (A : Type) (n : Nat) : Prop :=
  ∃ enc : A → Fin n, ∃ dec : Fin n → A, (∀ a, dec (enc a) = a) ∧ (∀ i, enc (dec i) = i)

/-- Select the unique finite cardinal where it exists; yields zero for an
infinite type. All uses here concern maps between finite sets. -/
noncomputable def readSize (s : Nat → Prop) : Nat := by
  classical
  exact if h : ∃ n, s n then Classical.choose h else 0

/-- Count the satisfying vertex maps into the target. -/
noncomputable def countHom {V U : Type} (A : V → V → Prop) (r : U → U → Prop) : Nat :=
  readSize (SizeSet {f : V → U // ∀ x y, A x y → r (f x) (f y)})

/-- Symmetric loopless target relations are finite simple graphs once the
target vertex type is finite. -/
structure Simple {U : Type} (r : U → U → Prop) : Prop where
  symm : ∀ x y, r x y → r y x
  irrefl : ∀ x, ¬r x x

/-- This is precisely the uniform hom-count agreement assumption over
finite simple source graphs with a width-w decomposition, in rooted form. -/
def Agree {U W : Type} (G : U → U → Prop) (H : W → W → Prop) (w : Nat) : Prop :=
  ∀ (V : Type) (A : V → V → Prop), Listed V → Simple A → RootedTD A w →
    countHom A G = countHom A H
end C173.Call04
namespace C173.RootDensity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
/-- The scalar unweighted readout of a spatial vector. -/
def initialBright (x : ι → ℝ) : ℝ := ∑ i, x i
end C173.RootDensity
namespace C173.StaticEq30
open Call38 (PairGraph Site pairStiffness)
open Pathwise
open RootDensity (initialBright harmonicGraphMatrix)
/-- The Fintype simple graph on the same encoded sites as Call 43. -/
def pairSimpleGraph (G : PairGraph) : SimpleGraph Site where
  Adj := fun i j ↦ Call38.adj G i j = true
  symm := ⟨by
    have h : ∀ (G : PairGraph) (i j : Site), Call38.adj G i j = Call38.adj G j i := by
      intro G
      cases G <;> exact of_decide_eq_true (Eq.refl true)
    intro i j hij
    rw [h G j i]
    exact hij⟩
  loopless := ⟨by
    have h : ∀ (G : PairGraph) (i : Site), Call38.adj G i i = false := by
      intro G
      cases G <;> exact of_decide_eq_true (Eq.refl true)
    intro i hi
    rw [h G i] at hi
    cases hi⟩

instance instDecidablePairAdj (G : PairGraph) : DecidableRel (pairSimpleGraph G).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (Call38.adj G i j = true))
end C173.StaticEq30
namespace C173.Hierarchy
open Pathwise RootDensity
variable {U Ω Ω' : Type} [Fintype U] [DecidableEq U] [Nonempty U]
  [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P']
/-- Exact common-type harmonic observed reference measure for a native graph path. -/
def homogeneousObservedLaw {H : ℝ≥0} {K : Matrix U U ℝ} {T : ℝ} {u : U → ℝ}
    (R : GibbsQuarticPath P K u 0 T) : Measure (Call34.BrightPath H) :=
  (P.map (R.stateSegment H)).map Call34.observe
end C173.Hierarchy
namespace C173.Hierarchy
open Pathwise RootDensity Call04
/-- Squared Hellinger on a common dominating reference, with the manuscript's
convention (no factor of one half). -/
def hierarchySquaredHellinger {Y : Type*} [MeasurableSpace Y] (Q P P' : Measure Y) : ℝ :=
  ∫ y, (Real.sqrt ((P.rnDeriv Q y).toReal)-Real.sqrt ((P'.rnDeriv Q y).toReal))^2 ∂Q
end C173.Hierarchy
namespace C173.Hierarchy
open Finset
/-- Truncated geometric inverse of a scalar normalizer near one. -/
def inverseJet (m : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ range (m+1), (1-z)^j
end C173.Hierarchy
namespace C173.Hierarchy
open Pathwise RootDensity Call04
variable {U V Ω Ω' X : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Nonempty U] [Nonempty V] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
  {P : Measure Ω} {P' : Measure Ω'} {M : Measure X}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure M]
/-- Finite conditional polynomial of the literal physical action at order m. -/
def observedActionPolynomial {H : ℝ≥0} {K : Matrix U U ℝ} {T : ℝ}
    (R : GibbsQuarticPath P K 0 0 T) (m : ℕ) (u : ℝ) (y : Call34.BrightPath H) : ℝ :=
  ∫ x, physicalActionJet m
    (physicalActionA K T H (extendPath H.coe_nonneg x))
    (physicalActionB T H (extendPath H.coe_nonneg x)) u
      ∂Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y

/-- Finite geometric normalization of the conditional polynomial with its
actual scalar integral on the native harmonic reference. -/
def normalizedObservedPolynomial {H : ℝ≥0} {K : Matrix U U ℝ} {T : ℝ}
    (R : GibbsQuarticPath P K 0 0 T) (m : ℕ) (u : ℝ) (y : Call34.BrightPath H) : ℝ :=
  inverseJet m (∫ z, observedActionPolynomial R m u z ∂homogeneousObservedLaw (H := H) R) *
    observedActionPolynomial R m u y
end C173.Hierarchy
namespace C173.RookPath
open Pathwise Hierarchy StaticEq30
open Call38 (PairGraph Site pairStiffness)
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
/-- Literal conditional quartic-in-linear-action contribution, with its
Taylor factorial and the same original shifted harmonic kernel. -/
def observedFourthPure {H : ℝ≥0} {K : Matrix Site Site ℝ} {T : ℝ}
    (R : GibbsQuarticPath P K 0 0 T) (y : Call34.BrightPath H) : ℝ :=
  (∫ x, (physicalActionA K T H (extendPath H.coe_nonneg x))^4
    ∂Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y) / 24
end C173.RookPath
namespace C173.StaticEq30
open Call38 (PairGraph Site pairStiffness)
open Pathwise
open RootDensity (initialBright)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
/-- The extra colored-pair weight appearing at a doubled edge. -/
def doubledEdgeWeight (α κ T : ℝ) : ℝ :=
  initialCovA α κ T * initialCovJ α κ T + (1/2)*initialCovA α κ T^2

/-- Exact fourth unnormalized numerator contrast as written in Appendix D,
with the unit-time observed mean y/16 and exact powers of temperature. -/
def fourthRawContrast (α κ T y : ℝ) : ℝ :=
  let b := initialCovA α κ T
  let d := doubledEdgeWeight α κ T
  let m := y/16
  (192*(24:ℝ)^4)/(24*(4*T)^4) * (b^6*m^4+6*b^5*d*m^2+3*b^4*d^2)
end C173.StaticEq30
namespace C173.StaticEq30
open Call38 (PairGraph Site pairStiffness)
open RootDensity (initialBright)
/-- Harmonic mean of the actual fourth numerator contrast. -/
def fourthContrastMean (α κ T : ℝ) : ℝ :=
  ∫ y, fourthRawContrast α κ T y ∂gaussianReal 0 (Real.toNNReal (16*T/α))
end C173.StaticEq30
namespace C173.StaticEq30
open Call38 (Site pairStiffness)
/-- The unscaled normalized fourth coefficient in the physical scalar y. -/
def nativeCenteredFourth (α κ T y : ℝ) : ℝ :=
  fourthRawContrast α κ T y - fourthContrastMean α κ T
end C173.StaticEq30
namespace C173.SpringProfile
/-- The dimensionless spring factor in the static coefficient. -/
def staticFactor (q : ℝ) : ℝ := q / ((1 + 4 * q) * (1 + 8 * q))

/-- The coefficient of the quadratic Hermite polynomial. -/
def staticH2Weight (q : ℝ) : ℝ := 1944 * staticFactor q ^ 6 * q / (1 + 8 * q)

/-- The coefficient of the quartic Hermite polynomial. -/
def staticH4Weight (q : ℝ) : ℝ := (81 / 2) * staticFactor q ^ 6

/-- The Hermite combination of Eq. (30) on the normalized scalar observation. -/
def staticHermiteContrast (q x : ℝ) : ℝ :=
  staticH2Weight q * (x ^ 2 - 1) + staticH4Weight q * (x ^ 4 - 6 * x ^ 2 + 3)
end C173.SpringProfile
namespace C173.StaticEq30
open Call38 (PairGraph Site pairStiffness)
open SpringProfile (staticFactor staticH2Weight staticH4Weight staticHermiteContrast)
/-- The exact physical normalization of the scalar initial observation. -/
def standardObservation (α T y : ℝ) : ℝ := y / Real.sqrt (16*T/α)
end C173.StaticEq30
namespace C173.StaticEq30
open Call38 (PairGraph Site pairStiffness)
open RootDensity (initialBright)
open SpringProfile (staticFactor staticH2Weight staticH4Weight staticHermiteContrast)
/-- Physical common harmonic law of the unweighted scalar observation. -/
def staticReference (α T : ℝ) : Measure ℝ :=
  gaussianReal 0 (Real.toNNReal (16*T/α))

/-- Actual stationary quartic Gibbs pushforward at the scalar readout. -/
def actualStaticObservedLaw (G : PairGraph) (α κ T u : ℝ) : Measure ℝ :=
  (gibbsMeasure (fun _ ↦ u) 0 (pairStiffness G α κ) T).map
    (initialBright : (Site → ℝ) → ℝ)

/-- Manuscript squared Hellinger divergence with no extra factor of 1/2,
using Radon--Nikodym derivatives in a common dominating measure. -/
def squaredHellingerAgainst (ν P Q : Measure ℝ) : ℝ :=
  ∫ y, (Real.sqrt ((P.rnDeriv ν y).toReal) - Real.sqrt ((Q.rnDeriv ν y).toReal))^2 ∂ν
end C173.StaticEq30
namespace C173.RookPath
open Pathwise RootDensity Hierarchy StaticEq30
open Call38 (PairGraph Site pairStiffness)
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
/-- Evaluation of the actual scalar continuous observation at time zero. -/
def readInitial (H : ℝ≥0) (y : Call34.BrightPath H) : ℝ :=
  y ⟨0,⟨le_rfl,H.coe_nonneg⟩⟩

/-- Evaluation at time zero is measurable on the original observed Borel path. -/
theorem measurable_readInitial (H : ℝ≥0) : Measurable (readInitial H) :=
  ContinuousMap.measurable_eval _
end C173.RookPath
namespace C173.RookPath
open Pathwise Hierarchy StaticEq30
open Call38 (PairGraph Site pairStiffness)
open RootDensity (harmonicGraphMatrix)
variable {Ω Ω' X X' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace X] [MeasurableSpace X'] {P : Measure Ω} {P' : Measure Ω'}
  {M : Measure X} {M' : Measure X'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  [IsProbabilityMeasure M] [IsProbabilityMeasure M']
/-- Center the actual unnormalized fourth coefficient by its expectation
under the actual common harmonic observation. -/
def nativePathFourth {H : ℝ≥0} {K K' : Matrix Site Site ℝ} {T : ℝ}
    (R : GibbsQuarticPath P K 0 0 T) (S : GibbsQuarticPath P' K' 0 0 T)
    (y : Call34.BrightPath H) : ℝ :=
  let h := observedFourthPure (H := H) R - observedFourthPure (H := H) S
  h y - ∫ z, h z ∂homogeneousObservedLaw (H := H) R
end C173.RookPath
namespace C173.RookPath
open Pathwise Hierarchy StaticEq30
open Call38 (PairGraph Site pairStiffness)
open RootDensity (harmonicGraphMatrix)
variable {Ω Ω' X X' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace X] [MeasurableSpace X'] {P : Measure Ω} {P' : Measure Ω'}
  {M : Measure X} {M' : Measure X'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  [IsProbabilityMeasure M] [IsProbabilityMeasure M']
/-- Total coupling chart for the original observed law family. Only the
strictly positive side carries target witnesses; zero and negative
values are given the harmless reference used off the right filter. -/
def positiveWindowLawFamily {K : Matrix Site Site ℝ} {T : ℝ} {H : ℝ≥0}
    (Q : Measure (Call34.BrightPath H))
    (X : ∀ u : ℝ, 0 < u → GibbsQuarticPath P K (fun _ ↦ u) 0 T)
    (u : ℝ) : Measure (Call34.BrightPath H) :=
  if hu : 0 < u then homogeneousObservedLaw (H := H) (X u hu) else Q
end C173.RookPath
namespace C173.Call47
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- A closed box in the literal native trap, spring, quartic chart order. -/
def nativeGraphRectangle (lo hi : NativeGraphParams) : Set NativeGraphParams :=
  Icc lo.1 hi.1 ×ˢ (Icc lo.2.1 hi.2.1 ×ˢ Icc lo.2.2 hi.2.2)
end C173.Call47
namespace C173.Call47
/-- Literal (v_k(alpha,kappa)), holding α and temperature fixed. -/
def nativeProfileDarkSpringSlope (α κ T : ℝ) : ℝ :=
  -(T/16)*(24/(α+4*κ)^2+72/(α+8*κ)^2)
end C173.Call47
namespace C173.Call47
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
/-- The exact nuisance combination for the printed ((A,B,C)) coordinates. -/
def nativeProfileNuisance (A U K : F) : (ℝ × ℝ × ℝ) →ₗ[ℝ] F where
  toFun z := z.1 • A + z.2.1 • U + z.2.2 • K
  map_add' x y := by
    change (x.1+y.1) • A+(x.2.1+y.2.1) • U+(x.2.2+y.2.2) • K = _
    simp only [add_smul]
    rw [add_add_add_comm (x.1 • A) (y.1 • A) (x.2.1 • U) (y.2.1 • U), add_add_add_comm]
  map_smul' a x := by
    change (a*x.1) • A+(a*x.2.1) • U+(a*x.2.2) • K = _
    simp only [mul_smul,smul_add,RingHom.id_apply]
end C173.Call47

/-! # Theorems 4–6

The declarations in this section state the fixed-window results and the
static expansion and coefficients used in the path comparison.
-/
namespace C173.Hierarchy
open Pathwise RootDensity Call04
variable {U V Ω Ω' X X' : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Nonempty U] [Nonempty V] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
  [MeasurableSpace X'] {P : Measure Ω} {P' : Measure Ω'} {M : Measure X} {M' : Measure X'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure M] [IsProbabilityMeasure M']
/-- Theorem 4 on one fixed graph pair and one fixed positive observation window.
The two observed Radon–Nikodym derivatives have the same finite normalized
approximation through order `w+1`, with strong right remainders of order
`w+2`. The squared Hellinger integral uses the unhalved convention. -/
theorem native_regular_hierarchy_theorem4_joint {w : ℕ} (hw : 2 ≤ w)
    (G : SimpleGraph U) [DecidableRel G.Adj] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (hd' : G'.IsRegularOfDegree d)
    (hSize : Fintype.card U = Fintype.card V) (ha : Agree G.Adj G'.Adj w)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (S : GibbsQuarticPath P' (harmonicGraphMatrix G' α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    let Q := homogeneousObservedLaw (H := H) R
    let J := normalizedObservedPolynomial (H := H) R (w+1)
    Q = homogeneousObservedLaw S ∧
      J = normalizedObservedPolynomial S (w+1) ∧
      ∃ δ A B E C : ℝ, 0 < δ ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ E ∧ 0 ≤ C ∧
        ∀ u : ℝ, 0 < u → u ≤ δ →
          ∀ (R' : GibbsQuarticPath M (harmonicGraphMatrix G α κ) (fun _ ↦ u) 0 T)
            (S' : GibbsQuarticPath M' (harmonicGraphMatrix G' α κ) (fun _ ↦ u) 0 T),
          let Q₁ := homogeneousObservedLaw (H := H) R'
          let Q₂ := homogeneousObservedLaw (H := H) S'
          let f := fun y ↦ (Q₁.rnDeriv Q y).toReal
          let g := fun y ↦ (Q₂.rnDeriv Q y).toReal
          (MemLp (fun y ↦ f y - J u y) 2 Q ∧ lpNorm (fun y ↦ f y - J u y) 2 Q ≤ A*u^(w+2)) ∧
          (MemLp (fun y ↦ g y - J u y) 2 Q ∧ lpNorm (fun y ↦ g y - J u y) 2 Q ≤ B*u^(w+2)) ∧
          (MemLp (fun y ↦ f y - g y) 2 Q ∧ lpNorm (fun y ↦ f y - g y) 2 Q ≤ E*u^(w+2)) ∧
          (∫ y, (Real.sqrt (f y) - Real.sqrt (g y))^2 ∂Q) ≤ C*u^(2*w+4) := by
  sorry
end C173.Hierarchy

namespace C173.RookPath
open Pathwise Hierarchy StaticEq30
open Call38 (PairGraph Site pairStiffness)
open RootDensity (harmonicGraphMatrix)
open SpringProfile (staticHermiteContrast)
variable {Ω Ω' X X' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace X] [MeasurableSpace X'] {P : Measure Ω} {P' : Measure Ω'}
  {M : Measure X} {M' : Measure X'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  [IsProbabilityMeasure M] [IsProbabilityMeasure M']
/-- Let `q` be the full centered fourth path coefficient on the common observed harmonic law `Q`.
The unhalved squared Hellinger integral for the fixed-window path laws, divided by the eighth power of coupling `u`,
tends to the positive limit `‖q‖² / 4`. Conditioning `q` on the initial scalar observation gives the scaled static
Hermite coefficient. Its `L²(Q)` norm lower-bounds the full path coefficient's `L²(Q)` norm. -/
theorem actual_rook_shrikhande_theorem5 {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H)
    (R' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M (pairStiffness .rook α κ) (fun _ ↦ u) 0 T)
    (S' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M' (pairStiffness .shrikhande α κ) (fun _ ↦ u) 0 T) :
    let Q := homogeneousObservedLaw (H := H) R
    let q := nativePathFourth (H := H) R S
    let q₀ (y : Call34.BrightPath H) :=
      (T/α^2)^4 * staticHermiteContrast (κ/α) (standardObservation α T (readInitial H y))
    let c := (∫ y, (q y)^2 ∂Q)/4
    (∃ (hq : MemLp q 2 Q) (hq₀ : MemLp q₀ 2 Q),
      (condExpL2 (μ := Q) ℝ ℝ (measurable_readInitial H).comap_le (hq.toLp q) : Lp ℝ 2 Q) =
        hq₀.toLp q₀ ∧ ‖hq₀.toLp q₀‖ ≤ ‖hq.toLp q‖) ∧
    0 < c ∧ Tendsto (fun u ↦ hierarchySquaredHellinger Q
      (positiveWindowLawFamily Q R' u) (positiveWindowLawFamily Q S' u) / u^8)
      (𝓝[>] 0) (𝓝 c) := by
  sorry
end C173.RookPath

namespace C173.StaticEq30
open Call38 (PairGraph Site pairStiffness)
open RootDensity (initialBright)
open SpringProfile (staticFactor staticH2Weight staticH4Weight staticHermiteContrast)
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
/-- The literal Eq. (30) density claim relative to the common harmonic
measure, in the exact manuscript coordinate ε = u T / α². The graph
likelihoods are representatives of the actual Radon--Nikodym derivatives. -/
theorem actual_static_density_eq30 {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
      let Q := staticReference α T
      let ε := u*T/α^2
      let f := fun y ↦ ((actualStaticObservedLaw .rook α κ T u).rnDeriv Q y).toReal -
        ((actualStaticObservedLaw .shrikhande α κ T u).rnDeriv Q y).toReal -
        ε^4*staticHermiteContrast (κ/α) (standardObservation α T y)
      MemLp f 2 Q ∧ eLpNorm f 2 Q ≤ ENNReal.ofReal (C*ε^5) := by
  sorry

/-- At fixed positive spring, the exact stationary Hellinger coefficient
is the squared Hermite-profile norm divided by four. -/
theorem actual_static_hellinger_profile_limit {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    Tendsto (fun u ↦ squaredHellingerAgainst (staticReference α T)
      (actualStaticObservedLaw .rook α κ T u) (actualStaticObservedLaw .shrikhande α κ T u) / u^8)
      (𝓝[Set.Ioi (0:ℝ)] 0)
      (𝓝 (((T/α^2)^8*(2*staticH2Weight (κ/α)^2+24*staticH4Weight (κ/α)^2))/4)) := by
  sorry

/-- Exact two-component manuscript unit coefficient in the physical y. -/
theorem actual_static_unit_profile (y : ℝ) :
    nativeCenteredFourth 1 1 1 y =
      (8/307546875:ℝ)*((y/4)^2-1) +
        (1/205031250:ℝ)*((y/4)^4-6*(y/4)^2+3) := by
  sorry

/-- The frozen numerical unit-parameter Hellinger limit in Eq. (30), for
the Radon--Nikodym Hellinger of the actual stationary observed laws. -/
theorem actual_static_unit_hellinger_eq30
    (R : GibbsQuarticPath P (pairStiffness .rook 1 1) 0 0 1)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande 1 1) 0 0 1)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) :
    Tendsto (fun u ↦ squaredHellingerAgainst (staticReference 1 1)
      (actualStaticObservedLaw .rook 1 1 1 u) (actualStaticObservedLaw .shrikhande 1 1 1 u) / u^8)
      (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (91/189170160644531250:ℝ)) := by
  sorry
end C173.StaticEq30

namespace C173.Call47
open Pathwise RootDensity Hierarchy RookPath
open Call38 (PairGraph)
open C173.StaticEq30 (pairSimpleGraph)
/-- At every positive baseline and fixed positive window, there is a master
rectangle and a positive search radius for the native physical families. On
each search box within that radius, the infimum over all physical competitors
has the exact positive three-column Hellinger residual limit. -/
theorem nativeProfile_actual_theorem6
    {ΩR ΩS Ωh ΩRu ΩSu : Type}
    [MeasurableSpace ΩR] [MeasurableSpace ΩS] [MeasurableSpace Ωh]
    [MeasurableSpace ΩRu] [MeasurableSpace ΩSu]
    {P : Measure ΩR} {Q : Measure ΩS} {L : Measure Ωh} {PR : Measure ΩRu} {QS : Measure ΩSu}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure L]
    [IsProbabilityMeasure PR] [IsProbabilityMeasure QS]
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    {H : ℝ≥0} (hH : 0 < H)
    (R : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph .rook) α κ) 0 0 T)
    (S : GibbsQuarticPath Q (harmonicGraphMatrix (pairSimpleGraph .shrikhande) α κ) 0 0 T)
    (hR : R.InitialNoiseIndependent) (hS : S.InitialNoiseIndependent)
    (har : ∀ a k : ℝ, 0 < a → 0 ≤ k →
      GibbsQuarticPath L (harmonicGraphMatrix (pairSimpleGraph .shrikhande) a k) 0 0 T)
    (hiHar : ∀ a k ha hk, (har a k ha hk).InitialNoiseIndependent)
    (Ru : ∀ g : ℝ, 0 < g → GibbsQuarticPath PR (harmonicGraphMatrix (pairSimpleGraph .rook) α κ)
      (fun _ ↦ g) 0 T)
    (Su : ∀ θ : NativeGraphParams, 0 < θ.1 → 0 ≤ θ.2.1 → 0 ≤ θ.2.2 →
      GibbsQuarticPath QS (harmonicGraphMatrix (pairSimpleGraph .shrikhande) θ.1 θ.2.1)
        (fun _ ↦ θ.2.2) 0 T) :
    ∃ amin U alo ahi klo khi : ℝ,
      0 < amin ∧ 0 < U ∧ alo < α ∧ α < ahi ∧ klo < κ ∧ κ < khi ∧
      (∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U),
        amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U) ∧
      let Γ := pairSimpleGraph .shrikhande
      let K₀ := harmonicGraphMatrix Γ α κ
      let μ := Q.map (S.stateSegment H)
      let ν := homogeneousObservedLaw (H := H) S
      let master := nativeGraphRectangle (alo,klo,0) (ahi,khi,U)
      let q₄ := nativePathFourth (H := H) R S
      let J (w : List NativeGraphParams) (θ : NativeGraphParams) (y : Call34.BrightPath H) : ℝ :=
        @ite ℝ (θ ∈ master) (Classical.propDecidable _)
          (nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K₀ T w θ y) 0
      ∃ (hJ : ∀ w θ, MemLp (J w θ) 2 ν) (hq : MemLp q₄ 2 ν),
        let x : NativeGraphParams := (α,κ,0)
        let B w θ := (hJ w θ).toLp (J w θ)
        let A := B [nativeGraphBasis 0] x
        let U₀ := B [nativeGraphBasis 2] x
        let K := (1/2:ℝ) • B [nativeGraphBasis 2,nativeGraphBasis 2,nativeGraphBasis 1] x -
          (3*nativeProfileDarkSpringSlope α κ T) • B [nativeGraphBasis 2,nativeGraphBasis 0] x
        let q := (1/2:ℝ) • hq.toLp q₄
        let lawR (g : ℝ) := if hg : 0 < g then homogeneousObservedLaw (H := H) (Ru g hg) else ν
        let lawS (θ : NativeGraphParams) := if ht : 0 < θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 then
          homogeneousObservedLaw (H := H) (Su θ ht.1 ht.2.1 ht.2.2) else ν
        ∃ δ > 0, ∀ (al ah kl kh u : ℝ),
          α-δ ≤ al → al < α → α < ah → ah ≤ α+δ →
          κ-δ ≤ kl → kl < κ → κ < kh → kh ≤ κ+δ → 0 < u → u ≤ δ →
          let s := nativeGraphRectangle (al,kl,0) (ah,kh,u)
          let Cost (g : ℝ) := sInf (Set.range fun θ : s ↦ hierarchySquaredHellinger ν (lawR g) (lawS θ.val)/g^8)
          ∃ z : ℝ × ℝ × ℝ,
            let m := ‖q-nativeProfileNuisance A U₀ K z‖
            0 < m ∧ (∀ w, m ≤ ‖q-nativeProfileNuisance A U₀ K w‖) ∧
              Tendsto Cost (𝓝[Ioi (0:ℝ)] 0) (𝓝 (m^2)) ∧
              ∀ᶠ g in 𝓝[Ioi (0:ℝ)] 0, m^2/2 < Cost g := by
  sorry
end C173.Call47
