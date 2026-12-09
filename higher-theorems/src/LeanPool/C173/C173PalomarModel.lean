/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import C173FixedWindowModel

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.BrownianMotion.Basic

/-! The literal Gibbs-started quartic diffusion and scalar observation in C173. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal


namespace C173

variable {ι : Type*} [Fintype ι]





namespace Pathwise


end Pathwise

variable {Ω : Type*} [MeasurableSpace Ω]



namespace GibbsQuarticPath

variable {μ : Measure Ω} {K : ι → ι → ℝ} {g h : ι → ℝ} {T : ℝ}

/-- The physical state, including the additive forcing. -/
noncomputable def state (P : GibbsQuarticPath μ K g h T) (t : ℝ) (w : Ω) : ι → ℝ :=
  P.shifted w t + additiveNoise P.noise T w t


end GibbsQuarticPath

namespace ObservedWords

variable {Ω' : Type*} [MeasurableSpace Ω']

/-- The calibrated unweighted scalar readout. -/
def scalarReadout (x : ι → ℝ) : ℝ := ∑ i, x i

/-- Equality of finite scalar observation laws on an interval. -/
def SameFiniteLawsOn (μ : Measure Ω) (ν : Measure Ω')
    (Y : ℝ → Ω → ℝ) (Y' : ℝ → Ω' → ℝ) (I : Set ℝ) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ I) →
    ∃ law : Measure (Fin n → ℝ),
      HasLaw (fun w i ↦ Y (t i) w) law μ ∧ HasLaw (fun w i ↦ Y' (t i) w) law ν

end ObservedWords

open ObservedWords

/-- Stationarity of the scalar observation under a common time shift. -/
def StationaryObservation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : ℝ → Ω → ℝ) : Prop :=
  ∀ a, 0 ≤ a → SameFiniteLawsOn μ μ (fun t w ↦ Y (t+a) w) Y (Ici 0)

end C173
