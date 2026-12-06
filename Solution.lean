/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/
module

public import C173PalomarModel
public import C173TheoremOne

@[expose] public section

open MeasureTheory Set

namespace C173.Palomar

open C173.ObservedWords

/-- Theorem 1 for the stationary scalar observation of the Gibbs-started quartic diffusion. -/
theorem complete_law_identification {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    {g h : Fin n → ℝ} {g' h' : Fin m → ℝ} {K : Fin n → Fin n → ℝ} {K' : Fin m → Fin m → ℝ}
    {T T' a b : ℝ} (hg : ∀ i, 0 < g i) (hg' : ∀ i, 0 < g' i)
    (hK : ∀ i j, K i j = K j i) (hK' : ∀ i j, K' i j = K' j i)
    (hT : 0 < T) (hT' : 0 < T') (ha : 0 ≤ a) (hab : a < b)
    (P : GibbsQuarticPath μ K g h T) (Q : GibbsQuarticPath ν K' g' h' T')
    (hPInitial : P.InitialNoiseIndependent) (hQInitial : Q.InitialNoiseIndependent)
    (hP : StationaryObservation μ (fun t w ↦ scalarReadout (P.state t w)))
    (hQ : StationaryObservation ν (fun t w ↦ scalarReadout (Q.state t w))) :
    SameFiniteLawsOn μ ν (fun t w ↦ scalarReadout (P.state t w))
        (fun t w ↦ scalarReadout (Q.state t w)) (Icc a b) ↔
      n = m ∧ T = T' ∧ ∃ e : Fin n ≃ Fin m,
        (∀ i, g' (e i) = g i) ∧ (∀ i j, K' (e i) (e j) = K i j) ∧ (∀ i, h' (e i) = h i) := by
  exact C173.complete_law_identification hn hm hg hg' hK hK' hT hT' ha hab
    P Q hPInitial hQInitial hP hQ

end C173.Palomar
