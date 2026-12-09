/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import C173Call32FourGraphs

/-! Exhaustive compressed certificate for the native Rook/Shrikhande graph pair. -/

@[expose] public section
namespace C173.Call32

open C173.Call05 (rookAdj shrikhandeAdj spectral_inputs)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem fast_contrast (mask : Mask) :
    homFourFast rookAdj mask = homFourFast shrikhandeAdj mask +
      (if mask = fullMask then 192 else 0) := by
  obtain ⟨a,b,c,d,e,f⟩ := mask
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel

/-- Exact exhaustive native graph selection: all non-complete four-slot
patterns cancel and the complete one has ordered-count contrast 192. -/
theorem hom_four_native_contrast (mask : Mask) :
    homFour rookAdj mask = homFour shrikhandeAdj mask +
      (if mask = fullMask then 192 else 0) := by
  rw [← homFourFast_exact rookAdj spectral_inputs.1, ← homFourFast_exact shrikhandeAdj spectral_inputs.2]
  exact fast_contrast mask

end C173.Call32
