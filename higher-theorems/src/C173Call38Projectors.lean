/-
Copyright (c) 2026 AbPh contributors. Released under Apache 2.0.
-/
module

public import C173FixedWindowModel
public import Init.Grind

/-! # Exact Rook–Shrikhande dark projectors (C173 §5.2, Eq. 24)

Work over integer tables scaled by sixteen, so this finite certificate
introduces no float arithmetic, decision oracle, or probability axiom.
The native covariance step is separate.
-/
@[expose] public section

namespace C173.Call38




/-- Integer tables with one row and column per physical site. -/
abbrev Table := Site → Site → Int



/-- The all-ones matrix; this is sixteen times the bright projector. -/
def J : Table := fun _ _ ↦ 1

/-- Sixteen times the adjacency eigenvalue +2 projector. -/
def Pplus (G : PairGraph) (i j : Site) : Int := 8*diag i j + 4*A G i j-2

/-- Sixteen times the adjacency eigenvalue -2 projector. -/
def Pminus (G : PairGraph) (i j : Site) : Int := 8*diag i j - 4*A G i j+1

/-- Literal finite table product in the physical site order. -/
def product (M N : Table) (i j : Site) : Int :=
  (List.ofFn (fun k : Site ↦ M i k*N k j)).sum

/-- Exact signed weights of the two row projections sum to the dark coordinate. -/
theorem dark_rows (G : PairGraph) (i j : Site) :
    Pplus G i j + Pminus G i j = 16*diag i j-1 := by
  unfold Pplus Pminus
  grind

/-- The actual native 16-site tables have the fixed regular and strongly
regular relations required by the covariance formula. -/
theorem adjacency_relations (G : PairGraph) :
    (∀ i j, A G i j = A G j i) ∧
    (∀ i, A G i i = 0) ∧
    (∀ i j, product (A G) J i j = 6) ∧
    (∀ i j, product (A G) (A G) i j = 4*diag i j+2) := by
  cases G <;> decide

/-- The two exact dark row matrices are symmetric. -/
theorem projector_symm (G : PairGraph) (i j : Site) :
    Pplus G i j = Pplus G j i ∧ Pminus G i j = Pminus G j i := by
  have h := (adjacency_relations G).1 i j
  have hd : diag i j = diag j i := by
    unfold diag
    by_cases hij : i = j
    · simp [hij]
    · simp [hij,Ne.symm hij]
  simp only [Pplus,Pminus,h,hd, and_self]

/-- Multiplication by the native adjacency gives exactly the three rates
6, +2 and -2, with the bright mode retained separately. -/
theorem projector_eigen (G : PairGraph) :
    (∀ i j, product (A G) (Pplus G) i j = 2*Pplus G i j) ∧
    (∀ i j, product (A G) (Pminus G) i j = -2*Pminus G i j) := by
  cases G <;> decide

/-- Exact scaled idempotence, dark orthogonality, and absence of any
bright leakage. These are entrywise statements for both actual tables. -/
theorem projector_products (G : PairGraph) :
    (∀ i j, product (Pplus G) (Pplus G) i j = 16*Pplus G i j) ∧
    (∀ i j, product (Pminus G) (Pminus G) i j = 16*Pminus G i j) ∧
    (∀ i j, product (Pplus G) (Pminus G) i j = 0) ∧
    (∀ i j, product J (Pplus G) i j = 0) ∧
    (∀ i j, product J (Pminus G) i j = 0) := by
  cases G <;> decide

/-- Diagonal entries read back the ranks 6 and 9 after division by 16.
This also fixes both variance multiplicities in Appendix E. -/
theorem projector_diagonal (G : PairGraph) (i : Site) :
    Pplus G i i = 6 ∧ Pminus G i i = 9 := by
  have h := (adjacency_relations G).2.1 i
  simp only [Pplus,Pminus,diag,ite_true,h]
  decide

section Coefficients
variable {R : Type} [Lean.Grind.CommRing R]

/-- Combining the two dark time coefficients gives the exact I,A,J
expansion with no extra normalization beyond the common factor 16. -/
theorem dark_covariance_scalars (fPlus fMinus i a j : R) :
    fPlus*(8*i+4*a-2*j) + fMinus*(8*i-4*a+j) =
      8*(fPlus+fMinus)*i + 4*(fPlus-fMinus)*a + (fMinus-2*fPlus)*j := by
  grind

/-- Adding and removing the single bright projector is exact even when
the dark eigenvalues or the physical observation times coincide. -/
theorem bright_removal_scalars (bright fPlus fMinus i a j : R) :
    (bright*j + fPlus*(8*i+4*a-2*j) + fMinus*(8*i-4*a+j)) - bright*j =
      8*(fPlus+fMinus)*i + 4*(fPlus-fMinus)*a + (fMinus-2*fPlus)*j := by
  grind

end Coefficients
end C173.Call38
