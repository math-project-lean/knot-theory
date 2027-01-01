import P009RelativeNaturality

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3000000
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P022Rows
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059 P009Relative

variable {Y : Type} [TopologicalSpace Y]
variable {K L : (Singular (Y:=Y)).Subcomplex}
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)

def rowProjection (K : (Singular (Y:=Y)).Subcomplex) (p q : ℕ)
    (l : actualOrderedLabels (ι:=ι) p) :
    actualOrderedRow K U p q ⟶ (chains (actualIntersectionSpecies K U l)).X q := by
  classical
  exact Sigma.π (fun e : actualOrderedLabels (ι:=ι) p =>
    (chains (actualIntersectionSpecies K U e)).X q) l

def rowInjection (K : (Singular (Y:=Y)).Subcomplex) (p q : ℕ)
    (l : actualOrderedLabels (ι:=ι) p) :
    (chains (actualIntersectionSpecies K U l)).X q ⟶ actualOrderedRow K U p q :=
  Sigma.ι (fun e : actualOrderedLabels (ι:=ι) p =>
    (chains (actualIntersectionSpecies K U e)).X q) l

def cellInclusion (h : K ≤ L) {p : ℕ} (l : actualOrderedLabels (ι:=ι) p) :
    chains (actualIntersectionSpecies K U l) ⟶ chains (actualIntersectionSpecies L U l) :=
  SSet.chainComplexMap (SSet.Subcomplex.homOfLE (intersectionLE U h l)) rationalCoeff

theorem inclusion_injection (h : K ≤ L) (p q : ℕ)
    (l : actualOrderedLabels (ι:=ι) p) :
    rowInjection U K p q l ≫ rowInclusion U h p q =
      (cellInclusion U h l).f q ≫ rowInjection U L p q l := by
  simp only [rowInjection, rowInclusion, cellInclusion, Sigma.ι_comp_desc]

theorem vertical_injection (K : (Singular (Y:=Y)).Subcomplex) (p q r : ℕ)
    (l : actualOrderedLabels (ι:=ι) p) :
    rowInjection U K p q l ≫ actualVertical K U p q r =
      (chains (actualIntersectionSpecies K U l)).d q r ≫ rowInjection U K p r l := by
  simp only [rowInjection, actualVertical, Sigma.ι_comp_desc]

theorem inclusion_projection (h : K ≤ L) (p q : ℕ)
    (l : actualOrderedLabels (ι:=ι) p) :
    rowInclusion U h p q ≫ rowProjection U L p q l =
      rowProjection U K p q l ≫ (cellInclusion U h l).f q := by
  classical
  apply Sigma.hom_ext
  intro j
  change rowInjection U K p q j ≫ _ = rowInjection U K p q j ≫ _
  rw [←Category.assoc, inclusion_injection, Category.assoc]
  by_cases hj : j=l
  · subst j
    simp [rowProjection, rowInjection]
  · simp [rowProjection, rowInjection, ←Category.assoc, Sigma.ι_π_of_ne _ hj]

theorem vertical_projection (K : (Singular (Y:=Y)).Subcomplex) (p q r : ℕ)
    (l : actualOrderedLabels (ι:=ι) p) :
    actualVertical K U p q r ≫ rowProjection U K p r l =
      rowProjection U K p q l ≫ (chains (actualIntersectionSpecies K U l)).d q r := by
  classical
  apply Sigma.hom_ext
  intro j
  change rowInjection U K p q j ≫ _ = rowInjection U K p q j ≫ _
  rw [←Category.assoc, vertical_injection, Category.assoc]
  by_cases hj : j=l
  · subst j
    simp [rowProjection, rowInjection]
  · simp [rowProjection, rowInjection, ←Category.assoc, Sigma.ι_π_of_ne _ hj]

theorem row_reassemble (K : (Singular (Y:=Y)).Subcomplex) (p q : ℕ)
    [Fintype (actualOrderedLabels (ι:=ι) p)] (y : actualOrderedRow K U p q) :
    (∑ l, (rowInjection U K p q l).hom ((rowProjection U K p q l).hom y)) = y := by
  classical
  have hh : (∑ l, rowProjection U K p q l ≫ rowInjection U K p q l) = 𝟙 _ := by
    apply Sigma.hom_ext
    intro j
    simp only [Preadditive.comp_sum, Category.comp_id, ←Category.assoc]
    rw [Finset.sum_eq_single j]
    · simp [rowProjection, rowInjection]
    · intro l hl hlj
      rw [show Sigma.ι _ j ≫ rowProjection U K p q l = 0 by
        exact Sigma.ι_π_of_ne _ hlj.symm, zero_comp]
    · simp
  have hh' := ConcreteCategory.congr_hom hh y
  simpa using hh'

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P022Rows
