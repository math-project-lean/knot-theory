import KnotHolonomy.ContractRevision20261030.PublicHilbertCompactOperatorAudit
import KnotHolonomy.ContractRevision20261030.HilbertFiniteCokernel
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Operator.Banach

/-!
SOURCE_ONLY: this local caller has not been elaborated or kernel checked.

Only the real Hilbert direction required by the original whole graph is
provided: 1 minus compact has Fredholm index zero, and adding a compact
map preserves a GIVEN Fredholm operator and its integer index.

The imported public compact-operator source is unmodified EllipticPDE at
commit 0ccb4cf910ea8f14c63247869d2f640203e03a4f, Apache-2.0, by Alejandro
Soto Franco. Its exact source and the six needed declarations passed the
separate kernel and axiom checks recorded in the public dependency report.

No finite-rank approximation, SVD, general Banach compact-perturbation
theory, PDE index formula, or first reference Fredholm theorem is claimed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology
open scoped InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.RealHilbertCompactFredholmTransfer
open KnotHolonomy.ContractRevision20261030.HilbertFiniteCokernel

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Only the packaging direction used immediately below. Closed range
provides a complete actual range; the open mapping theorem supplies the
strict-map field, while the original Hilbert kernel is complemented. -/
private theorem hilbert_fredholm_of_closed_range_finite
    (T : X →L[ℝ] Y) (hclosed : IsClosed (range T))
    (hker : FiniteDimensional ℝ T.ker)
    (hcoker : FiniteDimensional ℝ (Y ⧸ T.range)) : T.IsFredholm := by
  letI : CompleteSpace T.range := hclosed.completeSpace_coe
  letI : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  refine ⟨?_, hclosed, hker, hcoker, T.ker.isTopCompl_orthogonal.closedComplemented⟩
  change IsQuotientMap T.rangeRestrict
  have hsurj : Surjective T.rangeRestrict := T.toLinearMap.surjective_rangeRestrict
  exact (T.rangeRestrict.isOpenMap hsurj).isQuotientMap T.rangeRestrict.continuous hsurj

/-- The actual Hilbert adjoint, rather than a separately named formal
adjoint, supplies the cokernel and the exact zero index. -/
theorem realHilbert_one_sub_compact_fredholm_index_zero
    (K : X →L[ℝ] X) (hK : IsCompactOperator K) :
    (1-K).IsFredholm ∧ (1-K).index = 0 := by
  let A : X →L[ℝ] X := 1-K
  have hclosed : IsClosed (range A) := hK.isClosed_range_one_sub
  have hker : FiniteDimensional ℝ A.ker := hK.finiteDimensional_ker_one_sub
  have hAdj : ContinuousLinearMap.adjoint A = 1-ContinuousLinearMap.adjoint K := by
    change ContinuousLinearMap.adjoint (1-K : X →L[ℝ] X) = _
    exact ContinuousLinearMap.adjoint_one_sub K
  have hkerAdj : FiniteDimensional ℝ (ContinuousLinearMap.adjoint A).ker := by
    rw [hAdj]
    exact hK.adjoint.finiteDimensional_ker_one_sub
  have hcoker : FiniteDimensional ℝ (X ⧸ A.range) :=
    finiteDimensional_cokernel_of_adjoint_kernel A hclosed hkerAdj
  refine ⟨hilbert_fredholm_of_closed_range_finite A hclosed hker hcoker, ?_⟩
  letI : CompleteSpace A.range := hclosed.completeSpace_coe
  have hquot : Module.finrank ℝ (X ⧸ A.range) =
      Module.finrank ℝ (ContinuousLinearMap.adjoint A).ker := by
    calc
      _ = Module.finrank ℝ A.rangeᗮ :=
        A.range.quotientEquivOrthogonal.toLinearEquiv.finrank_eq
      _ = _ := by rw [A.orthogonal_range]
  have hdim : Module.finrank ℝ (ContinuousLinearMap.adjoint A).ker =
      Module.finrank ℝ A.ker := by
    rw [hAdj]
    exact hK.finrank_ker_one_sub_adjoint_eq
  change A.toLinearMap.index = 0
  rw [LinearMap.index_eq_finrank_sub, hquot, hdim, sub_self]

private theorem realHilbert_one_add_compact_fredholm_index_zero
    (K : X →L[ℝ] X) (hK : IsCompactOperator K) :
    (1+K).IsFredholm ∧ (1+K).index = 0 := by
  simpa only [sub_neg_eq_add] using
    realHilbert_one_sub_compact_fredholm_index_zero (-K) hK.neg

/-- A finite-range defect of the existing continuous quasi-inverse is
compact through its genuine finite-dimensional range. -/
private theorem realHilbert_finite_range_isCompact
    (F : X →L[ℝ] Y) (hF : F.toLinearMap.HasFiniteRange) :
    IsCompactOperator F := by
  letI : FiniteDimensional ℝ F.range :=
    (Submodule.fg_iff_finiteDimensional F.range).mp hF
  exact (isCompactOperator_of_locallyCompactSpace_dom F.rangeRestrict).clm_comp
    F.range.subtypeL

/-- Only the needed real Hilbert compact-perturbation direction.
The first reference Fredholm assumption is explicit and remains an
obligation of the original caller, not a new final contract premise. -/
theorem realHilbert_fredholm_add_compact_index
    (T K : X →L[ℝ] Y) (hT : T.IsFredholm) (hK : IsCompactOperator K) :
    (T+K).IsFredholm ∧ (T+K).index = T.index := by
  obtain ⟨S, hS⟩ := hT.exists_isQuasiInverse
  have hSFred : S.IsFredholm := ContinuousLinearMap.IsFredholm.of_isQuasiInverse hS.symm
  let C : X →L[ℝ] X := S.comp T - 1
  have hCfinite : C.toLinearMap.HasFiniteRange := by
    exact LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp hS.1
  have hC : IsCompactOperator C := realHilbert_finite_range_isCompact C hCfinite
  let D : X →L[ℝ] X := C + S.comp K
  have hD : IsCompactOperator D := hC.add (hK.clm_comp S)
  obtain ⟨hDFred, hDindex⟩ := realHilbert_one_add_compact_fredholm_index_zero D hD
  have hDformula : 1+D = S.comp (T+K) := by
    apply ContinuousLinearMap.ext
    intro x
    change x+((S (T x)-x)+S (K x)) = S (T x+K x)
    rw [map_add]
    abel
  rw [hDformula] at hDFred hDindex
  have hTK : (T+K).IsFredholm := hSFred.comp_iff_right.mp hDFred
  obtain ⟨_hCFred, hCindex⟩ := realHilbert_one_add_compact_fredholm_index_zero C hC
  have hCformula : 1+C = S.comp T := by dsimp [C]; abel
  rw [hCformula] at hCindex
  refine ⟨hTK, ?_⟩
  apply add_left_cancel (a := S.index)
  calc
    S.index+(T+K).index = (S.comp (T+K)).index := (hSFred.index_comp hTK).symm
    _ = 0 := hDindex
    _ = (S.comp T).index := hCindex.symm
    _ = S.index+T.index := hSFred.index_comp hT

#print axioms realHilbert_one_sub_compact_fredholm_index_zero
#print axioms realHilbert_fredholm_add_compact_index
end KnotHolonomy.ContractRevision20261030.RealHilbertCompactFredholmTransfer
end
