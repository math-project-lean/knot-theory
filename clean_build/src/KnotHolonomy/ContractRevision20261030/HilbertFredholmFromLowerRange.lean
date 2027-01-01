import KnotHolonomy.ContractRevision20261030.CokernelFromLowerRange
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
SOURCE_ONLY until a matching complete kernel-on receipt exists.

Only the needed one-direction transfer to the original high-order spaces.
The high range is a continuous preimage of the lower closed range, while
its kernel and cokernel inject into the lower finite-dimensional ones.
No separate high-order Peetre estimate or equality of maximal domains is
required by this direction. The actual high range-lifting theorem remains
an output obligation and is not added to the final 03.06 Input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261030.HilbertFredholmFromLowerRange
open KnotHolonomy.ContractRevision20261030.CokernelFromLowerRange

variable {X Y X0 Y0 : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup X0] [NormedSpace ℝ X0]
  [NormedAddCommGroup Y0] [NormedSpace ℝ Y0]

/-- Only the literal one-direction range lift is used. -/
theorem range_eq_preimage_of_commuting_lift
    (T : X →L[ℝ] Y) (B : X0 →L[ℝ] Y0)
    (I : X →L[ℝ] X0) (J : Y →L[ℝ] Y0)
    (hcommute : ∀ x, J (T x) = B (I x))
    (hlift : ∀ y, J y ∈ B.range → y ∈ T.range) :
    (T.range : Set Y) = J ⁻¹' (B.range : Set Y0) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨I x, (hcommute x).symm⟩
  · exact hlift y

/-- A faithful actual source readout gives the kernel injection. -/
theorem finiteDimensional_kernel_of_injective_commuting_map
    (T : X →L[ℝ] Y) (B : X0 →L[ℝ] Y0)
    (I : X →L[ℝ] X0) (J : Y →L[ℝ] Y0)
    (hI : Injective I) (hcommute : ∀ x, J (T x) = B (I x))
    (hfinite : FiniteDimensional ℝ B.ker) :
    FiniteDimensional ℝ T.ker := by
  letI := hfinite
  let L : T.ker →ₗ[ℝ] B.ker :=
    (I.toLinearMap.domRestrict T.ker).codRestrict B.ker (by
      intro x
      change B (I x) = 0
      rw [← hcommute]
      have hx : T x = 0 := x.property
      rw [hx, map_zero])
  apply FiniteDimensional.of_injective L
  intro x y hxy
  apply Subtype.ext
  apply hI
  exact congrArg Subtype.val hxy

/-- A complete high Hilbert source and complete high target need only the
actual commuting injection and one-direction range lift into the same
lower Fredholm operator. No index equality is asserted by this transfer. -/
theorem hilbert_fredholm_of_injective_commuting_lower_range
    (T : X →L[ℝ] Y) (B : X0 →L[ℝ] Y0)
    (I : X →L[ℝ] X0) (J : Y →L[ℝ] Y0)
    (hI : Injective I) (hcommute : ∀ x, J (T x) = B (I x))
    (hB : B.IsFredholm)
    (hlift : ∀ y, J y ∈ B.range → y ∈ T.range) :
    T.IsFredholm := by
  have hrange := range_eq_preimage_of_commuting_lift T B I J hcommute hlift
  have hclosed : IsClosed (T.range : Set Y) := by
    rw [hrange]
    exact hB.isClosed_range.preimage J.continuous
  have hker : FiniteDimensional ℝ T.ker :=
    finiteDimensional_kernel_of_injective_commuting_map T B I J hI hcommute hB.finite_ker
  have hcoker : FiniteDimensional ℝ (Y ⧸ T.range) :=
    finiteDimensional_cokernel_of_commuting_lower_range
      T.toLinearMap B.toLinearMap I.toLinearMap J.toLinearMap
      hcommute hlift hB.finite_coker
  letI : CompleteSpace T.range := hclosed.completeSpace_coe
  letI : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  refine ⟨?_, hclosed, hker, hcoker, T.ker.isTopCompl_orthogonal.closedComplemented⟩
  change IsQuotientMap T.rangeRestrict
  have hsurj : Surjective T.rangeRestrict := T.toLinearMap.surjective_rangeRestrict
  exact (T.rangeRestrict.isOpenMap hsurj).isQuotientMap T.rangeRestrict.continuous hsurj

#print axioms range_eq_preimage_of_commuting_lift
#print axioms finiteDimensional_kernel_of_injective_commuting_map
#print axioms hilbert_fredholm_of_injective_commuting_lower_range
end KnotHolonomy.ContractRevision20261030.HilbertFredholmFromLowerRange
end
