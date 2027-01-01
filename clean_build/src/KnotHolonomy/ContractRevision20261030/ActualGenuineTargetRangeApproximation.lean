import KnotHolonomy.ContractRevision20261030.DenseCoreFiniteCokernelCorrection
import KnotHolonomy.ContractRevision20261030.ActualReferencePairClosure
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY until matching complete kernel-on receipts exist.

The original scalar/self-dual smooth target core can be corrected into the
range of the SAME low pair operator while retaining convergence in the
original high target norm. The finite correction is chosen once before y.
It retains the original TwoForm/self-duality witness through the verified
linear TargetCoreSet; no unrestricted rank-two correction is introduced.

Low closed range and finite cokernel are intermediate obligations proved
by the separate actual pair argument. This construction does not supply
the original high source lift, its global jet estimates or numeric index.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology

namespace KnotHolonomy.ContractRevision20261030.ActualGenuineTargetRangeApproximation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.DomainSubmodules
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open DenseCoreFiniteCokernelCorrection

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- Exactly the original genuine target core, as a submodule of its high
completion. Membership still includes the actual self-dual TwoForm. -/
def actualGenuineHighTargetCore : Submodule ℝ (actualGraphTarget S) :=
  (revisedTargetCoreSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint S.order).comap
      (revisedTargetSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order).subtype

private theorem actualGenuineHighTargetCore_dense :
    DenseRange (actualGenuineHighTargetCore S).subtypeL := by
  apply (actualGenuineTargetCore_dense S).mono
  rintro y ⟨v,rfl⟩
  exact ⟨⟨⟨v.val,subset_closure v.property⟩,v.property⟩,rfl⟩

/-- A single genuine smooth finite correction for the low cokernel. -/
theorem actualGenuineTarget_cokernel_correction
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hclosed : IsClosed ((actualReferencePairOutput S D0).range :
      Set (actualAuxiliaryTarget S)))
    (hfinite : FiniteDimensional ℝ
      (actualAuxiliaryTarget S ⧸ (actualReferencePairOutput S D0).range)) :
    ∃ E : (actualAuxiliaryTarget S ⧸ (actualReferencePairOutput S D0).range)
        →L[ℝ] actualGraphTarget S,
      (∀ q, E q ∈ actualGenuineHighTargetCore S) ∧
      ∀ q, (actualReferencePairOutput S D0).range.mkQ
        (actualHighToBaseTarget S (E q)) = q := by
  let B := actualReferencePairOutput S D0
  letI : IsClosed (B.range : Set (actualAuxiliaryTarget S)) := hclosed
  letI := hfinite
  let F := B.range.mkQL.comp (actualHighToBaseTarget S)
  have hF : DenseRange F := B.range.mkQ_surjective.denseRange.comp
    (actualHighToBaseTarget_dense S) B.range.mkQL.continuous
  exact exists_dense_core_rightInverse (actualGenuineHighTargetCore S)
    (actualGenuineHighTargetCore_dense S) F hF

/-- Every actual high target whose zero jet belongs to the low range is
the high-norm limit of genuine smooth targets lying exactly in that range.
This is only target approximation, not original high source solvability. -/
theorem actualGenuineTarget_lowRange_sequence
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hclosed : IsClosed ((actualReferencePairOutput S D0).range :
      Set (actualAuxiliaryTarget S)))
    (hfinite : FiniteDimensional ℝ
      (actualAuxiliaryTarget S ⧸ (actualReferencePairOutput S D0).range))
    (y : actualGraphTarget S)
    (hy : actualHighToBaseTarget S y ∈ (actualReferencePairOutput S D0).range) :
    ∃ a : ℕ → actualGraphTarget S,
      (∀ n, a n ∈ actualGenuineHighTargetCore S) ∧
      (∀ n, actualHighToBaseTarget S (a n) ∈ (actualReferencePairOutput S D0).range) ∧
      Tendsto a atTop (𝓝 y) := by
  let B := actualReferencePairOutput S D0
  letI : IsClosed (B.range : Set (actualAuxiliaryTarget S)) := hclosed
  letI := hfinite
  let F := B.range.mkQL.comp (actualHighToBaseTarget S)
  have hF : DenseRange F := B.range.mkQ_surjective.denseRange.comp
    (actualHighToBaseTarget_dense S) B.range.mkQL.continuous
  have hy0 : F y = 0 := (Submodule.Quotient.mk_eq_zero B.range).mpr hy
  obtain ⟨a,ha,hFa,hay⟩ := exists_dense_core_kernel_sequence
    (actualGenuineHighTargetCore S) (actualGenuineHighTargetCore_dense S) F hF y hy0
  refine ⟨a,ha,?_,hay⟩
  intro n
  exact (Submodule.Quotient.mk_eq_zero B.range).mp (hFa n)

#print axioms actualGenuineTarget_cokernel_correction
#print axioms actualGenuineTarget_lowRange_sequence
end KnotHolonomy.ContractRevision20261030.ActualGenuineTargetRangeApproximation
end
