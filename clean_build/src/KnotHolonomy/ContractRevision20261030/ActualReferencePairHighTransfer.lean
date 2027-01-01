import KnotHolonomy.ContractRevision20261030.ActualReferencePairClosure
import KnotHolonomy.ContractRevision20261030.HilbertFredholmFromLowerRange

/-!
SOURCE_ONLY until the matching complete kernel-on receipt passes.

Specialize the minimal one-direction transfer to the literal original
order-m source, genuine order-(m-1) target, and the closed SAME-core pair
space. Only a range lift for a genuine original high target is required.
No equality of maximal domains and no global high-order estimate are
assumed or claimed. In particular a weak Hm representative alone is not
silently identified with an element of the original core closure.

The pair Fredholm theorem and this one-direction original range lift
remain output proof obligations, not additions to the final Input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairHighTransfer
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.DomainSubmodules
open KnotHolonomy.ContractRevision20261029.ActualRegularWholeGraph
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open HilbertFredholmFromLowerRange

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- Only outputs in the original high target need to be lifted. This
exact range equality contains no assertion about arbitrary low data. -/
theorem actualReference_range_eq_pair_preimage
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hlift : ∀ y : actualGraphTarget S,
      actualHighToBaseTarget S y ∈ (actualReferencePairOutput S D0).range →
        y ∈ D0.range) :
    (D0.range : Set (actualGraphTarget S)) =
      (actualHighToBaseTarget S) ⁻¹' ((actualReferencePairOutput S D0).range :
        Set (actualAuxiliaryTarget S)) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨actualReferenceHighToPair S D0 x,
      actualReferencePairOutput_high S D0 x⟩
  · exact hlift y

include hS in
/-- The minimal lower-range theorem applied to the SAME actual carriers.
It proves Fredholmness, without asserting equality of the two indices. -/
theorem actualReference_fredholm_of_pair_range_lift
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hpair : (actualReferencePairOutput S D0).IsFredholm)
    (hlift : ∀ y : actualGraphTarget S,
      actualHighToBaseTarget S y ∈ (actualReferencePairOutput S D0).range →
        y ∈ D0.range) :
    D0.IsFredholm := by
  letI : CompleteSpace (actualGraphSource S) :=
    (revisedSourceSubmodule_isClosed S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order).completeSpace_coe
  letI : CompleteSpace (actualGraphTarget S) :=
    (revisedTargetSubmodule_isClosed S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order).completeSpace_coe
  let NX : NormedSpace ℝ (actualGraphSource S) := inferInstance
  let IX : InnerProductSpace ℝ (actualGraphSource S) :=
    { (inferInstance : InnerProductSpace ℝ (actualGraphSource S)) with
      toNormedSpace := NX }
  have hgeneric := @hilbert_fredholm_of_injective_commuting_lower_range
    (actualGraphSource S) (actualGraphTarget S)
    (actualReferencePairSpace S D0) (actualAuxiliaryTarget S)
    inferInstance IX inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
  exact hgeneric D0 (actualReferencePairOutput S D0)
    (actualReferenceHighToPair S D0) (actualHighToBaseTarget S)
    (actualReferenceHighToPair_injective S hS D0)
    (fun x => (actualReferencePairOutput_high S D0 x).symm) hpair hlift

#print axioms actualReference_range_eq_pair_preimage
#print axioms actualReference_fredholm_of_pair_range_lift
end KnotHolonomy.ContractRevision20261030.ActualReferencePairHighTransfer
end
