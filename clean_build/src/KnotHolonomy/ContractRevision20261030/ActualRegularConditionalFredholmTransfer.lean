import KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
import KnotHolonomy.ContractRevision20261030.RealHilbertCompactPointwise

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Only the conditional transfer on the SAME original whole-graph source
and genuine closed target. The input hFredholm is deliberately visible:
the first reference Fredholm theorem is still OPEN and must be proved
from the original setup; it is not added to the final 03.06 contract.
No numerical reference index or uniform large-nu/small-delta conclusion
is supplied here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261030.ActualRegularConditionalFredholmTransfer
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.DomainSubmodules
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
open KnotHolonomy.ContractRevision20261030.RealHilbertCompactPointwise

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

/-- Specialize the already proved abstract compact-difference theorem once
on the literal original graph carriers. The canonical NormedSpace parents
are explicitly retained in the auxiliary inner-product structures. -/
theorem actualWholeGraph_fredholm_index_of_compact_difference
    (Du D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hFredholm : D0.IsFredholm)
    (hcompact : IsCompactOperator (Du-D0)) :
    Du.IsFredholm ∧ Du.index = D0.index := by
  letI : CompleteSpace (actualGraphSource S) :=
    (revisedSourceSubmodule_isClosed S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order).completeSpace_coe
  letI : CompleteSpace (actualGraphTarget S) :=
    (revisedTargetSubmodule_isClosed S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order).completeSpace_coe
  trace "ACTUAL_TRANSFER_STAGE_1_COMPLETENESS_READY"
  have hpointwise : IsCompactOperator
      (fun x : actualGraphSource S => Du x - D0 x) := hcompact
  trace "ACTUAL_TRANSFER_STAGE_2_POINTWISE_DIFFERENCE_READY"
  let NX : NormedSpace ℝ (actualGraphSource S) := inferInstance
  let NY : NormedSpace ℝ (actualGraphTarget S) := inferInstance
  let IX : InnerProductSpace ℝ (actualGraphSource S) :=
    { (inferInstance : InnerProductSpace ℝ (actualGraphSource S)) with
      toNormedSpace := NX }
  let IY : InnerProductSpace ℝ (actualGraphTarget S) :=
    { (inferInstance : InnerProductSpace ℝ (actualGraphTarget S)) with
      toNormedSpace := NY }
  trace "ACTUAL_TRANSFER_STAGE_3_EXISTING_NORMEDSPACE_PARENTS_READY"
  have hgeneric := @realHilbert_fredholm_index_of_compact_pointwise_difference
    (actualGraphSource S) (actualGraphTarget S)
    inferInstance IX inferInstance inferInstance IY inferInstance
  trace "ACTUAL_TRANSFER_STAGE_4_GENERIC_INSTANTIATION_READY"
  have hmaps := hgeneric Du D0
  trace "ACTUAL_TRANSFER_STAGE_5_MAP_ARGUMENTS_READY"
  have hgiven := hmaps hFredholm
  trace "ACTUAL_TRANSFER_STAGE_6_FREDHOLM_ARGUMENT_READY"
  have htransfer := hgiven hpointwise
  trace "ACTUAL_TRANSFER_STAGE_7_RESULT_READY"
  exact htransfer

/-- Both directions are only for a compact difference of the same actual
carriers; neither direction supplies the first reference Fredholm theorem. -/
theorem actualWholeGraph_index_relation_iff_of_compact_difference
    (T T0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hcompact : IsCompactOperator (T-T0)) (i : ℤ) :
    (T.IsFredholm ∧ T.index = i) ↔ (T0.IsFredholm ∧ T0.index = i) := by
  constructor
  · rintro ⟨hT,hi⟩
    have hneg : IsCompactOperator (-(T-T0) : actualGraphSource S →L[ℝ] actualGraphTarget S) :=
      hcompact.neg
    have hback : IsCompactOperator (T0-T) := by
      simpa only [neg_sub] using hneg
    obtain ⟨h0,hindex⟩ := actualWholeGraph_fredholm_index_of_compact_difference S T0 T hT hback
    exact ⟨h0,hindex.trans hi⟩
  · rintro ⟨h0,hi⟩
    obtain ⟨hT,hindex⟩ := actualWholeGraph_fredholm_index_of_compact_difference S T T0 h0 hcompact
    exact ⟨hT,hindex.trans hi⟩

include hS hphi in
theorem actualRegularWholeGraph_fredholm_index_of_reference
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (a : ASDAdjoint.CovariantTensor S.bundle 1)
    (ha : KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order u a)
    (Du D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hu : actualGraphRealizes S a Du)
    (h0 : actualGraphRealizes S (fun _ => 0) D0)
    (hFredholm : D0.IsFredholm) :
    Du.IsFredholm ∧ Du.index = D0.index := by
  have hcompact : IsCompactOperator
      (Du-D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :=
    actualRegularWholeGraph_background_difference_isCompact
      S hS hphi u a ha Du D0 hu h0
  exact actualWholeGraph_fredholm_index_of_compact_difference S Du D0 hFredholm hcompact

#print axioms actualWholeGraph_fredholm_index_of_compact_difference
#print axioms actualWholeGraph_index_relation_iff_of_compact_difference
#print axioms actualRegularWholeGraph_fredholm_index_of_reference
end KnotHolonomy.ContractRevision20261030.ActualRegularConditionalFredholmTransfer
end
