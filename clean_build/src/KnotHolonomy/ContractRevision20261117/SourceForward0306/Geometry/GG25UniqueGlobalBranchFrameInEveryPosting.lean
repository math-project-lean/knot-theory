import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25QuotientByGenuineCorrectedFibreChanges
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
open MeasureTheory
open GG26CanonicalFibre KnotHolonomy.FullContracts20261013.ASDNormalConventions
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
variable {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)




open GG21AdjointConjugation
local instance registeredUniqueFrameGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance registeredUniqueFrameGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance registeredUniqueFrameGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance registeredUniqueFrameGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable [NeZero n]
local notation "TC" => TruePhysicalFrameChart x d S hS hAb anchor
variable (z : ActualOutgoingFilledSeam x d n)
include hPositive D20 in
theorem normalized_branch_frame_reads_every_original_chart (br : z.val.2∈range (capBranchInclusion x d n))
    (u : RegisteredAt x d S hS hAb anchor z) (v : V S hS hAb anchor) :
    inTrueChart x d S hS hAb anchor z u (registeredFrameAtCenter x d S hS hAb anchor u.val v)=
      genuineNormalizedFrameOnBranch x d S hS hAb hPositive anchor D20 z br v := by
  let E := genuineNormalizedFrameOnBranch x d S hS hAb hPositive anchor D20 z br
  apply E.symm.injective
  rw [E.symm_apply_apply]
  exact (registeredFrameAtCenter x d S hS hAb anchor u.val).symm_apply_apply v
include hPositive D20 in
theorem normalized_branch_frame_unique (br : z.val.2∈range (capBranchInclusion x d n))
    (T : V S hS hAb anchor → ActualRegisteredBranchFibre x d S hS hAb anchor z)
    (agreement : ∀ u : RegisteredAt x d S hS hAb anchor z, ∀ v,
      T v=inTrueChart x d S hS hAb anchor z u (registeredFrameAtCenter x d S hS hAb anchor u.val v)) :
    T=(genuineNormalizedFrameOnBranch x d S hS hAb hPositive anchor D20 z br : V S hS hAb anchor → _) := by
  obtain ⟨U,hu⟩ := original_divisor_covered_by_registered_frame x d S hS hAb hPositive anchor D20 z br
  let u : RegisteredAt x d S hS hAb anchor z := ⟨U,hu⟩
  exact funext (fun v=>(agreement u v).trans (normalized_branch_frame_reads_every_original_chart x d S hS hAb hPositive anchor D20 z br u v))
#print axioms normalized_branch_frame_reads_every_original_chart
#print axioms normalized_branch_frame_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
