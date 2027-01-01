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
local instance literalAllPhysicalFibresGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance literalAllPhysicalFibresGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance literalAllPhysicalFibresGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance literalAllPhysicalFibresGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable [NeZero n]
local notation "TC" => TruePhysicalFrameChart x d S hS hAb anchor
variable (z : ActualOutgoingFilledSeam x d n)
open KnotHolonomy.Dots.Development.ReferenceConnection
def actualFullPhysicalFibre : Type _ := by
  classical
  exact if reg : z.val.1.1∉range d.representative then
    Fiber S.bundle (actualGG24FromRegularSeam x d n S.completion ⟨z,reg⟩).val.2.val
  else ActualRegisteredBranchFibre x d S hS hAb anchor z
include hPositive D20 in
def actualFullPhysicalFrame : V S hS hAb anchor ≃ actualFullPhysicalFibre x d S hS hAb anchor z := by
  classical
  unfold actualFullPhysicalFibre
  by_cases hr : z.val.1.1∉range d.representative
  · rw [dif_pos hr]; exact (actualCanonicalPhysicalFrame x d S hS hAb anchor (actualGG24FromRegularSeam x d n S.completion ⟨z,hr⟩)).toEquiv
  · rw [dif_neg hr]
    have hz : z.val.2∈range (capBranchInclusion x d n) := (capBranchedProjection_divisor_iff x d n _).mp (by
      rw [z.property]; exact (collarKnot_divisor x d _).mpr (Classical.not_not.mp hr))
    exact genuineNormalizedFrameOnBranch x d S hS hAb hPositive anchor D20 z hz
#print axioms actualFullPhysicalFrame
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
