import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PhysicalCartanOriginalProductLaw
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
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
local instance boundaryODECNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance boundaryODECNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance boundaryODECOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance boundaryODECOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
open GG21PhysicalCoefficient
def actualInitialCartanColour :=
  actualBoundaryPathAction x d S hAb (actualInitialBoundaryPath x d S hS hAb anchor)
    (actualInitialEndFrame x d S hS hAb anchor (Cartan S hS hAb anchor))
include hPositive D20 in
theorem trueBoundaryCartan_on_each_spatial_lift [NeZero n] (b : ActualBoundaryCover x d n) :
    actualCartanBoundaryValue x d S hS hAb anchor (actualBoundaryCoverProjection x d n b)=
      actualChosenCoverModelFrame x d S hAb b (actualInitialCartanColour x d S hS hAb anchor) := by
  let q := actualPhysicalEndSection S.completion true (actualBoundaryCoverProjection x d n b)
  let e : ActualPulledEndCover x d S := ⟨(b,q),(actualPhysicalEndProjection_section S.completion true _).symm⟩
  change originalAdjointEndFrame S.bundle true q.val q.property (descendedOriginalCartan x d S hS hAb anchor e.val.2)=_
  rw [descendedCartan_on_every_sheet x d S hS hAb hPositive anchor D20 e]
  let E := originalAdjointEndFrame S.bundle true q.val q.property
  exact E.apply_symm_apply _
#print axioms trueBoundaryCartan_on_each_spatial_lift
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
