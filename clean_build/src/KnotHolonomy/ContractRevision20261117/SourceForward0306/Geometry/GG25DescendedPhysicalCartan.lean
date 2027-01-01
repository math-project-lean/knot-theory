import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualGG26IsotropyAxisReadback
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
local instance actualCartanPhysGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance actualCartanPhysGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance actualCartanPhysGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance actualCartanPhysGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
def actualRepresentative (q : physicalEndOpen S.completion true) : ActualPulledEndCover x d S :=
  ⟨(actualPhysicalLocalLift x d S.completion n q q,q),actualPhysicalLocalLift_projection x d S.completion n q q⟩
def descendedOriginalCartan (q : physicalEndOpen S.completion true) : Fiber S.bundle q.val :=
  actualCanonicalPhysicalFrame x d S hS hAb anchor (actualRepresentative x d S q) (Cartan S hS hAb anchor)
include hPositive D20 in
theorem descendedCartan_on_every_sheet [NeZero n] (e : ActualPulledEndCover x d S) :
    descendedOriginalCartan x d S hS hAb anchor e.val.2 =
      actualCanonicalPhysicalFrame x d S hS hAb anchor e (Cartan S hS hAb anchor) := by
  let q := e.val.2
  let a := actualRepresentative x d S q
  obtain ⟨k,_,hk⟩ := actualOutgoingSheet_orbit_positive x d n S.completion a e rfl
  have hh := actualFrame_iterate_signedForward x d S hS hAb hPositive anchor D20 k a (Cartan S hS hAb anchor)
  rw [hk,rho_Cartan] at hh
  exact (eq_of_heq hh).symm
include hPositive D20 in
theorem cartanSeed_literal_physical [NeZero n] (A : OriginalColumnSeed x d S hS hAb p) :
    originalCol x d S hS hAb anchor A (Cartan S hS hAb anchor) A.seed =
    (S.atlas.charts p).fiberIsometry (seedPoint x d S hS hAb A)
      (descendedOriginalCartan x d S hS hAb anchor (seedLift x d S hS hAb A).val.2) := by
  rw [descendedCartan_on_every_sheet x d S hS hAb hPositive anchor D20]; exact original_seed_column_physical x d S hS hAb anchor A _
#print axioms descendedCartan_on_every_sheet
#print axioms cartanSeed_literal_physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
