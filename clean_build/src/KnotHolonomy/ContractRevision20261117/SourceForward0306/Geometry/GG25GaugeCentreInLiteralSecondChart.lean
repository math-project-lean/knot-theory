import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ClockedCoordinateWindowReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalLiftedParallelColumns
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualFullChartShrinkToFlatBox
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
local instance literalSecondCentreGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance literalSecondCentreGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance literalSecondCentreGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance literalSecondCentreGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism


open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeDiskPositiveLift SourceCapLocalNativeLift GG15Transport

theorem physical_window_hits_exact_matched_center (P : PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a)
    (b : axisPlane) (hb : b.val∈actualStrictTail S p₂) (matched : F₁ a.val=F₂ b.val) :
    P.base (boxCenter a P.positive)=b.val := by
  let z := P.base (boxCenter a P.positive)
  have post := P.post (boxCenter a P.positive)
  have axisZero : normalProjection z=0 := post.2.2.2.mpr rfl
  have nz := normalUniformizingCoordinates_eq_self_of_axis n z axisZero
  have nb := normalUniformizingCoordinates_eq_self_of_axis n b.val b.property
  have eq : F₂ z=F₂ b.val := post.2.2.1.trans ((congrArg F₁ (boxPost_center a P.positive)).trans matched)
  change (S.atlas.charts p₂).chart.chart (N z)=(S.atlas.charts p₂).chart.chart (N b.val) at eq
  have zs := post.2.1.1; change N z∈(S.atlas.charts p₂).chart.chart.source at zs
  have bs := hb.1; change N b.val∈(S.atlas.charts p₂).chart.chart.source at bs
  exact nz.symm.trans (((S.atlas.charts p₂).chart.chart.injOn zs bs eq).trans nb)
#print axioms physical_window_hits_exact_matched_center
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
