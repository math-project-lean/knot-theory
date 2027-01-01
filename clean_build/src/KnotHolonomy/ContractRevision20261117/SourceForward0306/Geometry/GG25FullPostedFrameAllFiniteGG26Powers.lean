import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25LiteralGG26GeneratorOnEntireSpecifiedFrame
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
local instance allGG26ClockFrameGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance allGG26ClockFrameGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance allGG26ClockFrameGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance allGG26ClockFrameGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism


open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeDiskPositiveLift SourceCapLocalNativeLift GG15Transport






open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

variable [NeZero n] {p : Completion.Surface d.disk} {a : axisPlane} {ha : a.val∈actualStrictTail S p}
  {X : FullClockedPosting x d n (NeZero.pos n) S p a} (A : ChartFrameDatum x d S hS hAb anchor p a ha X)
include hPositive D20 in
theorem true_GG26_every_power_in_one_specified_frame (i : ℕ) (q : axisBox a A.r) (v : V S hS hAb anchor) :
    GG26.originalFiniteIsometry S.bundle (S.atlas.charts p) (i:ZMod n) (fullRealPostingFrame x d S hS hAb anchor A q v)=
      fullRealPostingFrame x d S hS hAb anchor A ((physicalFullPositive n (NeZero.pos n))^[i] q) (rho S hS hAb anchor (i:ZMod n) v) := by
  induction i with
  | zero =>
    simp only [Nat.cast_zero,GG26.originalFiniteIsometry_zero,rho_zero]; rfl
  | succ i ih =>
    rw [Nat.cast_succ,add_comm (i:ZMod n) 1,GG26.originalFiniteIsometry_add,ih,iterate_succ_apply',rho_add]
    exact true_GG26_generator_in_one_specified_frame x d S hS hAb hPositive anchor D20 A _ _
open KnotHolonomy.ContractRevision20261114.ActualCapFilledPositiveDeckPeriod074
open SourceCapFullDiskTransition SourceActualCapPositiveDeck
theorem original_ordinary_and_divisor_deck_period [NeZero n] (z : ActualOutgoingFilledSeam x d n) :
    (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[n] z=z := by
  let pr := fun w : ActualOutgoingFilledSeam x d n=>w.val.2
  have sd : Semiconj pr (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n)) (capFilledPositiveDeck x d n) := fun _=>rfl
  apply (GG02.outgoingSeamToFull_open x d (n:=n)).injective
  apply Subtype.ext
  exact (sd.iterate_right n z).trans (congrFun (capFilledPositiveDeck_iterate_period x d n) (pr z))
#print axioms true_GG26_every_power_in_one_specified_frame
#print axioms original_ordinary_and_divisor_deck_period
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
