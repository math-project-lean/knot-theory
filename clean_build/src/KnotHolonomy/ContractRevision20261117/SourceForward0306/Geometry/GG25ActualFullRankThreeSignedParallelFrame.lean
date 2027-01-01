import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ExactOneIsometryOnWholePosting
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
local instance fullLieFrameComponentGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance fullLieFrameComponentGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance fullLieFrameComponentGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance fullLieFrameComponentGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism


open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeDiskPositiveLift SourceCapLocalNativeLift GG15Transport



structure ChartFrameDatum [NeZero n] (p : Completion.Surface d.disk) (a : axisPlane) (ht : a.val∈actualStrictTail S p)
    (P : FullClockedPosting x d n (NeZero.pos n) S p a) where
  r : ℝ
  hr : 0<r
  le : r≤P.r
  inside : ∀ z : axisBox a r,boxPost z∈fixedNativeBox a.val (actualFlatMetricRadius S hS hAb p a.val ht) ∩ actualStrictTail S p
  seedIso : V S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel
  bracket : ∀ v w,seedIso (originalFibreBracket v w)=actualModelBracket (seedIso v) (seedIso w)
  physical : ∀ (q : punctBox (a:=a) (R:=r)) v,
    HEq (((S.atlas.charts p).fiberIsometry ⟨origPunctPos q,P.off_axis (punctResize (le.trans P.le) q)⟩).symm
      (actualLocalColourField S hS p a.val (origPunctPos q) (seedIso v)))
      (actualCanonicalPhysicalFrame x d S hS hAb anchor (P.lift (punctResize (le.trans P.le) q)) v)
include hPositive D20 in
theorem actualChartFrameDatum [NeZero n] (p : Completion.Surface d.disk) (a : axisPlane) (ht : a.val∈actualStrictTail S p)
    (P : FullClockedPosting x d n (NeZero.pos n) S p a) : Nonempty (ChartFrameDatum x d S hS hAb anchor p a ht P) := by
  obtain ⟨r,hr,le,ins,E,lie,post⟩ := actual_single_normalizing_isometry x d S hS hAb hPositive anchor D20 p a ht P
  exact ⟨⟨r,hr,le,ins,E,lie,post⟩⟩
variable [NeZero n] {p : Completion.Surface d.disk} {a : axisPlane} {ht : a.val∈actualStrictTail S p}
  {P : FullClockedPosting x d n (NeZero.pos n) S p a} (A : ChartFrameDatum x d S hS hAb anchor p a ht P)
def fullRealPostingFrame (q : axisBox a A.r) : V S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel :=
  A.seedIso.trans (actualFlatMetricFrame S hS hAb p a.val ht (boxPost q) (A.inside q).1)
theorem fullRealPostingFrame_lie (q : axisBox a A.r) (v w : V S hS hAb anchor) :
    fullRealPostingFrame x d S hS hAb anchor A q (originalFibreBracket v w)=
      actualModelBracket (fullRealPostingFrame x d S hS hAb anchor A q v) (fullRealPostingFrame x d S hS hAb anchor A q w) := by
  simp only [fullRealPostingFrame,LinearIsometryEquiv.trans_apply,A.bracket,actualFlatMetricFrame_bracket]
theorem fullRealPostingFrame_volume (q : axisBox a A.r) (u v w : V S hS hAb anchor) :
    (1/2:ℝ)*inner ℝ (actualModelBracket (fullRealPostingFrame x d S hS hAb anchor A q u) (fullRealPostingFrame x d S hS hAb anchor A q v))
      (fullRealPostingFrame x d S hS hAb anchor A q w)=fibreVolume S hS hAb anchor u v w := by
  rw [←fullRealPostingFrame_lie,(fullRealPostingFrame x d S hS hAb anchor A q).inner_map_map]; rfl
theorem fullRealPostingFrame_smooth (v : V S hS hAb anchor) : ContDiffOn ℝ ∞ (fun y=>actualLocalColourField S hS p a.val y (A.seedIso v))
    (fixedNativeBox a.val (actualFlatMetricRadius S hS hAb p a.val ht)) :=
  ((actualLocalColourField_smooth S hS p a.val ht.1).mono (actualFlatMetricBox_in_metric S hS hAb p a.val ht)).clm_apply contDiffOn_const
theorem fullRealPostingFrame_parallel (q : axisBox a A.r) (w : Model 4) (v : V S hS hAb anchor) :
    fderiv ℝ (fun y=>actualLocalColourField S hS p a.val y (A.seedIso v)) (boxPost q) w+
      actualReferenceCoverCoefficients S hS p (boxPost q) w (fullRealPostingFrame x d S hS hAb anchor A q v)=0 :=
  actualFlatMetricVector_parallel S hS hAb p a.val ht (boxPost q) (A.inside q).1 w _
#print axioms actualChartFrameDatum
#print axioms fullRealPostingFrame_lie
#print axioms fullRealPostingFrame_volume
#print axioms fullRealPostingFrame_smooth
#print axioms fullRealPostingFrame_parallel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
