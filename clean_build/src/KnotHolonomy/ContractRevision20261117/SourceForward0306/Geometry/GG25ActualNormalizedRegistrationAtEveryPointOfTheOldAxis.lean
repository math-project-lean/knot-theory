import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25RegisteredNormalizedOpenChartOfEveryBranch
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualGG24NormalizationSurvivesRecentering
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
local instance everyAxisPointGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance everyAxisPointGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance everyAxisPointGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance everyAxisPointGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable [NeZero n]
local notation "TC" => TruePhysicalFrameChart x d S hS hAb anchor
include hPositive D20 in
theorem registered_patch_preserves_its_own_frame_at_every_axis_point
    (T : TC) (q : axisBox T.a T.A.r) (axis : q.2.val=0) :
    ∃ U : TC, registeredCenter x d S hS hAb anchor U=registeredFilled x d S hS hAb anchor T q ∧
      ∀ v, registeredFrameAtCenter x d S hS hAb anchor U v=fullRealPostingFrame x d S hS hAb anchor T.A q v := by
  let b := q.1.val
  have hp : boxPost q=b.val := by simp only [boxPost,axisBoxJoin,axis,map_zero,add_zero,b]
  have hb : b.val∈actualStrictTail S T.p := hp ▸ (T.A.inside q).2
  obtain ⟨s,sp,le,ball⟩ := original_axis_point_has_subbox q.1
  let Y := restrictionOfOriginalFullPosting x d S T.X sp (ball.trans (Metric.ball_subset_ball T.A.le)) (le.trans T.A.le)
  obtain ⟨B⟩ := actualChartFrameDatum x d S hS hAb hPositive anchor D20 T.p b hb Y
  obtain ⟨t,tp,tB,tY,em⟩ := actual_full_posting_open_embedding x d n S hS hAb T.p b hb Y B.r B.hr
  let B' := restrictPhysicalDatum x d S hS hAb anchor B tp tB
  let z := registeredFilled x d S hS hAb anchor T q
  have out : uniformizingMap S.completion n (S.atlas.charts T.p).chart b.val∈actualEndOpen S.completion true := by
    have e := T.X.physical (boxIncl T.A.le q)
    change originalCollarAmbient x d S.completion true z.val.1=uniformizingMap S.completion n (S.atlas.charts T.p).chart (boxPost q) at e
    rw [hp] at e
    rw [←e]
    exact (actualEndDiffeomorph S.completion true (z.val.1.1,capAttachmentShift x d z.val.1.2)).property
  let U : TC := ⟨T.p,b,hb,Y,B',em,out⟩
  let c := boxCenter b B'.hr
  let iq := recenterFull ((Metric.ball_subset_ball B'.le).trans ball) (B'.le.trans le) c
  have eq : iq=q := by
    apply Prod.ext
    · exact Subtype.ext rfl
    · exact Subtype.ext axis.symm
  refine ⟨U,?_,?_⟩
  · exact congrArg (registeredFilled x d S hS hAb anchor T) eq
  · intro v
    exact (actual_frame_recenter_readback x d S hS hAb anchor T.A sp ball le B' c v).symm.trans
      (congrArg (fun w=>fullRealPostingFrame x d S hS hAb anchor T.A w v) eq)
#print axioms registered_patch_preserves_its_own_frame_at_every_axis_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
