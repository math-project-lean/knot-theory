import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SameFullPhysicalPostingRecenteredWithoutSheetChange
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25TruePostingDensityAndFrameContinuity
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
local instance recenterVectorReadbackGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance recenterVectorReadbackGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance recenterVectorReadbackGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance recenterVectorReadbackGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable [NeZero n] {p : Completion.Surface d.disk} {a b : axisPlane}
variable {ha : a.val∈actualStrictTail S p} {hb : b.val∈actualStrictTail S p}
    {X : FullClockedPosting x d n (NeZero.pos n) S p a}
    (A : ChartFrameDatum x d S hS hAb anchor p a ha X) {s : ℝ} (sp : 0<s)
    (ball : Metric.ball b s ⊆ Metric.ball a A.r) (le : s≤A.r)
local notation "Y" => restrictionOfOriginalFullPosting x d S X sp (ball.trans (Metric.ball_subset_ball A.le)) (le.trans A.le)
theorem actual_frame_recenter_readback (B : ChartFrameDatum x d S hS hAb anchor p b hb Y)
    (q : axisBox b B.r) (v : V S hS hAb anchor) :
    fullRealPostingFrame x d S hS hAb anchor A (recenterFull ((Metric.ball_subset_ball B.le).trans ball) (B.le.trans le) q) v =
      fullRealPostingFrame x d S hS hAb anchor B q v := by
  let sub := (Metric.ball_subset_ball B.le).trans ball
  let sr := B.le.trans le
  let L := fun z : axisBox b B.r=>fullRealPostingFrame x d S hS hAb anchor A (recenterFull sub sr z) v
  let R := fun z : axisBox b B.r=>fullRealPostingFrame x d S hS hAb anchor B z v
  have cl : Continuous L := (fullRealPostingFrame_cont x d S hS hAb anchor A v).comp (recenterFull_cont sub sr)
  have cr : Continuous R := fullRealPostingFrame_cont x d S hS hAb anchor B v
  have reg (u : punctBox (a:=b) (R:=B.r)) : L (incDiskBox u)=R (incDiskBox u) := by
    let u' := recenterPunct sub sr u
    let z : OffAxisSource n (S.atlas.charts p).chart := ⟨origPunctPos u',X.off_axis (punctResize (A.le.trans X.le) u')⟩
    have a₁ := A.physical u' v
    have a₂ := B.physical u v
    apply ((S.atlas.charts p).fiberIsometry z).symm.injective
    exact eq_of_heq (a₁.trans a₂.symm)
  exact congrFun (true_normal_puncture_dense.equalizer cl cr (funext reg)) q
#print axioms actual_frame_recenter_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
