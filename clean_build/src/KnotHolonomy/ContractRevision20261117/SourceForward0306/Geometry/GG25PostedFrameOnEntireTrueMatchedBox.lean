import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25RegularFramesReadOriginalGauge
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
local instance allAxisExplicitGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance allAxisExplicitGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance allAxisExplicitGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance allAxisExplicitGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism


open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeDiskPositiveLift SourceCapLocalNativeLift GG15Transport






include hPositive D20 in
theorem posted_full_frames_glue_across_the_axis [NeZero n] (p₁ p₂ : Completion.Surface d.disk) (a b : axisPlane)
    {ha : a.val∈actualStrictTail S p₁} {hb : b.val∈actualStrictTail S p₂}
    {X : FullClockedPosting x d n (NeZero.pos n) S p₁ a} {Y : FullClockedPosting x d n (NeZero.pos n) S p₂ b}
    (A : ChartFrameDatum x d S hS hAb anchor p₁ a ha X) (B : ChartFrameDatum x d S hS hAb anchor p₂ b hb Y)
    (P : PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a) {r : ℝ} (le : r≤A.r)
    (θ : C(axisBox a r,axisBox b B.r)) (k : ℕ)
    (win : ∀ q : axisBox a r,boxPost q∈P.W)
    (location : ∀ q,boxTotal P.base (boxPost q)=boxPost (θ q))
    (clockMatch : ∀ q,(actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[k] (X.F (boxIncl (le.trans A.le) q))=Y.F (boxIncl B.le (θ q)))
    (reg : ∀ q : punctBox (a:=a) (R:=r),(θ (incDiskBox q)).2.val≠0) :
    ∀ (q : axisBox a r) v, P.J (boxPost q) (fullRealPostingFrame x d S hS hAb anchor A (boxIncl le q) v)=
      fullRealPostingFrame x d S hS hAb anchor B (θ q) (rho S hS hAb anchor (k:ZMod n) v) := by
  intro q v
  let α (z : axisBox a r) := P.J (boxPost z) (fullRealPostingFrame x d S hS hAb anchor A (boxIncl le z) v)
  let β (z : axisBox a r) := fullRealPostingFrame x d S hS hAb anchor B (θ z) (rho S hS hAb anchor (k:ZMod n) v)
  have cj : Continuous (fun z : axisBox a r=>P.J (boxPost z)) := continuous_iff_continuousAt.mpr (fun z=>
    (P.smoothJ.continuousOn.continuousAt (P.isOpen.mem_nhds (win z))).comp true_full_boxPost_cont.continuousAt)
  have ca : Continuous α := cj.clm_apply ((fullRealPostingFrame_cont x d S hS hAb anchor A v).comp (boxIncl_cont le))
  have cb : Continuous β := (fullRealPostingFrame_cont x d S hS hAb anchor B _).comp θ.continuous
  have rd (z : punctBox (a:=a) (R:=r)) : α (incDiskBox z)=β (incDiskBox z) := by
    let w := θ (incDiskBox z)
    let w' : punctBox (a:=b) (R:=B.r) := (w.1,⟨w.2.val,reg z,w.2.property⟩)
    exact actual_two_full_frames_read_genuine_J x d S hS hAb hPositive anchor D20 p₁ p₂ a b A B P (punctResize le z) w' k (clockMatch (incDiskBox z)) (win (incDiskBox z)) (location (incDiskBox z)) v
  exact congrFun (true_normal_puncture_dense.equalizer ca cb (funext rd)) q
#print axioms posted_full_frames_glue_across_the_axis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
