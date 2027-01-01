import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualTwoRegularRankThreeFrames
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
local instance physicalJFrameSpecificGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance physicalJFrameSpecificGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance physicalJFrameSpecificGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance physicalJFrameSpecificGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism


open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeDiskPositiveLift SourceCapLocalNativeLift GG15Transport





include hPositive D20 in
theorem actual_two_full_frames_read_genuine_J [NeZero n] (p₁ p₂ : Completion.Surface d.disk) (a b : axisPlane)
    {ha : a.val∈actualStrictTail S p₁} {hb : b.val∈actualStrictTail S p₂}
    {X : FullClockedPosting x d n (NeZero.pos n) S p₁ a} {Y : FullClockedPosting x d n (NeZero.pos n) S p₂ b}
    (A : ChartFrameDatum x d S hS hAb anchor p₁ a ha X) (B : ChartFrameDatum x d S hS hAb anchor p₂ b hb Y)
    (P : PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a)
    (q : punctBox (a:=a) (R:=A.r)) (u : punctBox (a:=b) (R:=B.r)) (i : ℕ)
    (eq : (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[i] (X.F (boxIncl A.le (incDiskBox q)))=Y.F (boxIncl B.le (incDiskBox u)))
    (hw : origPunctPos q∈P.W) (target : boxTotal P.base (origPunctPos q)=origPunctPos u)
    (v : V S hS hAb anchor) :
    P.J (origPunctPos q) (fullRealPostingFrame x d S hS hAb anchor A (incDiskBox q) v)=
      fullRealPostingFrame x d S hS hAb anchor B (incDiskBox u) (rho S hS hAb anchor (i:ZMod n) v) := by
  let t := origPunctPos q
  let z : OffAxisSource n (S.atlas.charts p₁).chart := ⟨t,X.off_axis (punctResize (A.le.trans X.le) q)⟩
  let w : OffAxisSource n (S.atlas.charts p₂).chart := ⟨origPunctPos u,Y.off_axis (punctResize (B.le.trans Y.le) u)⟩
  have nz : normalProjection t≠0 := fun hz=>q.2.property.1 ((join_normproj (q.1.val,q.2.val)).symm.trans hz)
  have rd := P.read t hw nz
  have zz : (⟨P.u t,P.posting.o₁ t⟩ : OffAxisSource n (S.atlas.charts p₁).chart)=z := Subtype.ext rd.1
  have ww : (⟨P.v t,P.posting.o₂ t⟩ : OffAxisSource n (S.atlas.charts p₂).chart)=w := Subtype.ext (rd.2.1.trans target)
  have cp : coverPoint n (S.atlas.charts p₁).chart z=coverPoint n (S.atlas.charts p₂).chart w :=
    (congrArg (coverPoint n (S.atlas.charts p₁).chart) zz.symm).trans ((P.posting.eq t).trans (congrArg (coverPoint n (S.atlas.charts p₂).chart) ww))
  have same : gaugeAlong x d S p₁ p₂ P.u P.v P.posting t = nativePhysicalChange x d S p₁ p₂ z w cp := by unfold gaugeAlong; congr 1
  change P.J t _=_
  rw [rd.2.2,same]
  exact prescribed_two_frame_true_regular_equation x d S hS hAb hPositive anchor D20 p₁ p₂ a b A B q u i eq (congrArg Subtype.val cp) v
#print axioms actual_two_full_frames_read_genuine_J
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
