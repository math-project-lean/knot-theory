import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualFullRankThreeSignedParallelFrame
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25TrueDeckMatchedPhysicalColumns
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
local instance originalMatchedFrameGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance originalMatchedFrameGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance originalMatchedFrameGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance originalMatchedFrameGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism


open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeDiskPositiveLift SourceCapLocalNativeLift GG15Transport




include hPositive D20 in
theorem prescribed_two_frame_true_regular_equation [NeZero n] (p₁ p₂ : Completion.Surface d.disk) (a b : axisPlane)
    {ha : a.val∈actualStrictTail S p₁} {hb : b.val∈actualStrictTail S p₂}
    {X : FullClockedPosting x d n (NeZero.pos n) S p₁ a} {Y : FullClockedPosting x d n (NeZero.pos n) S p₂ b}
    (A : ChartFrameDatum x d S hS hAb anchor p₁ a ha X) (B : ChartFrameDatum x d S hS hAb anchor p₂ b hb Y)
    (q : punctBox (a:=a) (R:=A.r)) (u : punctBox (a:=b) (R:=B.r)) (i : ℕ)
    (eq : (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[i] (X.F (boxIncl A.le (incDiskBox q)))=Y.F (boxIncl B.le (incDiskBox u)))
    (cp : uniformizingMap S.completion n (S.atlas.charts p₁).chart (origPunctPos q)=uniformizingMap S.completion n (S.atlas.charts p₂).chart (origPunctPos u))
    (v : V S hS hAb anchor) :
    let z : OffAxisSource n (S.atlas.charts p₁).chart := ⟨origPunctPos q,X.off_axis (punctResize (A.le.trans X.le) q)⟩
    let w : OffAxisSource n (S.atlas.charts p₂).chart := ⟨origPunctPos u,Y.off_axis (punctResize (B.le.trans Y.le) u)⟩
    nativePhysicalChange x d S p₁ p₂ z w (Subtype.ext cp)
      (fullRealPostingFrame x d S hS hAb anchor A (incDiskBox q) v)=
      fullRealPostingFrame x d S hS hAb anchor B (incDiskBox u) (rho S hS hAb anchor (i:ZMod n) v) := by
  let z : OffAxisSource n (S.atlas.charts p₁).chart := ⟨origPunctPos q,X.off_axis (punctResize (A.le.trans X.le) q)⟩
  let w : OffAxisSource n (S.atlas.charts p₂).chart := ⟨origPunctPos u,Y.off_axis (punctResize (B.le.trans Y.le) u)⟩
  obtain ⟨l,ls,leq⟩ := X.regular (punctResize (A.le.trans X.le) q)
  obtain ⟨m,ms,meq⟩ := Y.regular (punctResize (B.le.trans Y.le) u)
  have sx : X.F (boxIncl A.le (incDiskBox q))=l.val := (X.agrees (punctResize A.le q)).trans ls.symm
  have sy : Y.F (boxIncl B.le (incDiskBox u))=m.val := (Y.agrees (punctResize B.le u)).trans ms.symm
  have deck := (congrArg ((actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[i]) sx.symm).trans (eq.trans sy)
  have transL (s t : ActualPulledEndCover x d S) (h : s=t) (c : V S hS hAb anchor) :
      HEq (actualCanonicalPhysicalFrame x d S hS hAb anchor s c) (actualCanonicalPhysicalFrame x d S hS hAb anchor t c) := by subst t; rfl
  exact actual_signed_posted_column_comparison x d S p₁ p₂ hS hAb hPositive anchor D20 l m i deck z w (Subtype.ext cp) v _ _
    ((A.physical q v).trans (transL _ _ leq.symm _)) ((B.physical u _).trans (transL _ _ meq.symm _))
#print axioms prescribed_two_frame_true_regular_equation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
