import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualFullChartIntertwinesDeckEverywhere
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualIsotropySeedReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualGG26IsotropyAxisReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25RegularFramesReadOriginalGauge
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
local instance clockFullMetricFrameGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance clockFullMetricFrameGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance clockFullMetricFrameGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance clockFullMetricFrameGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism


open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeDiskPositiveLift SourceCapLocalNativeLift GG15Transport






open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
theorem actual_full_clock_is_original_deck_model {b : axisPlane} {s : ℝ} (q : axisBox b s) (hn : 0<n) :
    boxPost (physicalFullPositive n hn q)=deckCoordinates n 1 (boxPost q) := by
  have no := join_normproj (q.1.val,q.2.val)
  have ht := original_native_decomposition (boxPost q)
  change tangentialProjection (boxPost q) + normalInclusion (normalProjection (boxPost q))=q.1.val+normalInclusion q.2.val at ht
  change normalProjection (boxPost q)=q.2.val at no
  rw [no] at ht
  have tangent := add_right_cancel ht
  change q.1.val+normalInclusion (nativeNormalRotation (deckRoot n) q.2.val) =
    tangentialProjection (boxPost q) + normalInclusion (normalRotation (deckCircle n 1) (normalProjection (boxPost q)))
  rw [tangent,no,←original_positive_deckRoot,nativeNormalRotation_original]
variable [NeZero n] {p : Completion.Surface d.disk} {a : axisPlane} {ha : a.val∈actualStrictTail S p}
  {X : FullClockedPosting x d n (NeZero.pos n) S p a} (A : ChartFrameDatum x d S hS hAb anchor p a ha X)
include hPositive D20 in
theorem true_GG26_generator_in_one_specified_frame (q : axisBox a A.r) (v : V S hS hAb anchor) :
    GG26.originalFiniteIsometry S.bundle (S.atlas.charts p) 1 (fullRealPostingFrame x d S hS hAb anchor A q v)=
      fullRealPostingFrame x d S hS hAb anchor A (physicalFullPositive n (NeZero.pos n) q) (rho S hS hAb anchor 1 v) := by
  let D := physicalFullPositive n (NeZero.pos n) (a:=a) (r:=A.r)
  let G := GG26.originalFiniteIsometry S.bundle (S.atlas.charts p) 1
  let E := fun q : axisBox a A.r=>fullRealPostingFrame x d S hS hAb anchor A q v
  let E' := fun q : axisBox a A.r=>fullRealPostingFrame x d S hS hAb anchor A q (rho S hS hAb anchor 1 v)
  have c₁ : Continuous (G ∘ E) := G.continuous.comp (fullRealPostingFrame_cont x d S hS hAb anchor A v)
  have c₂ : Continuous (E' ∘ D) := (fullRealPostingFrame_cont x d S hS hAb anchor A _).comp (physicalFullPositive_cont n (NeZero.pos n))
  have reg (u : punctBox (a:=a) (R:=A.r)) : G (E (incDiskBox u))=E' (D (incDiskBox u)) := by
    let w := origPositive n u
    let z₁ : OffAxisSource n (S.atlas.charts p).chart := ⟨origPunctPos u,X.off_axis (punctResize (A.le.trans X.le) u)⟩
    let z₂ : OffAxisSource n (S.atlas.charts p).chart := ⟨origPunctPos w,X.off_axis (punctResize (A.le.trans X.le) w)⟩
    have rot : z₂.val=deckCoordinates n 1 z₁.val := actual_full_clock_is_original_deck_model (incDiskBox u) (NeZero.pos n)
    have cp : coverPoint n (S.atlas.charts p).chart z₁=coverPoint n (S.atlas.charts p).chart z₂ := by
      apply Subtype.ext; change uniformizingMap S.completion n (S.atlas.charts p).chart z₁.val=uniformizingMap S.completion n (S.atlas.charts p).chart z₂.val
      rw [rot]; exact ((S.atlas.charts p).deck_base 1 z₁.val z₁.property.1).symm
    have read := prescribed_two_frame_true_regular_equation x d S hS hAb hPositive anchor D20 p p a a A A u w 1
      (actual_posting_rotated_clock x d n S p a X A.le u).symm (congrArg Subtype.val cp) v
    have iso := native_deck_change_readback x d S (p:=p) 1 z₁ z₂ rot cp (E (incDiskBox u))
    have id := (originalIsotropyCore S.bundle (S.atlas.charts p)).integer_readback (1:ℤ)
    simp only [Int.cast_one] at id
    change G (E (incDiskBox u))=_
    rw [show G=(S.atlas.charts p).isotropy 1 from id,←iso]
    have dd : D (incDiskBox u)=incDiskBox w := Prod.ext rfl (Subtype.ext rfl)
    rw [dd]
    change nativePhysicalChange x d S p p z₁ z₂ cp (fullRealPostingFrame x d S hS hAb anchor A (incDiskBox u) v)=
      fullRealPostingFrame x d S hS hAb anchor A (incDiskBox w) (rho S hS hAb anchor 1 v)
    dsimp only at read
    simp only [Nat.cast_one] at read
    exact read
  exact congrFun (true_normal_puncture_dense.equalizer c₁ c₂ (funext reg)) q
#print axioms actual_full_clock_is_original_deck_model
#print axioms true_GG26_generator_in_one_specified_frame
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
