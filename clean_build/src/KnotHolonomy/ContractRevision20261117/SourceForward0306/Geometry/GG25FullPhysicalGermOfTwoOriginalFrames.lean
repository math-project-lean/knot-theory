import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PostedFrameOnEntireTrueMatchedBox
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25DeckMatchOnLiteralGaugeBase
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PhysicalBoxWithinActualGaugeWindow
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
local instance finalCalibratedGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance finalCalibratedGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance finalCalibratedGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance finalCalibratedGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism


open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeDiskPositiveLift SourceCapLocalNativeLift GG15Transport






include hPositive D20 in
theorem original_two_postings_have_a_full_signed_frame_germ [NeZero n] (p₁ p₂ : Completion.Surface d.disk) (a b : axisPlane)
    {ha : a.val∈actualStrictTail S p₁} {hb : b.val∈actualStrictTail S p₂}
    {X : FullClockedPosting x d n (NeZero.pos n) S p₁ a} {Y : FullClockedPosting x d n (NeZero.pos n) S p₂ b}
    (A : ChartFrameDatum x d S hS hAb anchor p₁ a ha X) (B : ChartFrameDatum x d S hS hAb anchor p₂ b hb Y)
    (common : uniformizingMap S.completion n (S.atlas.charts p₁).chart a.val=uniformizingMap S.completion n (S.atlas.charts p₂).chart b.val) (out : uniformizingMap S.completion n (S.atlas.charts p₁).chart a.val∈actualEndOpen S.completion true) :
    ∃ P : PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a,
    ∃ r : ℝ,0<r ∧ ∃ le : r≤A.r,∃ θ : C(axisBox a r,axisBox b B.r), ∃ k : ℕ,k<n ∧
      (∀ q, (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[k] (X.F (boxIncl (le.trans A.le) q))=Y.F (boxIncl B.le (θ q))) ∧
      ∀ (q : axisBox a r) v, P.J (boxPost q) (fullRealPostingFrame x d S hS hAb anchor A (boxIncl le q) v)=
        fullRealPostingFrame x d S hS hAb anchor B (θ q) (rho S hS hAb anchor (k:ZMod n) v) := by
  obtain ⟨P⟩ := actual_outgoing_window x d S p₁ p₂ hS hAb hPositive anchor D20 b ha hb common out
  obtain ⟨s,sp,sa,inside⟩ := shrink_full_posting_inside_window a A.r A.hr P.W P.isOpen P.center
  let XX := X.F.comp ⟨boxIncl (sa.trans A.le),boxIncl_cont _⟩
  let YY := Y.F.comp ⟨boxIncl B.le,boxIncl_cont _⟩
  obtain ⟨r,rp,rs,lv,θ,back,_,_,k,kn,clock⟩ := match_two_charts_on_the_actual_gauge_window x d n S hS hAb anchor p₁ p₂ a b ha hb common P sp B.hr XX YY (fun q=>X.physical (boxIncl (sa.trans A.le) q)) (fun q=>Y.physical (boxIncl B.le q)) (fun q=>X.branch (boxIncl (sa.trans A.le) q))
  have win (q : axisBox a r) : boxPost q∈P.W := inside (boxIncl rs q)
  have loc (q : axisBox a r) : boxTotal P.base (boxPost q)=boxPost (θ q) := by
    let w := boxIncl lv q
    have h := boxTotal_on P.base (boxPost w) (boxFits_post w)
    exact h.trans ((congrArg P.base (boxRestrict_post w (boxFits_post w))).trans (back q).symm)
  have reg (q : punctBox (a:=a) (R:=r)) : (θ (incDiskBox q)).2.val≠0 := by
    intro hz
    have z := (join_normproj ((θ (incDiskBox q)).1.val,(θ (incDiskBox q)).2.val)).trans hz
    change normalProjection (boxPost (θ (incDiskBox q)))=0 at z
    rw [back] at z
    have zz := (P.post (boxIncl lv (incDiskBox q))).2.2.2.mp z
    exact q.2.property.1 zz
  exact ⟨P,r,rp,rs.trans sa,θ,k,kn,clock,posted_full_frames_glue_across_the_axis x d S hS hAb hPositive anchor D20 p₁ p₂ a b A B P (rs.trans sa) θ k win loc clock reg⟩
#print axioms original_two_postings_have_a_full_signed_frame_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
