import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25FullPostedFrameAllFiniteGG26Powers
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25FullPhysicalGermOfTwoOriginalFrames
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
local instance trueEqualPostingGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance trueEqualPostingGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance trueEqualPostingGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance trueEqualPostingGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism


open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeDiskPositiveLift SourceCapLocalNativeLift GG15Transport






include hPositive D20 in
theorem two_matched_original_frames_over_literal_same_points [NeZero n] (p₁ p₂ : Completion.Surface d.disk) (a b : axisPlane)
    {ha : a.val∈actualStrictTail S p₁} {hb : b.val∈actualStrictTail S p₂}
    {X : FullClockedPosting x d n (NeZero.pos n) S p₁ a} {Y : FullClockedPosting x d n (NeZero.pos n) S p₂ b}
    (A : ChartFrameDatum x d S hS hAb anchor p₁ a ha X) (B : ChartFrameDatum x d S hS hAb anchor p₂ b hb Y)
    (common : uniformizingMap S.completion n (S.atlas.charts p₁).chart a.val=uniformizingMap S.completion n (S.atlas.charts p₂).chart b.val) (out : uniformizingMap S.completion n (S.atlas.charts p₁).chart a.val∈actualEndOpen S.completion true) :
    ∃ P : PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a,
    ∃ r : ℝ, 0<r ∧ ∃ le : r≤A.r,∃ θ₀ : C(axisBox a r,axisBox b B.r),∃ k : ℕ,k<n ∧
      (∀ q, X.F (boxIncl (le.trans A.le) q)=Y.F (boxIncl B.le (θ₀ q))) ∧
      ∀ (q : axisBox a r) v,
        GG26.originalFiniteIsometry S.bundle (S.atlas.charts p₂) ((n-k:ℕ):ZMod n)
          (P.J (boxPost q) (fullRealPostingFrame x d S hS hAb anchor A (boxIncl le q) v))=
        fullRealPostingFrame x d S hS hAb anchor B (θ₀ q) v := by
  obtain ⟨P,r,rp,le,θ,k,kn,post,vec⟩ := original_two_postings_have_a_full_signed_frame_germ x d S hS hAb hPositive anchor D20 p₁ p₂ a b A B common out
  let R := physicalFullPositive n (NeZero.pos n) (a:=b) (r:=B.r)
  let D := actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n)
  let θ₀ : C(axisBox a r,axisBox b B.r) := ⟨R^[n-k] ∘ θ,((physicalFullPositive_cont n (NeZero.pos n)).iterate _).comp θ.continuous⟩
  refine ⟨P,r,rp,le,θ₀,k,kn,?_,?_⟩
  · intro q
    have sc := true_full_posting_intertwines_every_deck_at_every_point x d n S p₂ b Y B.le (n-k) (θ q)
    rw [←post q] at sc
    have comp := congrFun (Function.iterate_add D (n-k) k) (X.F (boxIncl (le.trans A.le) q))
    have plus : n-k+k=n := Nat.sub_add_cancel kn.le
    rw [plus] at comp
    exact ((original_ordinary_and_divisor_deck_period x d (n:=n) _).symm.trans (comp.trans sc.symm))
  · intro q v
    rw [vec q v,true_GG26_every_power_in_one_specified_frame x d S hS hAb hPositive anchor D20 B (n-k) (θ q),←rho_add]
    have e : ((n-k:ℕ):ZMod n)+(k:ZMod n)=0 := by
      rw [←Nat.cast_add,Nat.sub_add_cancel kn.le,ZMod.natCast_self]
    rw [e,rho_zero]; rfl
#print axioms two_matched_original_frames_over_literal_same_points
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
