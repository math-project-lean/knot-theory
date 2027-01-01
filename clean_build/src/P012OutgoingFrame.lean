import P012OutgoingMatch

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open Geometry Geometry.GG25Canonical Geometry.GG01 Geometry.GG13 Geometry.GG17
open Geometry.GG25Axis Geometry.GG14 Geometry.GG16 Geometry.GG24Overlap
open Geometry.GG21AdjointConjugation Geometry.GG21PhysicalCoefficient
open Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle)
  (D20 : GG20Data x d S anchor)

/-- The exact already fixed GG25 global physical frame, with no new choice of
initial fibre, seed, collar, or frame. -/
def outgoingFrame (z : ActualOutgoingFilledSeam x d n) :
    V S hS hAb anchor ≃ actualFullPhysicalFibre x d S hS hAb anchor z :=
  (GG25Data.ofActual x d S hS hAb hPositive anchor D20).frame z

theorem outgoing_frame_inverse (z : ActualOutgoingFilledSeam x d n)
    (v : V S hS hAb anchor) :
    (outgoingFrame x d S hS hAb hPositive anchor D20 z).symm
      (outgoingFrame x d S hS hAb hPositive anchor D20 z v)=v :=
  (outgoingFrame x d S hS hAb hPositive anchor D20 z).symm_apply_apply v

theorem outgoing_inverse_frame (z : ActualOutgoingFilledSeam x d n)
    (w : actualFullPhysicalFibre x d S hS hAb anchor z) :
    outgoingFrame x d S hS hAb hPositive anchor D20 z
      ((outgoingFrame x d S hS hAb hPositive anchor D20 z).symm w)=w :=
  (outgoingFrame x d S hS hAb hPositive anchor D20 z).apply_symm_apply w

/-- The finite action has exactly the same GG25 boundary frame. -/
theorem outgoing_action_has_same_boundary :
    (GG26Data.ofActual x d S hS hAb hPositive anchor D20).boundary =
      GG25Data.ofActual x d S hS hAb hPositive anchor D20 := rfl

local notation "TC" => TruePhysicalFrameChart x d S hS hAb anchor

/-- The literal local coordinate expression of the retained global frame. -/
def outgoingLocalColumn (T : TC) (v : V S hS hAb anchor) : Model 4 → AdjointModel :=
  fun y => actualLocalColourField S hS T.p T.a.val y (T.A.seedIso v)

theorem outgoing_local_column_read (T : TC) (q : axisBox T.a T.A.r)
    (v : V S hS hAb anchor) :
    outgoingLocalColumn x d S hS hAb anchor T v (boxPost q) =
      fullRealPostingFrame x d S hS hAb anchor T.A q v := rfl

/-- Every original real tangent direction, including both normal directions. -/
theorem outgoing_all_tangent_parallel (T : TC) (q : axisBox T.a T.A.r)
    (w : Model 4) (v : V S hS hAb anchor) :
    fderiv ℝ (outgoingLocalColumn x d S hS hAb anchor T v) (boxPost q) w +
      actualReferenceCoverCoefficients S hS T.p (boxPost q) w
        (outgoingLocalColumn x d S hS hAb anchor T v (boxPost q)) = 0 :=
  fullRealPostingFrame_parallel x d S hS hAb anchor T.A q w v

theorem outgoing_local_column_smooth (T : TC) (v : V S hS hAb anchor) :
    ContDiffOn ℝ ∞ (outgoingLocalColumn x d S hS hAb anchor T v)
      (fixedNativeBox T.a.val (actualFlatMetricRadius S hS hAb T.p T.a.val T.strict)) :=
  fullRealPostingFrame_smooth x d S hS hAb anchor T.A v

include hPositive D20 in
theorem outgoing_local_isometry (T : TC) (q : axisBox T.a T.A.r)
    (v w : V S hS hAb anchor) :
    inner ℝ (outgoingLocalColumn x d S hS hAb anchor T v (boxPost q))
      (outgoingLocalColumn x d S hS hAb anchor T w (boxPost q)) = inner ℝ v w :=
  (GG25Data.ofActual x d S hS hAb hPositive anchor D20).fullChartIsometry T q v w

include hPositive D20 in
theorem outgoing_joint_smooth_inverse (T : TC) :
    let W := fixedNativeBox T.a.val (actualFlatMetricRadius S hS hAb T.p T.a.val T.strict)
    ∃ (f : Model 4 × V S hS hAb anchor → AdjointModel)
      (g : Model 4 × AdjointModel → V S hS hAb anchor),
      ContDiffOn ℝ ∞ f (W ×ˢ univ) ∧ ContDiffOn ℝ ∞ g (W ×ˢ univ) ∧
      (∀ (q : axisBox T.a T.A.r) v,
        f (boxPost q,v)=outgoingLocalColumn x d S hS hAb anchor T v (boxPost q)) ∧
      ∀ (q : axisBox T.a T.A.r) l,
        g (boxPost q,l)=(fullRealPostingFrame x d S hS hAb anchor T.A q).symm l :=
  (GG25Data.ofActual x d S hS hAb hPositive anchor D20).smoothInverse T

/-- At the divisor this reads the same original physical fibre, not a
replacement coarse model fibre. -/
theorem outgoing_frame_divisor_read (T : TC) (z : ActualOutgoingFilledSeam x d n)
    (q : axisBox T.a T.A.r) (axis : q.2.val=0)
    (same : T.X.F (boxIncl T.A.le q)=z) :
    ∃ u : RegisteredAt x d S hS hAb anchor z,∀ v : V S hS hAb anchor,
      HEq (outgoingFrame x d S hS hAb hPositive anchor D20 z v)
        (inTrueChart x d S hS hAb anchor z u
          (outgoingLocalColumn x d S hS hAb anchor T v (boxPost q))) :=
  original_smooth_colour_represents_single_frame_on_divisor
    x d S hS hAb hPositive anchor D20 T z q axis same

theorem outgoing_frame_regular_read (T : TC) (z : ActualOutgoingFilledSeam x d n)
    (q : punctBox (a:=T.a) (R:=T.A.r)) (v : V S hS hAb anchor)
    (same : T.X.F (boxIncl T.A.le (incDiskBox q))=z) :
    HEq (outgoingFrame x d S hS hAb hPositive anchor D20 z v)
      (((S.atlas.charts T.p).fiberIsometry
        ⟨origPunctPos q,T.X.off_axis (punctResize (T.A.le.trans T.X.le) q)⟩).symm
        (outgoingLocalColumn x d S hS hAb anchor T v (origPunctPos q))) :=
  original_smooth_colour_represents_single_frame_off_divisor
    x d S hS hAb hPositive anchor D20 T z q v same

/-- The original signed finite positive action, with the unchanged physical
clock and the unchanged actual initial-fibre action. -/
theorem outgoing_every_positive_clock (T : TC) (j : ℕ)
    (q : axisBox T.a T.A.r) (v : V S hS hAb anchor) :
    GG26.originalFiniteIsometry S.bundle (S.atlas.charts T.p) (j:ZMod n)
      (outgoingLocalColumn x d S hS hAb anchor T v (boxPost q)) =
      fullRealPostingFrame x d S hS hAb anchor T.A
        ((physicalFullPositive n (NeZero.pos n))^[j] q)
        (Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action
          (j:ZMod n)) v) :=
  (GG26Data.ofActual x d S hS hAb hPositive anchor D20).transported_full_chart T j q v

/-- One fixed overlap of two actual outgoing frame charts. The coordinate
arrow here joins those charts; it is not a replacement for the original
cap-to-retained native inverse map in the GG05 packet. -/
structure OutgoingMatchedFrame (p₁ p₂ : Completion.Surface d.disk) (a b : axisPlane)
    {ha : a.val∈actualStrictTail S p₁} {hb : b.val∈actualStrictTail S p₂}
    {X : FullClockedPosting x d n (NeZero.pos n) S p₁ a}
    {Y : FullClockedPosting x d n (NeZero.pos n) S p₂ b}
    (A : ChartFrameDatum x d S hS hAb anchor p₁ a ha X)
    (B : ChartFrameDatum x d S hS hAb anchor p₂ b hb Y) where
  window : PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a
  r : ℝ
  positive : 0<r
  le : r≤A.r
  theta : C(axisBox a r,axisBox b B.r)
  k : ℕ
  bounded : k<n
  samePosting : ∀ q,
    X.F (boxIncl (le.trans A.le) q)=Y.F (boxIncl B.le (theta q))
  frame : ∀ (q : axisBox a r) v,
    GG26.originalFiniteIsometry S.bundle (S.atlas.charts p₂) ((n-k:ℕ):ZMod n)
      (window.J (boxPost q)
        (fullRealPostingFrame x d S hS hAb anchor A (boxIncl le q) v))=
      fullRealPostingFrame x d S hS hAb anchor B (theta q) v

include hPositive D20 in
/-- Direct original GG25 production; no overlap equality or frame equation
is assumed from a caller. The chosen overlap is retained in one record. -/
def outgoingMatchedFrame_ofActual
    (p₁ p₂ : Completion.Surface d.disk) (a b : axisPlane)
    {ha : a.val∈actualStrictTail S p₁} {hb : b.val∈actualStrictTail S p₂}
    {X : FullClockedPosting x d n (NeZero.pos n) S p₁ a}
    {Y : FullClockedPosting x d n (NeZero.pos n) S p₂ b}
    (A : ChartFrameDatum x d S hS hAb anchor p₁ a ha X)
    (B : ChartFrameDatum x d S hS hAb anchor p₂ b hb Y)
    (common : uniformizingMap S.completion n (S.atlas.charts p₁).chart a.val=
      uniformizingMap S.completion n (S.atlas.charts p₂).chart b.val)
    (out : uniformizingMap S.completion n (S.atlas.charts p₁).chart a.val∈
      actualEndOpen S.completion true) :
    OutgoingMatchedFrame x d S hS hAb anchor p₁ p₂ a b A B :=
  Classical.choice (by
    obtain ⟨P,r,hr,le,theta,k,hk,same,frame⟩ :=
      (GG25Data.ofActual x d S hS hAb hPositive anchor D20).glue
        p₁ p₂ a b A B common out
    exact ⟨⟨P,r,hr,le,theta,k,hk,same,frame⟩⟩)

section MatchedJets
variable {p₁ p₂ : Completion.Surface d.disk} {a b : axisPlane}
  {ha : a.val∈actualStrictTail S p₁} {hb : b.val∈actualStrictTail S p₂}
  {X : FullClockedPosting x d n (NeZero.pos n) S p₁ a}
  {Y : FullClockedPosting x d n (NeZero.pos n) S p₂ b}
  {A : ChartFrameDatum x d S hS hAb anchor p₁ a ha X}
  {B : ChartFrameDatum x d S hS hAb anchor p₂ b hb Y}
  (M : OutgoingMatchedFrame x d S hS hAb anchor p₁ p₂ a b A B)

/-- Equality of the actual inverse coordinates after the same signed gauge.
The gauge and deck residue are those of M, not newly selected ones. -/
theorem OutgoingMatchedFrame.inverse_read (q : axisBox a M.r) (l : AdjointModel) :
    (fullRealPostingFrame x d S hS hAb anchor B (M.theta q)).symm
      (GG26.originalFiniteIsometry S.bundle (S.atlas.charts p₂) ((n-M.k:ℕ):ZMod n)
        (M.window.J (boxPost q) l)) =
      (fullRealPostingFrame x d S hS hAb anchor A (boxIncl M.le q)).symm l := by
  have h := M.frame q
    ((fullRealPostingFrame x d S hS hAb anchor A (boxIncl M.le q)).symm l)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact (congrArg (fullRealPostingFrame x d S hS hAb anchor B (M.theta q)).symm h).trans
    ((fullRealPostingFrame x d S hS hAb anchor B (M.theta q)).symm_apply_apply _)

/-- Every finite mixed derivative of the same full frame across the actual
matched outgoing charts. Parameters and frame coordinates may vary jointly. -/
theorem OutgoingMatchedFrame.all_finite_mixed_frame_jets
    (m order : ℕ) (post : Model m → axisBox a M.r)
    (v : Model m → V S hS hAb anchor) (y : Model m) :
    iteratedFDeriv ℝ order (fun z =>
      GG26.originalFiniteIsometry S.bundle (S.atlas.charts p₂) ((n-M.k:ℕ):ZMod n)
        (M.window.J (boxPost (post z))
          (fullRealPostingFrame x d S hS hAb anchor A (boxIncl M.le (post z)) (v z)))) y =
    iteratedFDeriv ℝ order (fun z =>
      fullRealPostingFrame x d S hS hAb anchor B (M.theta (post z)) (v z)) y := by
  apply congrArg (fun F : Model m → AdjointModel => iteratedFDeriv ℝ order F y)
  funext z
  exact M.frame (post z) (v z)

/-- The inverse coordinates have the same finite mixed jets on that same
overlap, with the original signed gauge still explicitly present. -/
theorem OutgoingMatchedFrame.all_finite_mixed_inverse_jets
    (m order : ℕ) (post : Model m → axisBox a M.r)
    (l : Model m → AdjointModel) (y : Model m) :
    iteratedFDeriv ℝ order (fun z =>
      (fullRealPostingFrame x d S hS hAb anchor B (M.theta (post z))).symm
        (GG26.originalFiniteIsometry S.bundle (S.atlas.charts p₂) ((n-M.k:ℕ):ZMod n)
          (M.window.J (boxPost (post z)) (l z)))) y =
    iteratedFDeriv ℝ order (fun z =>
      (fullRealPostingFrame x d S hS hAb anchor A (boxIncl M.le (post z))).symm (l z)) y := by
  apply congrArg (fun F : Model m → V S hS hAb anchor => iteratedFDeriv ℝ order F y)
  funext z
  exact M.inverse_read x d S hS hAb anchor (post z) (l z)

end MatchedJets

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.outgoingFrame
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.outgoing_all_tangent_parallel
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.outgoing_joint_smooth_inverse
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.outgoing_frame_divisor_read
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.outgoingMatchedFrame_ofActual
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.OutgoingMatchedFrame.all_finite_mixed_frame_jets
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.OutgoingMatchedFrame.all_finite_mixed_inverse_jets
