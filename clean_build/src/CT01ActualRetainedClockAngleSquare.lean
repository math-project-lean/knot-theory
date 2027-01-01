import CT01OutgoingSelectedCutProjection
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualRetainedClockAngleSquare
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.Unknotting.KnotType
open GP031045V2 GP031047 GP031049 GP031050 GP031055 GP031058
open CT01CurrentOutgoingPhysicalProductCollar CT01CurrentOutgoingClosedMembership
open CT01CurrentLiteralSourceCircleHomeomorph CT01CurrentSurfaceCompactCoverPullback
open CT01OutgoingCutSignedClosure
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "R" => originalSurfacePortion x d G
local notation "J" => unitInterval
local notation "Q" => unitInterval × unitInterval
local notation "F" => ct01_current_outgoing_physical_collar_model x d G

def outgoingClock (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) (u : J) : T :=
  ⟨t.val - η + η*u.val, by nlinarith [u.property.1], by nlinarith [u.property.2,t.property.2]⟩

def outgoingAngle (v : J) : ℝ := Real.pi/2+Real.pi*v.val

def outgoingCoord (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) : C(Q,Circle × T) :=
  ⟨fun w => (Circle.exp (outgoingAngle w.2),outgoingClock x d t η hη hlt w.1), by
    have ha : Continuous outgoingAngle :=
      continuous_const.add (continuous_const.mul continuous_subtype_val)
    have hc : Continuous (outgoingClock x d t η hη hlt) :=
      (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
    exact (Circle.exp.continuous.comp (ha.comp continuous_snd)).prodMk (hc.comp continuous_fst)⟩

def outgoingRetainedSquare (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) : C(Q,R) :=
  ⟨fun w => toRetainedOuter x d G (F (outgoingCoord x d t η hη hlt w)),
    (toRetainedOuter_continuous x d G).comp ((F).continuous.comp (outgoingCoord x d t η hη hlt).continuous)⟩

theorem outgoingRetainedSquare_post (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) (w : Q) :
    retainedMap x d G (outgoingRetainedSquare x d G t η hη hlt w) =
      ct01CurrentOutgoingPhysicalProduct x d G (outgoingCoord x d t η hη hlt w) :=
  toRetainedOuter_eq x d G (F (outgoingCoord x d t η hη hlt w))

theorem outgoingRetainedSquare_top_literal (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) (v : J) :
    retainedMap x d G (outgoingRetainedSquare x d G t η hη hlt (1,v)) =
      (ct01_current_literal_source_circle_homeomorph x d G t (Sum.inr (Circle.exp (outgoingAngle v)))).val := by
  rw [outgoingRetainedSquare_post]
  have h : outgoingCoord x d t η hη hlt (1,v) = (Circle.exp (outgoingAngle v),t) := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change t.val - η + η*1 = t.val
      ring
  rw [h]
  exact ct01_current_outgoing_physical_product_slice x d G t _

theorem outgoingRetainedSquare_strict (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val)
    (w : Q) (hw : w.1.val < 1) :
    let q := retainedMap x d G (outgoingRetainedSquare x d G t η hη hlt w)
    q ∈ ct01SourceRetainedCompact x d G t ∧ q ∉ ct01SourceCapsCompact x d G t := by
  dsimp only
  rw [outgoingRetainedSquare_post]
  have h : (outgoingCoord x d t η hη hlt w).2.val < t.val := by
    change t.val - η + η*w.1.val < t.val
    nlinarith
  have m := ct01_current_outgoing_product_closed_membership x d G t (outgoingCoord x d t η hη hlt w)
  exact ⟨m.2.mpr h.le,fun hc => (not_le_of_gt h) (m.1.mp hc)⟩

theorem outgoingRetainedSquare_post_injective (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    Injective (fun w : Q => retainedMap x d G (outgoingRetainedSquare x d G t η hη hlt w)) := by
  intro w w' h
  change retainedMap x d G (outgoingRetainedSquare x d G t η hη hlt w) =
    retainedMap x d G (outgoingRetainedSquare x d G t η hη hlt w') at h
  rw [outgoingRetainedSquare_post,outgoingRetainedSquare_post] at h
  have hh := (ct01_current_outgoing_physical_product_open x d G).injective h
  apply Prod.ext
  · apply Subtype.ext
    have htime := congrArg (fun p : Circle × T => p.2.val) hh
    change t.val-η+η*w.1.val = t.val-η+η*w'.1.val at htime
    nlinarith
  · apply Subtype.ext
    have hang := congrArg Prod.fst hh
    change Circle.exp (outgoingAngle w.2) = Circle.exp (outgoingAngle w'.2) at hang
    have hm (u : J) : outgoingAngle u ∈ Icc (Real.pi/2) (3*Real.pi/2) := by
      constructor <;> unfold outgoingAngle <;> nlinarith [u.property.1,u.property.2,Real.pi_pos]
    have hpi : 3*Real.pi/2 - Real.pi/2 < 2*Real.pi := by linarith [Real.pi_pos]
    have harg := Circle.exp_injOn_Icc hpi (hm w.2) (hm w'.2) hang
    unfold outgoingAngle at harg
    nlinarith [Real.pi_pos]

/-- Entire affine sides miss the posted midpoint; this statement includes
all points along the four sides, not just the vertices. -/
theorem outgoingRetainedSquare_sides_avoid_midpoint
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) (w : Q)
    (hw : w.1.val = 0 ∨ w.1.val = 1 ∨ w.2.val = 0 ∨ w.2.val = 1) :
    let mid : J := ⟨(1/2 : ℝ),by constructor <;> norm_num⟩
    retainedMap x d G (outgoingRetainedSquare x d G t η hη hlt w) ≠
      retainedMap x d G (outgoingRetainedSquare x d G t η hη hlt (mid,mid)) := by
  dsimp only
  intro h
  have eq := outgoingRetainedSquare_post_injective x d G t η hη hlt h
  have h1 := congrArg (fun z : Q => z.1.val) eq
  have h2 := congrArg (fun z : Q => z.2.val) eq
  change w.1.val = 1/2 at h1
  change w.2.val = 1/2 at h2
  rcases hw with h0|h0|h0|h0 <;> linarith

#print axioms outgoingRetainedSquare_post
#print axioms outgoingRetainedSquare_top_literal
#print axioms outgoingRetainedSquare_strict
#print axioms outgoingRetainedSquare_post_injective
#print axioms outgoingRetainedSquare_sides_avoid_midpoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualRetainedClockAngleSquare
