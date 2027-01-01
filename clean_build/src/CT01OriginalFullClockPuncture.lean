import CT01OriginalFullClockRestriction
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalFullClockPuncture
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open GP031045V2 GP031047 GP031048 GP031050 GP031053 GP031055 GP031058
open CT01OutgoingCutSignedClosure CT01OriginalRetainedCylinderRestriction
open CT01ActualRetainedClockAngleSquare CT01OriginalOutgoingPointedProduct CT01OriginalFullClockRestriction
attribute [local instance] quotientTopology

private def pieceHeight {M : Type} {A : Set M} : Pieces M A → ℝ
  | .inl _ => 0
  | .inr a => a.2.val

private theorem pieceHeight_respects_seam {M : Type} {A : Set M} {p q : Pieces M A}
    (h : (seamSetoid A).r p q) : pieceHeight p = pieceHeight q := by
  change Relation.EqvGen (seam A) p q at h
  induction h with
  | rel p q h => obtain ⟨u,rfl,rfl⟩ := h; rfl
  | refl p => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

/-- The actual attached quotient retains the real end height, and identifies
only the height-zero seam with the original compact core. -/
def attachedEndHeight {M : Type} (A : Set M) : Attach M A → ℝ :=
  Quotient.lift pieceHeight (fun _ _ h => pieceHeight_respects_seam h)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "B" => unitInterval × Circle

theorem original_full_clock_height (t : T) (p : B) :
    attachedEndHeight (SourceBoundary d.disk) (outgoingOriginalCylinder x d G t p).val =
      p.1.val * (2+t.val) := rfl

private theorem full_cut_lt_one (t : T) (η : ℝ) (hη : 0 < η) (hlt : η<t.val) :
    (fullClockCut x d t η hη hlt).val < 1 := by
  change (2+(t.val-η+η*0))/(2+t.val) < 1
  have hp : 0 < 2+t.val := by linarith [t.property.1]
  apply (div_lt_iff₀ hp).mpr
  linarith

/-- The full original entire lower band avoids the actual posted
midpoint, including the height-zero seam and all angles. -/
theorem original_full_lower_clock_misses_posted_midpoint
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η<t.val) (p : B)
    (hp : p.1.val ≤ (fullClockCut x d t η hη hlt).val) :
    fullClockPost x d G t p ≠ outwardBand x d G t η hη hlt (bandMidClock,bandAnglePoint) := by
  let a := fullClockCut x d t η hη hlt
  intro eq
  rw [←fullClockPost_restricts_exact_thin x d G t η hη hlt] at eq
  change retainedMap x d G (outgoingOriginalCylinder x d G t p) =
    retainedMap x d G (outgoingOriginalCylinder x d G t (embedThinClock a (bandMidClock,bandAnglePoint))) at eq
  have he := (retainedInDivisor_open x d G).injective eq
  have heights := congrArg (fun z : originalSurfacePortion x d G =>
    attachedEndHeight (SourceBoundary d.disk) z.val) he
  rw [original_full_clock_height,original_full_clock_height] at heights
  have ht : 0 < 2+t.val := by linarith [t.property.1]
  have hx := mul_right_cancel₀ ht.ne' heights
  change p.1.val = a.val+(1-a.val)*(1/2:ℝ) at hx
  have hcut : a.val < 1 := full_cut_lt_one x d t η hη hlt
  change p.1.val ≤ a.val at hp
  linarith

#print axioms original_full_clock_height
#print axioms original_full_lower_clock_misses_posted_midpoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalFullClockPuncture
