import CT01OriginalFullClockPuncture
import CT01OriginalSourceIntegralAnnulusEnds
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalClockOtherRetainedSupport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus
open KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open GP031045V2 GP031047 GP031048 GP031050 GP031053 GP031055 GP031058
open CT01OutgoingCutSignedClosure CT01OriginalRetainedCylinderRestriction
open CT01ActualRetainedClockAngleSquare CT01OriginalOutgoingPointedProduct CT01OriginalFullClockRestriction
open CT01OriginalSourceIntegralAnnulusStrip CT01OriginalSourceIntegralAnnulusEnds
attribute [local instance] quotientTopology

private def pieceFoot {M : Type} {A : Set M} : Pieces M A → Option (↥A)
  | .inl _ => none
  | .inr a => if a.2.val = 0 then none else some a.1

private theorem pieceFoot_respects_seam {M : Type} {A : Set M} {p q : Pieces M A}
    (h : (seamSetoid A).r p q) : pieceFoot p = pieceFoot q := by
  change Relation.EqvGen (seam A) p q at h
  induction h with
  | rel p q h =>
    obtain ⟨u,rfl,rfl⟩ := h
    unfold pieceFoot
    change none = (if (0:ℝ) = 0 then none else some u)
    simp
  | refl p => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

def attachedEndFoot {M : Type} (A : Set M) : Attach M A → Option (↥A) :=
  Quotient.lift pieceFoot (fun _ _ h => pieceFoot_respects_seam h)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "R" => originalSurfacePortion x d G
local notation "Y" => OriginalSigma x d G

private theorem intrinsic_ends_disjoint (θ ϕ : Circle) :
    innerSourceBoundary d.disk θ ≠ outerSourceBoundary d.disk ϕ := by
  intro e
  have E := congrArg Subtype.val e
  rw [←original_integral_annulus_inner_actual,←original_integral_annulus_outer_actual] at E
  have h := congrArg (fun p => (actualSourceAnnulusHomeomorph d.disk p).2) E
  change ((actualSourceAnnulusHomeomorph d.disk) ((actualSourceAnnulusHomeomorph d.disk).symm (θ,0))).2 =
    ((actualSourceAnnulusHomeomorph d.disk) ((actualSourceAnnulusHomeomorph d.disk).symm (ϕ,1))).2 at h
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply] at h
  have H := congrArg Subtype.val h
  change (0:ℝ) = 1 at H
  norm_num at H

private theorem midpoint_foot (t : T) (η : ℝ) (hη : 0 < η) (hlt : η<t.val) :
    attachedEndFoot (SourceBoundary d.disk)
      (outgoingOriginalCylinder x d G t (embedThinClock (fullClockCut x d t η hη hlt) (bandMidClock,bandAnglePoint))).val =
         some (outerSourceBoundary d.disk bandAnglePoint) := by
  let a := (fullClockCut x d t η hη hlt).val
  change (if (a+(1-a)*(1/2))*(2+t.val) = 0 then none
    else some (outerSourceBoundary d.disk bandAnglePoint)) = _
  have hu : 0 ≤ a := (fullClockCut x d t η hη hlt).property.1
  have hp : 0 < a+(1-a)*(1/2) := by linarith
  have ht : 0 < 2+t.val := by linarith [t.property.1]
  split
  next h => exact False.elim ((mul_pos hp ht).ne' h)
  next _ => rfl

/-- Covers the literal original CT08 core lift and every point of the
source-only exact incoming completed clock formula. Neither can post to q. -/
theorem other_original_retained_terms_miss_outgoing_point
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η<t.val)
    (r : R)
    (hr : (∃ p : PuncturedSource d.disk, r.val = surfaceCore d.disk p) ∨
      (∃ θ : Circle, ∃ s : EndTime, r.val = surfaceEnd d.disk (innerSourceBoundary d.disk θ,s))) :
    retainedMap x d G r ≠ outwardBand x d G t η hη hlt (bandMidClock,bandAnglePoint) := by
  intro e
  rw [←fullClockPost_restricts_exact_thin x d G t η hη hlt] at e
  change retainedMap x d G r = retainedMap x d G (outgoingOriginalCylinder x d G t
    (embedThinClock (fullClockCut x d t η hη hlt) (bandMidClock,bandAnglePoint))) at e
  have h := (retainedInDivisor_open x d G).injective e
  have H := (congrArg (fun s : R => attachedEndFoot (SourceBoundary d.disk) s.val) h).trans
    (midpoint_foot x d G t η hη hlt)
  rcases hr with ⟨p,hp⟩ | ⟨θ,s,hs⟩
  · rw [hp] at H
    change none = some _ at H
    contradiction
  · rw [hs] at H
    change (if s.val = 0 then none else some (innerSourceBoundary d.disk θ)) = some _ at H
    by_cases h0 : s.val = 0
    · simp [h0] at H
    · simp only [h0,ite_false] at H
      apply intrinsic_ends_disjoint x d θ bandAnglePoint
      exact Option.some.inj H

#print axioms other_original_retained_terms_miss_outgoing_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalClockOtherRetainedSupport
