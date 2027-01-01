import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualRetainedClockHomotopy
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GP02
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

/-- Native adjunction-space collapse of both actual full end cylinders
onto the original compact punctured surface, retaining the actual attaching points. -/
def ct08CollapseCompletion : C(Surface d.disk,PuncturedSource d.disk) := by
  let A := SourceBoundary d.disk
  let f : PuncturedSource d.disk ⊕ (A × EndTime) → PuncturedSource d.disk :=
    Sum.elim id (fun p => p.1.val)
  have h : ∀ a b, Relation.EqvGen (seam A) a b → f a = f b := by
    intro a b e
    change Relation.EqvGen (seam A) a b at e
    induction e with
    | rel a b ab => obtain ⟨p,rfl,rfl⟩ := ab; rfl
    | refl a => rfl
    | symm a b e he => exact he.symm
    | trans a b c e₁ e₂ he₁ he₂ => exact he₁.trans he₂
  exact ⟨Quotient.lift f h,
    (continuous_id.sumElim (continuous_subtype_val.comp continuous_fst)).quotient_lift h⟩

def actual_CT08_retained_source_retraction : C(originalSurfacePortion x d G,PuncturedSource d.disk) :=
  (ct08CollapseCompletion x d).comp ⟨Subtype.val,continuous_subtype_val⟩

theorem actual_CT08_retained_retraction_core (p : PuncturedSource d.disk) :
    actual_CT08_retained_source_retraction x d G
      (sigmaCT08RetainedSourceLift x d G ⟨p,actual_CT08_whole_original_core_retained x d G p⟩) = p :=
  rfl

/-- Each physical angular parameter is sent to its own original intrinsic
endpoint θ, not merely to the same subset or a circle of the same rank. -/
theorem actual_CT08_retained_retraction_clock (side : Bool) (t : capAttachmentTimeOpen x d)
    (u : unitInterval) (θ : Circle) :
    actual_CT08_retained_source_retraction x d G
      ((actual_CT08_retained_clock_homotopy x d G side t) (u,θ)) =
        (actual_CT08_source_end_circle x d side θ).val := rfl

#print axioms actual_CT08_retained_source_retraction
#print axioms actual_CT08_retained_retraction_core
#print axioms actual_CT08_retained_retraction_clock
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
