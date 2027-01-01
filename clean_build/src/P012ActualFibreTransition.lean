import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Data

/-! Algebra of a frame comparison over one literal physical fibre.
The concrete GG28 consumer supplies the original cap-to-retained arrow and
the two frames produced by GG27. No equality or parallelism is postulated here. -/
noncomputable section
set_option autoImplicit false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012ActualTransition

universe u v w
variable {Ret Cap : Type u} {V : Type v} {E : Ret → Type w}
  (f : Cap → Ret) (eRet : ∀ x, V ≃ E x) (eCap : ∀ y, V ≃ E (f y))

def transition (y : Cap) : V ≃ V :=
  (eCap y).trans (eRet (f y)).symm

def inverseTransition (y : Cap) : V ≃ V :=
  (eRet (f y)).trans (eCap y).symm

theorem transition_formula (y : Cap) (v : V) :
    transition f eRet eCap y v = (eRet (f y)).symm (eCap y v) := rfl

theorem same_physical_value (y : Cap) (v : V) :
    eRet (f y) (transition f eRet eCap y v) = eCap y v :=
  (eRet (f y)).apply_symm_apply _

theorem inverse_transition (y : Cap) (v : V) :
    inverseTransition f eRet eCap y (transition f eRet eCap y v) = v := by
  simp [transition, inverseTransition]

theorem transition_inverse (y : Cap) (v : V) :
    transition f eRet eCap y (inverseTransition f eRet eCap y v) = v := by
  simp [transition, inverseTransition]

theorem actual_fibre_action (y : Cap) (a : E (f y) → E (f y)) (v : V) :
    transition f eRet eCap y ((eCap y).symm (a (eCap y v))) =
      (eRet (f y)).symm (a (eRet (f y) (transition f eRet eCap y v))) := by
  simp [transition]

theorem actual_tensor_slots {W : Type*} (y : Cap) (k : ℕ)
    (tensor : (Fin k → E (f y)) → W) (v : Fin k → V) :
    tensor (fun i => eCap y (v i)) =
      tensor (fun i => eRet (f y) (transition f eRet eCap y (v i))) := by
  congr 1
  funext i
  exact (same_physical_value f eRet eCap y (v i)).symm

theorem actual_inverse_tensor_slots {W : Type*} (y : Cap) (k : ℕ)
    (tensor : (Fin k → E (f y)) → W) (v : Fin k → V) :
    tensor (fun i => eRet (f y) (v i)) =
      tensor (fun i => eCap y (inverseTransition f eRet eCap y (v i))) := by
  congr 1
  funext i
  simp [inverseTransition]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012ActualTransition
