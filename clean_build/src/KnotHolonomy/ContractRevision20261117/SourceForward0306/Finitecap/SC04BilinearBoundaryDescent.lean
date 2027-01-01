import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01ActualCompactQuotient
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04

section
variable {E F G : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup G] [Module ℂ G]
variable (P : Submodule ℂ E) (Q : Submodule ℂ F) (b : E →ₗ[ℂ] F →ₗ[ℂ] G)
variable (hp : ∀ e ∈ P, ∀ f, b e f = 0) (hq : ∀ f ∈ Q, ∀ e, b e f = 0)

def bilinearBoundaryLeft : (E ⧸ P) →ₗ[ℂ] F →ₗ[ℂ] G :=
  P.liftQ b fun e he => LinearMap.ext (fun f => hp e he f)

theorem bilinearBoundaryLeft_mk (e : E) (f : F) :
    bilinearBoundaryLeft P b hp (P.mkQ e) f = b e f := rfl

theorem bilinearBoundaryLeft_kills_right (hr : ∀ f ∈ Q, ∀ e, b e f = 0) :
    Q ≤ (bilinearBoundaryLeft P b hp).flip.ker := by
  intro f hf
  apply LinearMap.ext
  intro u
  obtain ⟨e,rfl⟩ := Submodule.Quotient.mk_surjective P u
  exact hr f hf e

def bilinearBoundaryDescent : (E ⧸ P) →ₗ[ℂ] (F ⧸ Q) →ₗ[ℂ] G :=
  (Q.liftQ (bilinearBoundaryLeft P b hp).flip
    (bilinearBoundaryLeft_kills_right P Q b hp hq)).flip

theorem bilinearBoundaryDescent_mk (e : E) (f : F) :
    bilinearBoundaryDescent P Q b hp hq (P.mkQ e) (Q.mkQ f) = b e f := rfl

end
#print axioms bilinearBoundaryDescent_mk
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
