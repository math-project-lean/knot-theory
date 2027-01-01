import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07CochainHomotopyQuotient
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 280000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open SC01
universe u
variable {V W Z : ℕ → Type u}
variable [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
variable [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
variable [∀ k, AddCommGroup (Z k)] [∀ k, Module ℂ (Z k)]

variable (D : ∀ k, V k →ₗ[ℂ] V (k+1)) (E : ∀ k, W k →ₗ[ℂ] W (k+1))
  (F : ∀ k, Z k →ₗ[ℂ] Z (k+1))
variable (hD : ∀ k, (D (k+1)).comp (D k) = 0)
  (hE : ∀ k, (E (k+1)).comp (E k) = 0) (hF : ∀ k, (F (k+1)).comp (F k) = 0)
variable (f : ∀ k, V k →ₗ[ℂ] W k) (g : ∀ k, W k →ₗ[ℂ] Z k)
variable (hf : ∀ k, (E k).comp (f k) = (f (k+1)).comp (D k))
  (hg : ∀ k, (F k).comp (g k) = (g (k+1)).comp (E k))

theorem cochainIdentity (k : ℕ) :
    (D k).comp (LinearMap.id (R := ℂ) (M := V k)) =
      (LinearMap.id (R := ℂ) (M := V (k+1))).comp (D k) := rfl

include hf hg in
theorem cochainComposition (k : ℕ) :
    (F k).comp ((g k).comp (f k)) = ((g (k+1)).comp (f (k+1))).comp (D k) := by
  rw [← LinearMap.comp_assoc,hg,LinearMap.comp_assoc,hf,← LinearMap.comp_assoc]

theorem inducedIdentity (k : ℕ) :
    inducedCohomologyMap D D hD hD (fun _ => LinearMap.id) (cochainIdentity D) k = LinearMap.id := by
  apply LinearMap.ext
  intro c
  refine Submodule.Quotient.induction_on (Boundaries D hD k) c ?_
  intro a
  rfl

theorem inducedComposition (k : ℕ) :
    (inducedCohomologyMap E F hE hF g hg k).comp (inducedCohomologyMap D E hD hE f hf k) =
      inducedCohomologyMap D F hD hF (fun j => (g j).comp (f j))
        (cochainComposition D E F f g hf hg) k := by
  apply LinearMap.ext
  intro c
  refine Submodule.Quotient.induction_on (Boundaries D hD k) c ?_
  intro a
  rfl

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

theorem equivInverse_of_commuting (a : A ≃ₗ[ℂ] B) (L : A →ₗ[ℂ] A) (R : B →ₗ[ℂ] B)
    (h : a.toLinearMap.comp L = R.comp a.toLinearMap) :
    a.symm.toLinearMap.comp R = L.comp a.symm.toLinearMap := by
  apply LinearMap.ext
  intro b
  apply a.injective
  change a (a.symm (R b)) = a (L (a.symm b))
  rw [a.apply_symm_apply]
  have he := LinearMap.congr_fun h (a.symm b)
  change a (L (a.symm b)) = R (a (a.symm b)) at he
  rw [a.apply_symm_apply] at he
  exact he.symm

#print axioms inducedComposition
#print axioms equivInverse_of_commuting
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
