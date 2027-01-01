import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07CohomologyFunctor
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open SC01
universe u
variable {V W : ℕ → Type u}
variable [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
variable [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
variable (D : ∀ k, V k →ₗ[ℂ] V (k+1)) (E : ∀ k, W k →ₗ[ℂ] W (k+1))
variable (hD : ∀ k, (D (k+1)).comp (D k) = 0) (hE : ∀ k, (E (k+1)).comp (E k) = 0)
variable (a : ∀ k, V k →ₗ[ℂ] W k) (b : ∀ k, W k →ₗ[ℂ] V k)
variable (ha : ∀ k, (E k).comp (a k) = (a (k+1)).comp (D k))
variable (hb : ∀ k, (D k).comp (b k) = (b (k+1)).comp (E k))
variable (KF : EndpointCochainHomotopy D D (fun k => (b k).comp (a k)) (fun _ => LinearMap.id))
variable (KM : EndpointCochainHomotopy E E (fun k => (a k).comp (b k)) (fun _ => LinearMap.id))

include KF in
theorem quotient_leftInverse (k : ℕ) :
    (inducedCohomologyMap E D hE hD b hb k).comp (inducedCohomologyMap D E hD hE a ha k) =
      LinearMap.id := by
  rw [inducedComposition D E D hD hE hD a b ha hb]
  rw [homotopic_induced_equal D D hD hD _ _
    (cochainComposition D E D a b ha hb) (cochainIdentity D) KF]
  exact inducedIdentity D hD k

def quotientEquiv (k : ℕ) : Cohomology D hD k ≃ₗ[ℂ] Cohomology E hE k :=
  LinearEquiv.ofLinearMap (inducedCohomologyMap D E hD hE a ha k)
    (inducedCohomologyMap E D hE hD b hb k)
    (quotient_leftInverse E D hE hD b a hb ha KM k)
    (quotient_leftInverse D E hD hE a b ha hb KF k)

#print axioms quotientEquiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
