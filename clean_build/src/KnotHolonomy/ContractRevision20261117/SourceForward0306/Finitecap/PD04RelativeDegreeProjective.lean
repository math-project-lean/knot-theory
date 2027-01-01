import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04RelativeCoefficientTorsion
import Mathlib.Algebra.Module.Projective
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
variable {X : Type} [TopologicalSpace X]
private theorem projective_projection_on_basis {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (B : Module.Basis ι R M) (q : M →ₗ[R] N) (sur : Surjective q) (S : Set ι)
    (ker : q.ker = Submodule.span R (B '' S)) : Module.Projective R N := by
  classical
  let D := B.constr R (fun σ => if σ ∈ S then 0 else B σ)
  have kill : q.ker ≤ D.ker := by
    rw [ker,Submodule.span_le]; rintro _ ⟨σ,hσ,rfl⟩
    change D (B σ) = 0; simp [D,hσ]
  have fix : q.comp D = q := by
    apply B.ext; intro σ; by_cases h : σ ∈ S
    · have hz : B σ ∈ q.ker := ker ▸ Submodule.subset_span (mem_image_of_mem B h)
      simp [D,h,LinearMap.mem_ker.mp hz]
    · simp [D,h]
  have sq : Surjective q := sur
  let rep := Function.surjInv sq
  have qr (v) : q (rep v) = v := Function.rightInverse_surjInv sq v
  have same (x y) (h : q x = q y) : D x = D y := by
    have z : x-y ∈ q.ker := by change q (x-y) = 0; rw [map_sub,h,sub_self]
    have w := LinearMap.mem_ker.mp (kill z)
    rwa [map_sub,sub_eq_zero] at w
  let sec : N →ₗ[R] M := {
    toFun := fun v => D (rep v)
    map_add' := fun v w => (same _ (rep v + rep w) (by simp [map_add,qr])).trans (map_add _ _ _)
    map_smul' := fun a v => (same _ (a • rep v) (by simp [map_smul,qr])).trans (map_smul _ _ _) }
  have eq : q.comp sec = LinearMap.id := by
    ext v; exact (LinearMap.congr_fun fix (rep v)).trans (qr v)
  letI := Module.Free.of_basis B
  exact Module.Projective.of_split sec q eq
theorem original_relative_chains_projective (A : Set X) (n : ℕ) : Module.Projective ℤ ((integralRelativeChains A).X n) := by
  classical
  let B := integralSingularChainBasis n X
  let f := integralSingularChainMap (singularSubspaceInclusion A)
  let q := ((cokernel.π f).f n).hom
  let S := {σ : integralSingularSimplex n X | range ((integralSingularSimplexEquiv n X) σ) ⊆ A}
  have ker : q.ker = Submodule.span ℤ (B '' S) := by
    rw [←integralSingularChainsIn_eq_span_basis n A,integralSingularChainsIn_eq_range]
    ext v; exact chainCokernelπ_eq_zero_iff f n v
  exact projective_projection_on_basis B q (chainCokernelπ_surjective f n) S ker
#print axioms original_relative_chains_projective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
