import KnotHolonomy.ProofContracts20261013.ClassicalPairing
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
open scoped TensorProduct
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualIntegralKernelTransfer

private theorem integral_kernel_of_rationalized_range_finrank_le_one
    {M : Type u} [AddCommGroup M] [Module ℤ M]
    (phi : (Fin 2 → ℤ) →ₗ[ℤ] M)
    (hrange : Module.finrank ℚ (LinearMap.range (phi.baseChange ℚ)) ≤ 1) :
    ∃ x : Fin 2 → ℤ, x ≠ 0 ∧ phi x = 0 := by
  classical
  by_contra hnone
  have hzero : ∀ x : Fin 2 → ℤ, phi x = 0 → x = 0 := by
    intro x hx
    by_contra hne
    exact hnone ⟨x,hne,hx⟩
  have hinj : Function.Injective phi := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hzero (x-y)
    rw [map_sub,hxy,sub_self]
  letI : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have hinjQ : Function.Injective (phi.baseChange ℚ) := by
    change Function.Injective (phi.lTensor ℚ)
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ) phi hinj
  have hrank : Module.finrank ℚ (LinearMap.range (phi.baseChange ℚ)) = 2 := by
    rw [LinearMap.finrank_range_of_inj hinjQ,
      Module.finrank_baseChange,Module.finrank_fin_fun]
  have hbad : (2 : ℕ) ≤ 1 := by
    simpa only [hrank] using hrange
  exact (by decide : ¬ (2 : ℕ) ≤ 1) hbad

/-- A conditional algebra transfer for the actual positive target surface's integral H1.
The rank hypothesis and map remain inputs: this does not construct a W or its boundary map. -/
theorem actual_target_surface_integral_kernel_from_rational_range (m : ℕ) (hm : 0 < m)
    {M : Type u} [AddCommGroup M] [Module ℤ M]
    (phi : KnotHolonomy.ProofContracts20261013.Classical.TargetSurfaceH1Z m hm →ₗ[ℤ] M) :
    Module.finrank ℚ (LinearMap.range (phi.baseChange ℚ)) ≤ 1 →
      ∃ x : KnotHolonomy.ProofContracts20261013.Classical.TargetSurfaceH1Z m hm,
        x ≠ 0 ∧ phi x = 0 := by
  intro hrange
  let coords :
      KnotHolonomy.ProofContracts20261013.Classical.TargetSurfaceH1Z m hm ≃ₗ[ℤ]
        (Fin 2 → ℤ) :=
    KnotHolonomy.Handoff20261011.IntegralHurewiczPhysicalBasis.surfaceH1CoordinatesZ m hm
  let psi : (Fin 2 → ℤ) →ₗ[ℤ] M := phi.comp coords.symm.toLinearMap
  let eQ : (ℚ ⊗[ℤ] (Fin 2 → ℤ)) ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] KnotHolonomy.ProofContracts20261013.Classical.TargetSurfaceH1Z m hm) :=
    coords.symm.baseChange ℤ ℚ _ _
  have hbaseChange : psi.baseChange ℚ = (phi.baseChange ℚ).comp eQ.toLinearMap := by
    change (phi.comp coords.symm.toLinearMap).baseChange ℚ =
      (phi.baseChange ℚ).comp eQ.toLinearMap
    rw [LinearMap.baseChange_comp]
    rfl
  have hsameRange : LinearMap.range (psi.baseChange ℚ) =
      LinearMap.range (phi.baseChange ℚ) := by
    rw [hbaseChange]
    exact LinearMap.range_comp_of_range_eq_top _ eQ.range
  have hpsi : Module.finrank ℚ (LinearMap.range (psi.baseChange ℚ)) ≤ 1 := by
    rw [hsameRange]
    exact hrange
  obtain ⟨x,hx,hzero⟩ := integral_kernel_of_rationalized_range_finrank_le_one psi hpsi
  refine ⟨coords.symm x,?_,?_⟩
  · intro h
    apply hx
    apply coords.symm.injective
    simpa only [map_zero] using h
  · change psi x = 0
    exact hzero

end KnotHolonomy.ProofExecution20261021.Task0304ActualIntegralKernelTransfer
