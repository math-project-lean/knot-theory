import GeometrySourcePairing

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Commutator

variable {X Y E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The same positive physical half-density cancels in the principal
adjoint identity after the actual metric frame isometries. -/
theorem scaled_symbol_pairing (S : X ≃L[ℝ] E) (T : Y ≃ₗᵢ[ℝ] F)
    (σ : X → Y) (J : Y →ₗ[ℝ] X)
    (hp : ∀ a p, inner ℝ (σ a) p = -inner ℝ (S a) (S (J p)))
    (τ : ℝ) (hτ : τ ≠ 0) (v : E) (w : F) :
    inner ℝ (τ • T (σ (τ⁻¹ • S.symm v))) w =
      -inner ℝ v (τ • S (J (τ⁻¹ • T.symm w))) := by
  have ht := T.inner_map_map (σ (τ⁻¹ • S.symm v)) (T.symm w)
  rw [T.apply_symm_apply] at ht
  rw [real_inner_smul_left, ht, hp, map_smul, S.apply_symm_apply,
    real_inner_smul_left]
  simp only [map_smul, real_inner_smul_right]
  have hi : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ
  ring_nf
  <;> nlinarith [hi]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Commutator
