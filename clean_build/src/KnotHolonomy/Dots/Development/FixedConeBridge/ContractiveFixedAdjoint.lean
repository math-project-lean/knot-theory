import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! A contractive Hilbert operator and its adjoint have the same fixed vectors.
This supplies the native descent/averaging identity without postulating that
the actual deck average is an orthogonal projection. -/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

namespace KnotHolonomy.Dots.Development.FixedConeBridge

/-- Contractivity and a literal fixed vector force the adjoint to fix that
same vector. The proof is the exact squared norm identity. -/
theorem adjoint_fixed_of_contractive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : E →L[ℝ] E) (hP : ‖P‖ ≤ 1) (v : E) (hv : P v = v) :
    ContinuousLinearMap.adjoint P v = v := by
  have hn : ‖ContinuousLinearMap.adjoint P v‖ ≤ ‖v‖ := by
    calc
      ‖ContinuousLinearMap.adjoint P v‖ ≤ ‖ContinuousLinearMap.adjoint P‖ * ‖v‖ :=
        (ContinuousLinearMap.adjoint P).le_opNorm v
      _ = ‖P‖ * ‖v‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  have hi : ⟪ContinuousLinearMap.adjoint P v, v⟫_ℝ = ‖v‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_left, hv, real_inner_self_eq_norm_sq]
  have hs : ‖ContinuousLinearMap.adjoint P v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
  have he := norm_sub_sq_real (ContinuousLinearMap.adjoint P v) v
  rw [hi] at he
  have hz : ‖ContinuousLinearMap.adjoint P v - v‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖ContinuousLinearMap.adjoint P v - v‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

/-- Pairing against an actual fixed vector is unchanged by a contraction. -/
theorem inner_fixed_contractive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : E →L[ℝ] E) (hP : ‖P‖ ≤ 1) (v : E) (hv : P v = v) (w : E) :
    ⟪v, P w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_left,
    adjoint_fixed_of_contractive P hP v hv]

end KnotHolonomy.Dots.Development.FixedConeBridge
