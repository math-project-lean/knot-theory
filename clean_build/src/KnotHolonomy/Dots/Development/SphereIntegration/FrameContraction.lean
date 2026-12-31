import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.BilinearMap

/-! Basis-independent double contraction of a bilinear tensor with a bilinear
coefficient pairing. This finite-dimensional algebra does not identify any
manifold model-tangent norm with the actual round metric. -/
noncomputable section
open scoped InnerProductSpace

namespace KnotHolonomy.Dots.Development.SphereIntegration

variable {ι E W : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup W] [Module ℝ W]

theorem orthonormal_diagonal_contraction (b c : OrthonormalBasis ι ℝ E)
    (Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    (∑ i, Q (b i) (b i)) = ∑ j, Q (c j) (c j) := by
  classical
  have expand (x y : E) : Q x y =
      ∑ j, ∑ k, (⟪c j, x⟫_ℝ * ⟪c k, y⟫_ℝ) * Q (c j) (c k) := by
    conv_lhs => rw [← c.sum_repr' x, ← c.sum_repr' y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  calc
    _ = ∑ i, ∑ j, ∑ k, (⟪c j, b i⟫_ℝ * ⟪c k, b i⟫_ℝ) * Q (c j) (c k) := by
      apply Finset.sum_congr rfl
      intro i _
      exact expand (b i) (b i)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      have coeff (k : ι) : (∑ i, ⟪c j, b i⟫_ℝ * ⟪c k, b i⟫_ℝ) =
          if j = k then 1 else 0 := by
        simp_rw [← real_inner_comm (c k)]
        rw [b.sum_inner_mul_inner, c.inner_eq_ite]
      simp_rw [coeff]
      simp

/-- Two independent source-slot contractions are unchanged by replacing the
orthonormal basis. No symmetry, positivity, or alternation is needed here. -/
theorem orthonormal_double_contraction (b c : OrthonormalBasis ι ℝ E)
    (F : E →ₗ[ℝ] E →ₗ[ℝ] W) (Q : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    (∑ i, ∑ j, Q (F (b i) (b j)) (F (b i) (b j))) =
      ∑ i, ∑ j, Q (F (c i) (c j)) (F (c i) (c j)) := by
  calc
    _ = ∑ i, ∑ j, Q (F (b i) (c j)) (F (b i) (c j)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact orthonormal_diagonal_contraction b c (Q.compl₁₂ (F (b i)) (F (b i)))
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => Q (F (c i) (c j)) (F (c i) (c j)))]
      apply Finset.sum_congr rfl
      intro j _
      exact orthonormal_diagonal_contraction b c (Q.compl₁₂ (F.flip (c j)) (F.flip (c j)))

end KnotHolonomy.Dots.Development.SphereIntegration
