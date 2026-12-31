import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-! Finite linear algebra for the actual moving-frame divergence transformation. -/
noncomputable section
namespace KnotHolonomy.Dots.Development.SphereIntegration

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]

/-- Exact finite rearrangement retaining every derivative of the density-weighted frame coefficients. -/
theorem coneFrameDivergence_sum (D : ℝ) (hD : D ≠ 0)
    (C F : Fin 3 → Fin 3 → ℝ) (a : Fin 3 → V) (L : Fin 3 → U →ₗ[ℝ] V)
    (e b : Fin 3 → U) (hb : ∀ j, (∑ i : Fin 3, C j i • e i) = b j) :
    D⁻¹ • (∑ i : Fin 3, ∑ j : Fin 3,
      ((D * C j i) • L j (e i) + F j i • a j)) =
      (∑ j : Fin 3, L j (b j)) + ∑ j : Fin 3, (D⁻¹ * ∑ i : Fin 3, F j i) • a j := by
  have hfirst (j : Fin 3) : D⁻¹ • (∑ i : Fin 3, (D * C j i) • L j (e i)) = L j (b j) := by
    rw [Finset.smul_sum]
    simp only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]
    rw [← hb j, map_sum]
    simp only [map_smul]

  have hsecond (j : Fin 3) : D⁻¹ • (∑ i : Fin 3, F j i • a j) =
      (D⁻¹ * ∑ i : Fin 3, F j i) • a j := by
    rw [← Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm, Finset.smul_sum]
  simp only [Finset.sum_add_distrib, smul_add, hfirst, hsecond]

end KnotHolonomy.Dots.Development.SphereIntegration
