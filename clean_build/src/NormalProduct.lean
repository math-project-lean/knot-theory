import NormalExpansion
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Abel

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem tendsto_normal_matrix_product
    (K P : ℝ → Matrix I I ℝ) (B D C E : Matrix I I ℝ)
    (hK : Tendsto (fun h => (h ^ 2)⁻¹ • (K h - B)) (𝓝[>] (0 : ℝ)) (𝓝 C))
    (hP : Tendsto (fun h => (h ^ 2)⁻¹ • (P h - D)) (𝓝[>] (0 : ℝ)) (𝓝 E)) :
    Tendsto (fun h => (h ^ 2)⁻¹ • (P h * K h - D * B))
      (𝓝[>] (0 : ℝ)) (𝓝 (D * C + E * B)) := by
  have hPos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have hId : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hSq : Tendsto (fun h : ℝ => h ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hId.pow 2
  have hD : Tendsto (fun _ : ℝ => D) (𝓝[>] (0 : ℝ)) (𝓝 D) := tendsto_const_nhds
  have hSum : Tendsto (fun h => D + (h ^ 2) • ((h ^ 2)⁻¹ • (P h - D)))
      (𝓝[>] (0 : ℝ)) (𝓝 D) := by
    simpa only [zero_smul, add_zero] using hD.add (hSq.smul hP)
  have hP0 : Tendsto P (𝓝[>] (0 : ℝ)) (𝓝 D) := by
    refine hSum.congr' ?_
    filter_upwards [hPos] with h hh
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hh.ne'), one_smul, add_comm D, sub_add_cancel]
  have hB : Tendsto (fun _ : ℝ => B) (𝓝[>] (0 : ℝ)) (𝓝 B) := tendsto_const_nhds
  refine ((hP0.mul hK).add (hP.mul hB)).congr' (Eventually.of_forall fun h => ?_)
  have hProduct : P h * (K h - B) + (P h - D) * B = P h * K h - D * B := by
    rw [mul_sub, sub_mul]
    abel
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hProduct]

omit [DecidableEq I] in
private theorem tendsto_normal_trace
    (A : ℝ → Matrix I I ℝ) (L : Matrix I I ℝ)
    (hA : Tendsto (fun h => (h ^ 2)⁻¹ • A h) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto (fun h => Matrix.trace (A h) / h ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (Matrix.trace L)) := by
  have hc : Continuous (Matrix.trace : Matrix I I ℝ → ℝ) := by
    change Continuous (fun M : Matrix I I ℝ => ∑ i, M i i)
    exact continuous_finsetSum _ (fun i _ => (continuous_apply i).comp (continuous_apply i))
  have hcL : ContinuousAt (Matrix.trace : Matrix I I ℝ → ℝ) L := hc.continuousAt
  simpa only [Function.comp_def, Function.comp_apply, Matrix.trace_smul, smul_eq_mul, div_eq_inv_mul]
    using hcL.tendsto.comp hA

theorem tendsto_normal_trace_product
    (K P : ℝ → Matrix I I ℝ) (B D C E : Matrix I I ℝ)
    (hK : Tendsto (fun h => (h ^ 2)⁻¹ • (K h - B)) (𝓝[>] (0 : ℝ)) (𝓝 C))
    (hP : Tendsto (fun h => (h ^ 2)⁻¹ • (P h - D)) (𝓝[>] (0 : ℝ)) (𝓝 E)) :
    Tendsto (fun h => Matrix.trace (P h * K h - D * B) / h ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (Matrix.trace (D * C + E * B))) :=
  tendsto_normal_trace _ _ (tendsto_normal_matrix_product K P B D C E hK hP)

theorem tendsto_normal_trace_product_sub
    (K₁ K₂ P₁ P₂ : ℝ → Matrix I I ℝ) (B D C₁ C₂ E₁ E₂ : Matrix I I ℝ)
    (hK₁ : Tendsto (fun h => (h ^ 2)⁻¹ • (K₁ h - B)) (𝓝[>] (0 : ℝ)) (𝓝 C₁))
    (hK₂ : Tendsto (fun h => (h ^ 2)⁻¹ • (K₂ h - B)) (𝓝[>] (0 : ℝ)) (𝓝 C₂))
    (hP₁ : Tendsto (fun h => (h ^ 2)⁻¹ • (P₁ h - D)) (𝓝[>] (0 : ℝ)) (𝓝 E₁))
    (hP₂ : Tendsto (fun h => (h ^ 2)⁻¹ • (P₂ h - D)) (𝓝[>] (0 : ℝ)) (𝓝 E₂)) :
    Tendsto (fun h => Matrix.trace (P₁ h * K₁ h - P₂ h * K₂ h) / h ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (Matrix.trace (D * (C₁ - C₂) + (E₁ - E₂) * B))) := by
  apply tendsto_normal_trace
  have hCoeff : (D * C₁ + E₁ * B) - (D * C₂ + E₂ * B) =
      D * (C₁ - C₂) + (E₁ - E₂) * B := by
    rw [mul_sub, sub_mul]
    abel
  rw [← hCoeff]
  have h₁ := tendsto_normal_matrix_product K₁ P₁ B D C₁ E₁ hK₁ hP₁
  have h₂ := tendsto_normal_matrix_product K₂ P₂ B D C₂ E₂ hK₂ hP₂
  refine (h₁.sub h₂).congr' (Eventually.of_forall fun h => ?_)
  have hDiff : (P₁ h * K₁ h - D * B) - (P₂ h * K₂ h - D * B) =
      P₁ h * K₁ h - P₂ h * K₂ h := by
    abel
  rw [← smul_sub, hDiff]

#print axioms tendsto_normal_matrix_product
#print axioms tendsto_normal_trace_product
#print axioms tendsto_normal_trace_product_sub

end Knot036.Gaussian
end
