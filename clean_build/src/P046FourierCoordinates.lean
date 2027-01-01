import P046FourierYoung
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace P046.FourierCoordinates

abbrev Coeff (r : ℕ) := EuclideanSpace ℂ (Fin r)

def coefficient {r t : ℕ} (A : Coeff r →L[ℂ] Coeff t) (i : Fin t) (j : Fin r) : ℂ :=
  A (EuclideanSpace.basisFun (Fin r) ℂ j) i

theorem finite_apply {r t : ℕ} (A : Coeff r →L[ℂ] Coeff t) (v : Coeff r) :
    A v = ∑ j : Fin r, v j • A (EuclideanSpace.basisFun (Fin r) ℂ j) := by
  have hv : ∑ j : Fin r, v j • EuclideanSpace.basisFun (Fin r) ℂ j = v :=
    (EuclideanSpace.basisFun (Fin r) ℂ).sum_repr v
  calc
    A v = A (∑ j : Fin r, v j • EuclideanSpace.basisFun (Fin r) ℂ j) := congrArg A hv.symm
    _ = _ := by rw [map_sum]; simp only [map_smul]

theorem finite_apply_coordinate {r t : ℕ}
    (A : Coeff r →L[ℂ] Coeff t) (v : Coeff r) (i : Fin t) :
    A v i = ∑ j : Fin r, coefficient A i j * v j := by
  change (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin t => ℂ) i) (A v) = _
  rw [finite_apply, map_sum]
  simp only [map_smul]
  change (∑ j : Fin r, v j * A (EuclideanSpace.basisFun (Fin r) ℂ j) i) = _
  simp only [coefficient, mul_comm]

theorem coefficient_norm_le {r t : ℕ} (A : Coeff r →L[ℂ] Coeff t)
    (i : Fin t) (j : Fin r) : ‖coefficient A i j‖ ≤ ‖A‖ := by
  apply (PiLp.norm_apply_le (A (EuclideanSpace.basisFun (Fin r) ℂ j)) i).trans
  have h := A.le_opNorm (EuclideanSpace.basisFun (Fin r) ℂ j)
  simpa only [(EuclideanSpace.basisFun (Fin r) ℂ).orthonormal.norm_eq_one, mul_one] using h

theorem norm_le_sum_coordinate_norms {r : ℕ} (v : Coeff r) :
    ‖v‖ ≤ ∑ i : Fin r, ‖v i‖ := by
  calc
    ‖v‖ = ‖∑ i : Fin r, v i • EuclideanSpace.basisFun (Fin r) ℂ i‖ :=
      congrArg norm ((EuclideanSpace.basisFun (Fin r) ℂ).sum_repr v).symm
    _ ≤ ∑ i : Fin r, ‖v i • EuclideanSpace.basisFun (Fin r) ℂ i‖ := norm_sum_le _ _
    _ = _ := by
      simp only [norm_smul, (EuclideanSpace.basisFun (Fin r) ℂ).orthonormal.norm_eq_one, mul_one]

/-- A literal finite-coordinate bound; no hidden infinite-rank estimate is used. -/
theorem opNorm_le_finite_entry_bound {r t : ℕ} (A : Coeff r →L[ℂ] Coeff t)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ i j, ‖coefficient A i j‖ ≤ B) :
    ‖A‖ ≤ (r : ℝ) * t * B := by
  apply A.opNorm_le_bound (by positivity)
  intro v
  have hcol (j : Fin r) : ‖A (EuclideanSpace.basisFun (Fin r) ℂ j)‖ ≤ (t : ℝ) * B := by
    calc
      _ ≤ ∑ i : Fin t, ‖coefficient A i j‖ := norm_le_sum_coordinate_norms _
      _ ≤ ∑ _ : Fin t, B := Finset.sum_le_sum (fun i _ => hb i j)
      _ = _ := by simp
  calc
    ‖A v‖ = ‖∑ j : Fin r, v j • A (EuclideanSpace.basisFun (Fin r) ℂ j)‖ :=
      congrArg norm (finite_apply A v)
    _ ≤ ∑ j : Fin r, ‖v j • A (EuclideanSpace.basisFun (Fin r) ℂ j)‖ := norm_sum_le _ _
    _ = ∑ j : Fin r, ‖v j‖ * ‖A (EuclideanSpace.basisFun (Fin r) ℂ j)‖ := by
      simp only [norm_smul]
    _ ≤ ∑ _ : Fin r, ‖v‖ * ((t : ℝ) * B) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul (PiLp.norm_apply_le v j) (hcol j) (norm_nonneg _) (norm_nonneg _)
    _ = ((r : ℝ) * t * B) * ‖v‖ := by simp; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Fubini/Cauchy--Schwarz gives integrability of every actual finite input
coordinate, so the integral operator commutes with the literal matrix sum. -/
theorem kernel_finite_sum_ae (r t : ℕ)
    (K : E → E → Coeff r →L[ℂ] Coeff t)
    (hK : Continuous (fun p : E × E => K p.1 p.2))
    (h : E → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h (volume : Measure E))
    (hbound : ∀ x y, ‖K x y‖ ≤ h (x-y))
    (v : Lp (Coeff r) 2 (volume : Measure E)) :
    (fun x => FourierYoung.kernelApply K v x) =ᵐ[volume]
      (fun x => ∑ j : Fin r,
        ∫ y, v y j • K x y (EuclideanSpace.basisFun (Fin r) ℂ j)) := by
  have hp := FourierYoung.square_majorant_integrable h hh v (Lp.memLp v)
  filter_upwards [hp.prod_right_ae] with x hx
  have hw := FourierYoung.weighted_product_integrable
    (fun y => h (x-y)) (fun y => ‖v y‖) (fun y => h0 _)
    (hh.comp_sub_left x) (Lp.aestronglyMeasurable v).norm hx
  have hi (j : Fin r) : Integrable
      (fun y => v y j • K x y (EuclideanSpace.basisFun (Fin r) ℂ j)) := by
    apply hw.mono'
    · have hvj : AEStronglyMeasurable (fun y => v y j) (volume : Measure E) :=
        (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin r => ℂ) j).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable v)
      have hKx : AEStronglyMeasurable (fun y => K x y) (volume : Measure E) :=
        (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      have hkj := hKx.apply_continuousLinearMap (EuclideanSpace.basisFun (Fin r) ℂ j)
      exact hvj.smul hkj
    · apply Eventually.of_forall
      intro y
      rw [norm_smul]
      have hkj : ‖K x y (EuclideanSpace.basisFun (Fin r) ℂ j)‖ ≤ h (x-y) := by
        have hn := (K x y).le_opNorm (EuclideanSpace.basisFun (Fin r) ℂ j)
        simp only [(EuclideanSpace.basisFun (Fin r) ℂ).orthonormal.norm_eq_one, mul_one] at hn
        exact hn.trans (hbound x y)
      have hle := mul_le_mul (PiLp.norm_apply_le (v y) j) hkj
        (norm_nonneg _) (norm_nonneg _)
      simpa only [mul_comm] using hle
  unfold FourierYoung.kernelApply
  calc
    _ = ∫ y, ∑ j : Fin r, v y j • K x y (EuclideanSpace.basisFun (Fin r) ℂ j) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => finite_apply (K x y) (v y)
    _ = _ := integral_finset_sum Finset.univ (fun j _ => hi j)

end P046.FourierCoordinates
