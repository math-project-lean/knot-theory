import GaussianMass
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section

open MeasureTheory Filter Set Topology
open scoped BigOperators

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 850000

def planeQuadratic (z : Fin 2 → ℝ) : ℝ :=
  ∑ i, z i ^ 2

def planeGaussian (a : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  Real.exp (-a * planeQuadratic z)

private theorem planeQuadratic_nonneg (z : Fin 2 → ℝ) : 0 ≤ planeQuadratic z :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (z i))

private theorem continuous_planeQuadratic : Continuous planeQuadratic := by
  unfold planeQuadratic
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)

private theorem continuous_planeGaussian (a : ℝ) : Continuous (planeGaussian a) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_planeQuadratic)

private theorem planeGaussian_factor (a : ℝ) (z : Fin 2 → ℝ) :
    planeGaussian a z = ∏ i, Real.exp (-a * z i ^ 2) := by
  unfold planeGaussian planeQuadratic
  rw [Finset.mul_sum, Real.exp_sum]

theorem planeGaussian_integrable (a : ℝ) (ha : 0 < a) :
    Integrable (planeGaussian a) (volume : Measure (Fin 2 → ℝ)) := by
  rw [show planeGaussian a = (fun z => ∏ i, Real.exp (-a * z i ^ 2)) from
    funext (planeGaussian_factor a)]
  exact Integrable.fintype_prod (μ := fun _ : Fin 2 => (volume : Measure ℝ))
    (f := fun _ t => Real.exp (-a * t ^ 2)) (fun _ => integrable_exp_neg_mul_sq ha)

theorem planeGaussian_mass (a : ℝ) (ha : 0 < a) :
    (∫ z : Fin 2 → ℝ, planeGaussian a z ∂volume) = Real.pi / a := by
  calc
    _ = (∫ z : Fin 2 → ℝ, ∏ i, Real.exp (-a * z i ^ 2) ∂volume) := by
      simp_rw [planeGaussian_factor]
    _ = (∫ t : ℝ, Real.exp (-a * t ^ 2) ∂volume) ^ 2 := by
      simpa only [Fintype.card_fin] using
        (integral_fintype_prod_volume_eq_pow (ι := Fin 2) (fun t : ℝ => Real.exp (-a * t ^ 2)))
    _ = _ := by rw [integral_gaussian, Real.sq_sqrt (div_nonneg Real.pi_pos.le ha.le)]

theorem planeMoment_integrable (a : ℝ) (ha : 0 < a) :
    Integrable (fun z => planeQuadratic z * planeGaussian a z) (volume : Measure (Fin 2 → ℝ)) := by
  have ha₂ : 0 < a / 2 := half_pos ha
  refine ((planeGaussian_integrable (a / 2) ha₂).const_mul (a / 2)⁻¹).mono'
    (continuous_planeQuadratic.mul (continuous_planeGaussian a)).aestronglyMeasurable ?_
  apply ae_of_all volume
  intro z
  let q := planeQuadratic z
  have hq : 0 ≤ q := planeQuadratic_nonneg z
  have he : q ≤ Real.exp (a / 2 * q) / (a / 2) := by
    apply (le_div_iff₀ ha₂).mpr
    rw [mul_comm]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hpos : 0 ≤ q * planeGaussian a z := mul_nonneg hq (Real.exp_nonneg _)
  change ‖q * planeGaussian a z‖ ≤ (a / 2)⁻¹ * planeGaussian (a / 2) z
  rw [Real.norm_of_nonneg hpos]
  calc
    _ ≤ (Real.exp (a / 2 * q) / (a / 2)) * planeGaussian a z :=
      mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
    _ = (a / 2)⁻¹ * (Real.exp (a / 2 * q) * Real.exp (-a * q)) := by
      change (Real.exp (a / 2 * q) / (a / 2)) * Real.exp (-a * q) = _
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [← Real.exp_add]
      change (a / 2)⁻¹ * Real.exp (a / 2 * q + -a * q) =
        (a / 2)⁻¹ * Real.exp (-(a / 2) * q)
      rw [show a / 2 * q + -a * q = -(a / 2) * q by ring]

private theorem planeGaussian_hasDerivAt (a : ℝ) (z : Fin 2 → ℝ) :
    HasDerivAt (fun s => planeGaussian s z) (-(planeQuadratic z * planeGaussian a z)) a := by
  have hlin : HasDerivAt (fun s : ℝ => -s * planeQuadratic z) (-planeQuadratic z) a := by
    have h := (hasDerivAt_id' a).neg.mul_const (planeQuadratic z)
    simp only [neg_mul,one_mul] at h
    exact h
  simpa only [planeGaussian, mul_neg, neg_mul, mul_comm] using hlin.exp

theorem planeMoment_mass (a : ℝ) (ha : 0 < a) :
    (∫ z : Fin 2 → ℝ, planeQuadratic z * planeGaussian a z ∂volume) = Real.pi / a ^ 2 := by
  let D : ℝ → (Fin 2 → ℝ) → ℝ := fun s z => -(planeQuadratic z * planeGaussian s z)
  let B : (Fin 2 → ℝ) → ℝ := fun z => planeQuadratic z * planeGaussian (a / 2) z
  have hnear : Ioi (a / 2) ∈ 𝓝 a := Ioi_mem_nhds (half_lt_self ha)
  have hF : ∀ᶠ s in 𝓝 a, AEStronglyMeasurable (planeGaussian s) volume :=
    Eventually.of_forall (fun s => (continuous_planeGaussian s).aestronglyMeasurable)
  have hD : AEStronglyMeasurable (D a) volume := (planeMoment_integrable a ha).neg.aestronglyMeasurable
  have hB : Integrable B volume := planeMoment_integrable (a / 2) (half_pos ha)
  have hbound : ∀ᵐ z ∂volume, ∀ s ∈ Ioi (a / 2), ‖D s z‖ ≤ B z := by
    apply ae_of_all volume
    intro z s hs
    have hq := planeQuadratic_nonneg z
    change ‖-(planeQuadratic z * planeGaussian s z)‖ ≤
      planeQuadratic z * planeGaussian (a / 2) z
    unfold planeGaussian
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg hq (Real.exp_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (Set.mem_Ioi.mp hs).le) hq)) hq
  have hdiff : ∀ᵐ z ∂volume, ∀ s ∈ Ioi (a / 2),
      HasDerivAt (fun t => planeGaussian t z) (D s z) s :=
    ae_of_all volume (fun z s _ => planeGaussian_hasDerivAt s z)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := planeGaussian) (F' := D) (bound := B) hnear hF
    (planeGaussian_integrable a ha) hD hbound hB hdiff).2
  have hfrac : HasDerivAt (fun t : ℝ => Real.pi / t) (-(Real.pi / a ^ 2)) a := by
    have h := (hasDerivAt_const a Real.pi).div (hasDerivAt_id' a) ha.ne'
    simp only [zero_mul,mul_one,zero_sub,neg_div] at h
    exact h
  have heq : (fun t => ∫ z : Fin 2 → ℝ, planeGaussian t z ∂volume) =ᶠ[𝓝 a]
      fun t => Real.pi / t := by
    filter_upwards [Ioi_mem_nhds ha] with t ht
    exact planeGaussian_mass t ht
  exact neg_injective (by
    simpa only [D, integral_neg] using hd.unique (hfrac.congr_of_eventuallyEq heq))

theorem planeGaussian_affine_mass (a c d : ℝ) (ha : 0 < a) :
    Integrable (fun z => (c + d * planeQuadratic z) * planeGaussian a z)
        (volume : Measure (Fin 2 → ℝ)) ∧
      (∫ z : Fin 2 → ℝ, (c + d * planeQuadratic z) * planeGaussian a z ∂volume) =
        c * (Real.pi / a) + d * (Real.pi / a ^ 2) := by
  have hf := (planeGaussian_integrable a ha).const_mul c
  have hm := (planeMoment_integrable a ha).const_mul d
  have he : (fun z => (c + d * planeQuadratic z) * planeGaussian a z) =
      fun z => c * planeGaussian a z + d * (planeQuadratic z * planeGaussian a z) := by
    funext z
    ring
  rw [he]
  refine ⟨hf.add hm, ?_⟩
  rw [integral_add hf hm, integral_const_mul, integral_const_mul,
    planeGaussian_mass a ha, planeMoment_mass a ha]

theorem planeGaussian_angle_mass (θ c d : ℝ) (hθ : Real.cos θ < 1) :
    let a := (1 - Real.cos θ) / 2
    Integrable (fun z => (c + d * planeQuadratic z) * planeGaussian a z)
        (volume : Measure (Fin 2 → ℝ)) ∧
      (∫ z : Fin 2 → ℝ, (c + d * planeQuadratic z) * planeGaussian a z ∂volume) =
        (2 * c * Real.pi) / (1 - Real.cos θ) + (4 * d * Real.pi) / (1 - Real.cos θ) ^ 2 := by
  let a := (1 - Real.cos θ) / 2
  have ha : 0 < a := div_pos (sub_pos.mpr hθ) two_pos
  obtain ⟨hi, he⟩ := planeGaussian_affine_mass a c d ha
  refine ⟨hi, he.trans ?_⟩
  dsimp [a]
  field_simp [ne_of_gt (sub_pos.mpr hθ)] <;> ring

#print axioms planeQuadratic
#print axioms planeGaussian
#print axioms planeGaussian_integrable
#print axioms planeGaussian_mass
#print axioms planeMoment_integrable
#print axioms planeMoment_mass
#print axioms planeGaussian_affine_mass
#print axioms planeGaussian_angle_mass

end Knot036.Gaussian
end
