import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricDilationMakesItsActualCoefficientDefectSmall
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3HasItsActualPhysicalWeightedNeumannInverse

noncomputable section

open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms

abbrev E4 := S4StereographicMetric.E4
abbrev V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
abbrev Gram := Matrix (Fin 4) (Fin 4) ℝ

def coordinateOneSquare (a : Fin 4 → V) : ℝ :=
  ∑ i : Fin 4, ‖a i‖ ^ 2

def coordinateTwoSquare (F : Fin 4 → Fin 4 → V) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ‖F i j‖ ^ 2

def metricOneSquare (H : Gram) (a : Fin 4 → V) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, H i j * inner ℝ (a i) (a j)

def metricTwoSquare (H : Gram) (F : Fin 4 → Fin 4 → V) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
    (H i k * H j l) * inner ℝ (F i j) (F k l)

def ExpectedActualFiberNormPerturbation : Prop :=
  ∀ (H : Gram) (η : ℝ), 0 ≤ η →
    (∀ i j : Fin 4, |(H - 1) i j| ≤ η) →
    (∀ a : Fin 4 → V,
      |metricOneSquare H a - coordinateOneSquare a| ≤ 4 * η * coordinateOneSquare a) ∧
    ∀ F : Fin 4 → Fin 4 → V,
      |metricTwoSquare H F - coordinateTwoSquare F| ≤
        16 * η * (2 + η) * coordinateTwoSquare F

def ExpectedActualSameDilationFormFiberComparisons : Prop :=
  let C := Metric.closedBall (0 : E4) 1
  let b := S4StereographicMetric.basis
  ∀ (g : E4 → Gram), (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
    (∀ x ∈ C, (g x).PosDef) → g 0 = 1 →
    ∃ (ρ : E4 → ℝ) (G : E4 → Gram),
      ContDiff ℝ ∞ ρ ∧ (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) ∧
      (∀ x ∈ C, ρ x = Real.sqrt (g x).det ∧ 0 < ρ x ∧ G x = ρ x • (g x)⁻¹) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 / 128 →
        ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ r : ℝ, 0 ≤ r → r ≤ r₀ →
          let gᵣ := fun x : E4 => g (r • x)
          let ρᵣ := fun x : E4 => ρ (r • x)
          let Gᵣ := fun x : E4 => G (r • x)
          ∀ x ∈ C,
            (gᵣ x).PosDef ∧ ρᵣ x = Real.sqrt (gᵣ x).det ∧ 0 < ρᵣ x ∧
            Gᵣ x = ρᵣ x • (gᵣ x)⁻¹ ∧ |ρᵣ x - 1| ≤ η ∧
            (∀ i j : Fin 4,
              |(Gᵣ x - 1) i j| ≤ η ∧ |((gᵣ x)⁻¹ - 1) i j| ≤ η ∧
              ∀ k : Fin 4, |fderiv ℝ (fun y => Gᵣ y i j) x (b k)| ≤ η) ∧
            (∀ a : Fin 4 → V,
              (1 / 2 : ℝ) * coordinateOneSquare a ≤ metricOneSquare (gᵣ x)⁻¹ a ∧
              metricOneSquare (gᵣ x)⁻¹ a ≤ (3 / 2 : ℝ) * coordinateOneSquare a) ∧
            (∀ F : Fin 4 → Fin 4 → V,
              (1 / 2 : ℝ) * coordinateTwoSquare F ≤ metricTwoSquare (gᵣ x)⁻¹ F ∧
              metricTwoSquare (gᵣ x)⁻¹ F ≤ (3 / 2 : ℝ) * coordinateTwoSquare F)


local instance : NormedAddCommGroup V :=
  inferInstanceAs (NormedAddCommGroup KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel)

local instance : InnerProductSpace ℝ V :=
  inferInstanceAs (InnerProductSpace ℝ KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem error_quadratic_bound {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (a : ι → V) (η : ℝ) (hη : 0 ≤ η) (hW : ∀ i j, |W i j| ≤ η) :
    |∑ i : ι, ∑ j : ι, W i j * inner ℝ (a i) (a j)| ≤
      (Fintype.card ι : ℝ) * η * ∑ i : ι, ‖a i‖ ^ 2 := by
  let s (i : ι) : ℝ := ‖a i‖ ^ 2
  have hTerm (i j : ι) : |W i j * inner ℝ (a i) (a j)| ≤ (η / 2) * s i + (η / 2) * s j := by
    rw [abs_mul]
    calc
      _ ≤ η * (‖a i‖ * ‖a j‖) :=
        mul_le_mul (hW i j) (abs_real_inner_le_norm (a i) (a j)) (abs_nonneg _) hη
      _ ≤ η * ((s i + s j) / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hη
        change ‖a i‖ * ‖a j‖ ≤ (‖a i‖ ^ 2 + ‖a j‖ ^ 2) / 2
        nlinarith only [sq_nonneg (‖a i‖ - ‖a j‖)]
      _ = _ := by ring
  have hConst : (∑ i : ι, ∑ _ : ι, (η / 2) * s i) =
      ((Fintype.card ι : ℝ) * (η / 2)) * ∑ i : ι, s i := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc, Finset.mul_sum]
  have hSwap : (∑ _ : ι, ∑ j : ι, (η / 2) * s j) =
      ∑ i : ι, ∑ _ : ι, (η / 2) * s i := Finset.sum_comm
  calc
    _ ≤ ∑ i : ι, |∑ j : ι, W i j * inner ℝ (a i) (a j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ∑ j : ι, |W i j * inner ℝ (a i) (a j)| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ∑ j : ι, ((η / 2) * s i + (η / 2) * s j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hTerm i j
    _ = _ := by
      rw [show (∑ i : ι, ‖a i‖ ^ 2) = ∑ i : ι, s i from rfl]
      simp only [Finset.sum_add_distrib, hSwap, hConst]
      ring

private theorem identity_inner_sum (x : V) (a : Fin 4 → V) (i : Fin 4) :
    (∑ j : Fin 4, (1 : Gram) i j * inner ℝ x (a j)) = inner ℝ x (a i) := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Matrix.one_apply_ne hj.symm]
  · simp

private theorem identity_pair_inner_sum (F : Fin 4 → Fin 4 → V) (i j : Fin 4) :
    (∑ k : Fin 4, ∑ l : Fin 4,
      ((1 : Gram) i k * (1 : Gram) j l) * inner ℝ (F i j) (F k l)) = ‖F i j‖ ^ 2 := by
  calc
    _ = ∑ k : Fin 4, (1 : Gram) i k *
        (∑ l : Fin 4, (1 : Gram) j l * inner ℝ (F i j) (F k l)) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ k : Fin 4, (1 : Gram) i k * inner ℝ (F i j) (F k j) := by
      simp only [identity_inner_sum]
    _ = _ := (identity_inner_sum (F i j) (fun k => F k j) i).trans (real_inner_self_eq_norm_sq (F i j))

private theorem product_entry_error {x y u v η : ℝ}
    (hx : |x - u| ≤ η) (hy : |y - v| ≤ η) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hη : 0 ≤ η) :
    |x * y - u * v| ≤ η * (2 + η) := by
  have hyBound : |y| ≤ η + 1 := by
    rw [show y = (y - v) + v by ring]
    exact (abs_add_le _ _).trans (add_le_add hy hv)
  rw [show x * y - u * v = (x - u) * y + u * (y - v) by ring]
  calc
    _ ≤ |(x - u) * y| + |u * (y - v)| := abs_add_le _ _
    _ ≤ η * (η + 1) + 1 * η := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul hx hyBound (abs_nonneg _) hη)
        (mul_le_mul hu hy (abs_nonneg _) zero_le_one)
    _ = _ := by ring

set_option maxHeartbeats 2200000 in
theorem the_actual_inverse_gram_perturbs_its_original_form_fiber_norms :
    ExpectedActualFiberNormPerturbation := by
  intro H η hη hEntry
  have hOne (i j : Fin 4) : |(1 : Gram) i j| ≤ 1 := by
    rw [Matrix.one_apply]
    split <;> norm_num
  constructor
  · intro a
    have hId (i : Fin 4) : (∑ j : Fin 4, (1 : Gram) i j * inner ℝ (a i) (a j)) = ‖a i‖ ^ 2 :=
      (identity_inner_sum (a i) a i).trans (real_inner_self_eq_norm_sq (a i))
    have hDiff : metricOneSquare H a - coordinateOneSquare a =
        ∑ i : Fin 4, ∑ j : Fin 4, (H - 1) i j * inner ℝ (a i) (a j) := by
      simp only [metricOneSquare, coordinateOneSquare, Matrix.sub_apply, sub_mul,
        Finset.sum_sub_distrib, hId]
    rw [hDiff]
    simpa only [Fintype.card_fin, Nat.cast_ofNat, coordinateOneSquare] using
      error_quadratic_bound (fun i j => (H - 1) i j) a η hη hEntry
  · intro F
    let a (ij : Fin 4 × Fin 4) : V := F ij.1 ij.2
    let W (ij kl : Fin 4 × Fin 4) : ℝ :=
      H ij.1 kl.1 * H ij.2 kl.2 - (1 : Gram) ij.1 kl.1 * (1 : Gram) ij.2 kl.2
    have hw (ij kl : Fin 4 × Fin 4) : |W ij kl| ≤ η * (2 + η) :=
      product_entry_error (hEntry ij.1 kl.1) (hEntry ij.2 kl.2) (hOne ij.1 kl.1) (hOne ij.2 kl.2) hη
    have hDiff : metricTwoSquare H F - coordinateTwoSquare F =
        (1 / 2 : ℝ) * ∑ ij : Fin 4 × Fin 4, ∑ kl : Fin 4 × Fin 4, W ij kl * inner ℝ (a ij) (a kl) := by
      unfold metricTwoSquare coordinateTwoSquare
      rw [← mul_sub]
      simp only [Fintype.sum_prod_type, W, a, sub_mul, Finset.sum_sub_distrib, identity_pair_inner_sum]
    have hBound := error_quadratic_bound W a (η * (2 + η)) (by positivity) hw
    calc
      _ = (1 / 2 : ℝ) * |∑ ij : Fin 4 × Fin 4, ∑ kl : Fin 4 × Fin 4, W ij kl * inner ℝ (a ij) (a kl)| := by
        rw [hDiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * (16 * (η * (2 + η)) * ∑ ij : Fin 4 × Fin 4, ‖a ij‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa [Fintype.card_prod] using hBound
      _ = _ := by
        simp only [coordinateTwoSquare, Fintype.sum_prod_type, a]
        ring

private theorem comparison_of_abs_defect {Q R δ : ℝ} (hR : 0 ≤ R) (hδ : δ ≤ 1 / 2)
    (h : |Q - R| ≤ δ * R) : (1 / 2 : ℝ) * R ≤ Q ∧ Q ≤ (3 / 2 : ℝ) * R := by
  have hh := abs_le.mp (h.trans (mul_le_mul_of_nonneg_right hδ hR))
  exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_normalized_dilation_keeps_its_actual_form_fiber_comparisons :
    ExpectedActualSameDilationFormFiberComparisons := by
  dsimp only [ExpectedActualSameDilationFormFiberComparisons]
  intro g hg hPos hZero
  obtain ⟨ρ, G, hρ, hG, hMetric, hG0, hSmall⟩ :=
    OriginalUnitBallMetricDilationMakesItsActualCoefficientDefectSmall.the_same_unit_ball_metric_dilation_makes_its_actual_coefficient_defect_small
      g hg hPos hZero
  refine ⟨ρ, G, hρ, hG, hMetric, ?_⟩
  intro η hη hηSmall
  obtain ⟨r₁, hr₁, hr₁One, h₁⟩ := hSmall η hη
  have hOrigin : (0 : E4) ∈ Metric.closedBall (0 : E4) 1 := Metric.mem_closedBall_self (by norm_num)
  have hρ0 : ρ 0 = 1 := by rw [(hMetric 0 hOrigin).1, hZero, Matrix.det_one, Real.sqrt_one]
  have hNearRho : ∀ᶠ x : E4 in 𝓝 0, |ρ x - 1| < η := by
    have hc : Tendsto ρ (𝓝 0) (𝓝 (ρ 0)) := hρ.continuous.continuousAt
    simpa only [Real.dist_eq, hρ0] using Metric.tendsto_nhds.mp hc η hη
  have hNearInverse (i j : Fin 4) : ∀ᶠ x : E4 in 𝓝 0,
      |G x i j / ρ x - (1 : Gram) i j| < η := by
    have hc : ContinuousAt (fun x : E4 => G x i j / ρ x) 0 :=
      (hG i j).continuous.continuousAt.div hρ.continuous.continuousAt (by simp [hρ0])
    simpa only [Real.dist_eq, hρ0, hG0, div_one] using
      Metric.tendsto_nhds.mp hc.tendsto η hη
  have hNear : ∀ᶠ x : E4 in 𝓝 0,
      |ρ x - 1| < η ∧ ∀ i j : Fin 4, |G x i j / ρ x - (1 : Gram) i j| < η :=
    hNearRho.and (eventually_all.2 fun i => eventually_all.2 fun j => hNearInverse i j)
  obtain ⟨δ, hδ, hδNear⟩ := Metric.mem_nhds_iff.1 hNear
  have hOne : 4 * η ≤ 1 / 2 := by linarith only [hηSmall]
  have hTwo : 16 * η * (2 + η) ≤ 1 / 2 := by
    calc
      _ ≤ 16 * (1 / 128 : ℝ) * (2 + (1 / 128 : ℝ)) := by gcongr
      _ ≤ _ := by norm_num
  let r₀ := min r₁ (δ / 2)
  have hr₀₁ : r₀ ≤ r₁ := min_le_left _ _
  refine ⟨r₀, lt_min hr₁ (half_pos hδ), hr₀₁.trans hr₁One, ?_⟩
  intro r hr hrr₀ x hx
  let y := r • x
  have hyNorm : ‖y‖ ≤ r := by
    have hxNorm : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    change ‖r • x‖ ≤ r
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hxNorm hr
  have hy : y ∈ Metric.closedBall (0 : E4) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      hyNorm.trans (hrr₀.trans (hr₀₁.trans hr₁One))
  have hyNear : y ∈ Metric.ball (0 : E4) δ := by
    have hr₀δ : r₀ ≤ δ / 2 := min_le_right _ _
    simpa only [Metric.mem_ball, dist_zero_right] using
      (hyNorm.trans (hrr₀.trans hr₀δ)).trans_lt (half_lt_self hδ)
  have hGeo := hMetric y hy
  have hAt := hδNear hyNear
  have hInvEq (i j : Fin 4) : G y i j / ρ y = ((g y)⁻¹) i j := by
    rw [hGeo.2.2, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hGeo.2.1.ne']
  have hInvSmall (i j : Fin 4) : |((g y)⁻¹ - 1) i j| ≤ η := by
    rw [Matrix.sub_apply, ← hInvEq i j]
    exact (hAt.2 i j).le
  have hGSmall (i j : Fin 4) :
      |(G y - 1) i j| ≤ η ∧
        ∀ k : Fin 4, |fderiv ℝ (fun z : E4 => G (r • z) i j) x (S4StereographicMetric.basis k)| ≤ η := by
    by_cases hr0 : r = 0
    · subst r
      simp [y, hG0, hη.le]
    · have h := (h₁ r (lt_of_le_of_ne hr (fun h => hr0 h.symm)) (hrr₀.trans hr₀₁)).2 x hx i j
      exact ⟨h.1, fun k => (h.2 k).2⟩
  have hForms := the_actual_inverse_gram_perturbs_its_original_form_fiber_norms (g y)⁻¹ η hη.le hInvSmall
  refine ⟨hPos y hy, hGeo.1, hGeo.2.1, hGeo.2.2, hAt.1.le,
    fun i j => ⟨(hGSmall i j).1, hInvSmall i j, (hGSmall i j).2⟩, ?_, ?_⟩
  · intro a
    exact comparison_of_abs_defect (Finset.sum_nonneg fun i _ => sq_nonneg ‖a i‖) hOne (hForms.1 a)
  · intro F
    exact comparison_of_abs_defect
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖F i j‖))
      hTwo (hForms.2 F)

#print axioms the_actual_inverse_gram_perturbs_its_original_form_fiber_norms
#print axioms the_same_normalized_dilation_keeps_its_actual_form_fiber_comparisons

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms
