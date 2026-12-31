import KnotHolonomy.ProofExecution20261113.OriginalUnitBallQuadraticCurvatureHasItsActualCriticalProducts

noncomputable section

open MeasureTheory
open scoped ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombBranchAbsorbsItsActualQuadraticCurvature

open OriginalUnitBallQuadraticCurvatureHasItsActualCriticalProducts (E4 V bracket)

abbrev FieldJet (μ : Measure E4) (p : ℝ≥0∞) :=
  Fin 4 → Lp V p μ × (Fin 4 → Lp V p μ)

abbrev Curvature (μ : Measure E4) (p : ℝ≥0∞) := Fin 4 → Fin 4 → Lp V p μ

def values {μ : Measure E4} {p : ℝ≥0∞} (a : FieldJet μ p) : Fin 4 → Lp V p μ :=
  fun i => (a i).1

def exterior {μ : Measure E4} {p : ℝ≥0∞} (a : FieldJet μ p) : Curvature μ p :=
  fun i j => (a j).2 i - (a i).2 j

def ExpectedActualSameCurvatureCriticalAbsorption : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (C₂ C₃ S₄ S₁₂ : ℝ), 0 < C₂ → 0 < C₃ → 0 < S₄ → 0 < S₁₂ →
    ∃ (η ε : ℝ), 0 < η ∧ 0 < ε ∧
      ∀ (μ : Measure E4) (a₂ : FieldJet μ 2) (a₃ : FieldJet μ 3)
        (a₄ : Fin 4 → Lp V 4 μ) (a₁₂ : Fin 4 → Lp V 12 μ) (F₂ : Curvature μ 2) (F₃ : Curvature μ 3),
        (∀ i, ((fun x : E4 => (a₂ i).1 x) =ᵐ[μ] fun x => (a₃ i).1 x) ∧
          ((fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a₂ i).1 x) ∧
          ((fun x : E4 => a₁₂ i x) =ᵐ[μ] fun x => (a₃ i).1 x)) →
        (∀ i j, ((fun x : E4 => (a₂ j).2 i x) =ᵐ[μ] fun x => (a₃ j).2 i x) ∧
          ((fun x : E4 => F₂ i j x) =ᵐ[μ] fun x => F₃ i j x)) →
        (∀ i j, (fun x : E4 => F₂ i j x) =ᵐ[μ]
          fun x => exterior a₂ i j x + bracket (a₄ i x) (a₄ j x)) →
        ‖a₂‖ ≤ C₂ * ‖exterior a₂‖ →
        ‖a₃‖ ≤ C₃ * (‖exterior a₃‖ + ‖values a₃‖) →
        ‖a₄‖ ≤ S₄ * ‖a₂‖ → ‖a₁₂‖ ≤ S₁₂ * ‖a₃‖ → ‖a₄‖ ≤ η →
        ∃ (Q₂ : Curvature μ 2) (Q₃ : Curvature μ 3),
          (∀ i j,
            ((fun x : E4 => Q₂ i j x) =ᵐ[μ] fun x => bracket (a₄ i x) (a₄ j x)) ∧
            ((fun x : E4 => Q₂ i j x) =ᵐ[μ] fun x => Q₃ i j x)) ∧
          exterior a₂ = F₂ - Q₂ ∧ exterior a₃ = F₃ - Q₃ ∧
          ‖a₂‖ + ‖a₄‖ ≤ (2 * C₂ * (1 + S₄)) * ‖F₂‖ ∧
          ‖a₃‖ + ‖a₁₂‖ ≤ (2 * C₃ * (1 + S₁₂)) * (‖F₃‖ + ‖values a₃‖) ∧
          (‖F₂‖ < ε → ‖a₄‖ < η / 2)


open Filter Function
open OriginalUnitBallQuadraticCurvatureHasItsActualCriticalProducts
  (the_same_actual_quadratic_curvature_has_its_l2_l3_reads)

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem exterior_ae_eq {μ : Measure E4} {p q : ℝ≥0∞}
    (a : FieldJet μ p) (b : FieldJet μ q)
    (h : ∀ i j, (fun x : E4 => (a j).2 i x) =ᵐ[μ] fun x => (b j).2 i x)
    (i j : Fin 4) :
    (fun x : E4 => exterior a i j x) =ᵐ[μ] fun x => exterior b i j x := by
  change (fun x : E4 => ((a j).2 i - (a i).2 j) x) =ᵐ[μ]
    fun x => ((b j).2 i - (b i).2 j) x
  exact (Lp.coeFn_sub ((a j).2 i) ((a i).2 j)).trans
    (((h i j).sub (h j i)).trans (Lp.coeFn_sub ((b j).2 i) ((b i).2 j)).symm)

private theorem eq_sub_of_ae_sum {μ : Measure E4} {p : ℝ≥0∞}
    (D F Q : Curvature μ p)
    (h : ∀ i j, (fun x : E4 => F i j x) =ᵐ[μ] fun x => D i j x + Q i j x) :
    D = F - Q := by
  funext i j
  change D i j = F i j - Q i j
  apply Lp.ext
  filter_upwards [h i j, Lp.coeFn_sub (F i j) (Q i j)] with x hf hs
  rw [hs, Pi.sub_apply, hf, add_sub_cancel_right]

private theorem scaled_quadratic_absorption
    {C K η S X L U Q : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hη : 0 ≤ η) (hX : 0 ≤ X) (hU : 0 ≤ U)
    (hQ : Q ≤ K * L * U) (hL : L ≤ η) (hS : U ≤ S * X)
    (hFactor : C * K * S * η ≤ 1 / 2) :
    C * Q ≤ (1 / 2 : ℝ) * X := by
  calc
    C * Q ≤ C * (K * L * U) := mul_le_mul_of_nonneg_left hQ hC
    _ ≤ C * (K * η * (S * X)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hL hK) hS hU (mul_nonneg hK hη)) hC
    _ = (C * K * S * η) * X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hFactor hX

private theorem absorb_half {C X Y Q : ℝ}
    (h : X ≤ C * (Y + Q)) (hHalf : C * Q ≤ (1 / 2 : ℝ) * X) :
    X ≤ 2 * C * Y := by
  rw [mul_add] at h
  linarith only [h, hHalf]

private theorem add_sobolev_companion {C S R X Y : ℝ}
    (hS : 0 ≤ S) (hX : X ≤ 2 * C * R) (hY : Y ≤ S * X) :
    X + Y ≤ (2 * C * (1 + S)) * R := by
  calc
    X + Y ≤ (1 + S) * X := by linarith only [hY]
    _ ≤ (1 + S) * (2 * C * R) := mul_le_mul_of_nonneg_left hX (by positivity)
    _ = _ := by ring

theorem the_same_coulomb_branch_absorbs_its_actual_quadratic_curvature :
    ExpectedActualSameCurvatureCriticalAbsorption := by
  intro C₂ C₃ S₄ S₁₂ hC₂ hC₃ hS₄ hS₁₂
  let K := ‖bracket‖
  have hK : 0 ≤ K := norm_nonneg bracket
  let D₂ := C₂ * K * S₄
  let D₃ := C₃ * K * S₁₂
  have hD₂ : 0 ≤ D₂ := mul_nonneg (mul_nonneg hC₂.le hK) hS₄.le
  have hD₃ : 0 ≤ D₃ := mul_nonneg (mul_nonneg hC₃.le hK) hS₁₂.le
  let D := D₂ + D₃ + 1
  have hD : 0 < D := by positivity
  let η := (1 / 2 : ℝ) / D
  have hη : 0 < η := by positivity
  have hDη : D * η = (1 / 2 : ℝ) := by
    dsimp only [η]
    field_simp [hD.ne']
  have hFactor₂ : C₂ * K * S₄ * η ≤ (1 / 2 : ℝ) := by
    calc
      C₂ * K * S₄ * η = D₂ * η := rfl
      _ ≤ D * η := mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith only [hD₃]) hη.le
      _ = _ := hDη
  have hFactor₃ : C₃ * K * S₁₂ * η ≤ (1 / 2 : ℝ) := by
    calc
      C₃ * K * S₁₂ * η = D₃ * η := rfl
      _ ≤ D * η := mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith only [hD₂]) hη.le
      _ = _ := hDη

  let ε := η / (4 * C₂ * S₄)
  have hε : 0 < ε := by positivity
  refine ⟨η, ε, hη, hε, ?_⟩
  intro μ a₂ a₃ a₄ a₁₂ F₂ F₃ hValues hFirst hF₂ hLin₂ hLin₃ hSob₄ hSob₁₂ hCap
  have hSameValue (i : Fin 4) :
      (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => a₁₂ i x :=
    ((hValues i).2.1.trans (hValues i).1).trans (hValues i).2.2.symm
  obtain ⟨Q₂, Q₃, hQ₂Read, _, hQSame, _, _, hQ₂Norm, hQ₃Norm⟩ :=
    the_same_actual_quadratic_curvature_has_its_l2_l3_reads μ a₄ a₁₂ hSameValue
  have hSum₂ (i j : Fin 4) :
      (fun x : E4 => F₂ i j x) =ᵐ[μ] fun x => exterior a₂ i j x + Q₂ i j x := by
    filter_upwards [hF₂ i j, hQ₂Read i j] with x hF hQ
    rw [hQ]
    exact hF
  have hSum₃ (i j : Fin 4) :
      (fun x : E4 => F₃ i j x) =ᵐ[μ] fun x => exterior a₃ i j x + Q₃ i j x :=
    ((hFirst i j).2.symm.trans (hSum₂ i j)).trans
      ((exterior_ae_eq a₂ a₃ (fun k l => (hFirst k l).1) i j).add (hQSame i j))
  have hExterior₂ := eq_sub_of_ae_sum (exterior a₂) F₂ Q₂ hSum₂
  have hExterior₃ := eq_sub_of_ae_sum (exterior a₃) F₃ Q₃ hSum₃

  have hQ₂ : ‖Q₂‖ ≤ K * ‖a₄‖ * ‖a₄‖ := by
    simpa only [K, pow_two, mul_assoc] using hQ₂Norm
  have hHalf₂ : C₂ * ‖Q₂‖ ≤ (1 / 2 : ℝ) * ‖a₂‖ :=
    scaled_quadratic_absorption hC₂.le hK hη.le (norm_nonneg _) (norm_nonneg _)
      hQ₂ hCap hSob₄ hFactor₂
  have hHalf₃ : C₃ * ‖Q₃‖ ≤ (1 / 2 : ℝ) * ‖a₃‖ :=
    scaled_quadratic_absorption hC₃.le hK hη.le (norm_nonneg _) (norm_nonneg _)
      hQ₃Norm hCap hSob₁₂ hFactor₃
  have hBase₂ : ‖a₂‖ ≤ C₂ * (‖F₂‖ + ‖Q₂‖) := by
    rw [hExterior₂] at hLin₂
    exact hLin₂.trans (mul_le_mul_of_nonneg_left (norm_sub_le F₂ Q₂) hC₂.le)
  have hBase₃ : ‖a₃‖ ≤ C₃ * ((‖F₃‖ + ‖values a₃‖) + ‖Q₃‖) := by
    rw [hExterior₃] at hLin₃
    exact hLin₃.trans (mul_le_mul_of_nonneg_left (by linarith only [norm_sub_le F₃ Q₃]) hC₃.le)
  have hAbs₂ := absorb_half hBase₂ hHalf₂
  have hAbs₃ := absorb_half hBase₃ hHalf₃
  refine ⟨Q₂, Q₃, fun i j => ⟨hQ₂Read i j, hQSame i j⟩, hExterior₂, hExterior₃,
    add_sobolev_companion hS₄.le hAbs₂ hSob₄,
    add_sobolev_companion hS₁₂.le hAbs₃ hSob₁₂, ?_⟩
  intro hSmall
  calc
    ‖a₄‖ ≤ S₄ * ‖a₂‖ := hSob₄
    _ ≤ S₄ * (2 * C₂ * ‖F₂‖) := mul_le_mul_of_nonneg_left hAbs₂ hS₄.le
    _ < S₄ * (2 * C₂ * ε) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hSmall (by positivity)) hS₄
    _ = η / 2 := by
      dsimp only [ε]
      field_simp [hC₂.ne', hS₄.ne']
      ring

#print axioms the_same_coulomb_branch_absorbs_its_actual_quadratic_curvature

end KnotHolonomy.ProofExecution20261113.OriginalCoulombBranchAbsorbsItsActualQuadraticCurvature
