import KnotHolonomy.ProofExecution20261113.OriginalOneTerminalProjectionGivesBothVanishingReadsAndTheSameTests

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000000

open KnotHolonomy.ProofExecution20261113
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram)
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4)
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace Classical _root_.Topology Matrix Matrix.Norms.Elementwise ENNReal
local notation "Quat" => Quaternion ℝ
open private intermediate_restriction from
  KnotHolonomy.ProofExecution20261113.OriginalOneTerminalProjectionGivesBothVanishingReadsAndTheSameTests

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSignedProjectionOnTheActualSlabCarriesBothWeakTestsAndBothScales

private theorem signed_norm (μ : Measure E4) (f : E4 → Quat)
    (e : ℝ) (he : e = 1 ∨ e = -1) :
    eLpNorm (fun x => e • f x) 2 μ = eLpNorm f 2 μ := by
  rcases he with rfl | rfl
  · simp only [one_smul]
  · simp only [neg_one_smul]
    exact eLpNorm_neg f 2 μ

private theorem signed_tests (μ : Measure E4) (g : Fin 4 → Fin 4 → E4 → ℝ)
    (r u : Fin 4 → E4 → Quat) (w φ : E4 → Quat)
    (e : ℝ) (he : e = 1 ∨ e = -1)
    (h₁ : ∀ i, (∫ x, ⟪r i x, φ x⟫_ℝ ∂μ) +
      (∫ x, ⟪w x, u i x⟫_ℝ ∂μ) = 0)
    (h₂ : (∫ x, ∑ i, ∑ j, g i j x * ⟪r i x, u j x⟫_ℝ ∂μ) = 0) :
    (∀ i, (∫ x, ⟪e • r i x, φ x⟫_ℝ ∂μ) +
      (∫ x, ⟪e • w x, u i x⟫_ℝ ∂μ) = 0) ∧
    (∫ x, ∑ i, ∑ j, g i j x * ⟪e • r i x, u j x⟫_ℝ ∂μ) = 0 := by
  rcases he with rfl | rfl
  · simp only [one_smul]
    exact ⟨h₁, h₂⟩
  constructor
  · intro i
    simp only [neg_one_smul, inner_neg_left, integral_neg, ← neg_add, h₁ i, neg_zero]
  · simp only [neg_one_smul, inner_neg_left, mul_neg, Finset.sum_neg_distrib,
      integral_neg, h₂, neg_zero]

private theorem simultaneous_decay (c D F : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hunit : ∀ n, Real.sqrt (D n) ≤ 1)
    (hD : Tendsto (fun n => Real.sqrt (D n)) atTop (𝓝 0))
    (hcD : Tendsto (fun n => |c n| * Real.sqrt (D n)) atTop (𝓝 0))
    (hF : ∀ n, 0 ≤ F n ∧ F n ≤ C * Real.sqrt (D n)) :
    (∀ n, F n ≤ C) ∧ Tendsto F atTop (𝓝 0) ∧
    Tendsto (fun n => |c n| * F n) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact (hF n).2.trans (mul_le_of_le_one_right hC (hunit n))
  · have hlim : Tendsto (fun n => C * Real.sqrt (D n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hD.const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => (hF n).1) (fun n => (hF n).2)
  · have hlim : Tendsto (fun n => C * (|c n| * Real.sqrt (D n))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hcD.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => mul_nonneg (abs_nonneg _) (hF n).1) ?_
    intro n
    exact (mul_le_mul_of_nonneg_left (hF n).2 (abs_nonneg (c n))).trans_eq
      (mul_left_comm _ _ _)

theorem the_signed_projection_on_the_actual_slab_carries_both_weak_tests_and_both_scales :
∀ (U V W : Set E4), V ⊆ W → W ⊆ U → volume.restrict V = volume.restrict U →
  ∀ (c D : ℕ → ℝ) (C : ℝ), 0 ≤ C →
    (∀ n, Real.sqrt (D n) ≤ 1) →
    Tendsto (fun n => Real.sqrt (D n)) atTop (𝓝 0) →
    Tendsto (fun n => |c n| * Real.sqrt (D n)) atTop (𝓝 0) →
  ∀ e : ℝ, e = 1 ∨ e = -1 →
  ∀ (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quat)
    (A : ℕ → Fin 4 → E4 → Quat) (obs : ℕ → E4 → Quat),
    let μ := volume.restrict V
    let Z₁ := Lp Quat 2 μ
    let d₀ := fun (i : Fin 4) (v : E4 → Quat) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let dir := fun (C E : Fin 4 → E4 → Quat)
      (i : Fin 4) (v : E4 → Quat) x =>
        d₀ i v x + E i x * v x - v x * C i x
    let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
    ∀ (w : ℕ → Z₁) (R : ℕ → Fin 4 → Z₁),
    (∀ n,
      (⇑(w n) =ᵐ[μ] obs n) ∧
      (∑ i, (eLpNorm (⇑(R n i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖R n i‖) ∧
      (∑ i, ‖R n i‖) ≤ C * Real.sqrt (D n) ∧
      (∀ φ : E4 → Quat,
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∀ i, (∫ x, ⟪R n i x, φ x⟫_ℝ ∂μ) +
          (∫ x, ⟪w n x, dir (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
        (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪R n i x, dir (A n) B j φ x⟫_ℝ ∂μ) = 0)) →
    let r' := fun (n : ℕ) (i : Fin 4) (z : E4) => e • R n i z
    let w₀ := fun (n : ℕ) (z : E4) => e • w n z
    let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
    (∀ n,
      (∀ i, MemLp (r' n i) 2 (volume.restrict U)) ∧
      MemLp (w₀ n) 2 μ ∧
      (w₀ n =ᵐ[volume.restrict W] (fun z => e • obs n z)) ∧
      (∀ φ : E4 → Quat,
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
          (∫ x, ⟪w₀ n x, dir (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
        (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, dir (A n) B j φ x⟫_ℝ ∂μ) = 0)) ∧
    (∀ n, E₀ U n ≤ C) ∧
    Tendsto (E₀ U) atTop (𝓝 0) ∧
    Tendsto (fun n => |c n| * E₀ U n) atTop (𝓝 0) := by
  intro U V W hVW hWU hfull c D C hC hunit hD hcD e he G ρ B A obs
    μ Z₁ d₀ dir g₀ w R hproj r' w₀ E₀
  have hW : volume.restrict W = μ :=
    intermediate_restriction U V W hVW hWU hfull
  have hU : volume.restrict U = μ := hfull.symm
  constructor
  · intro n
    obtain ⟨hobs, _, _, htest⟩ := hproj n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      rw [hU]
      exact (Lp.memLp (R n i)).const_smul e
    · exact (Lp.memLp (w n)).const_smul e
    · rw [hW]
      filter_upwards [hobs] with z hz
      exact congrArg (fun q : Quat => e • q) hz
    · intro φ hφ hcomp hsupp
      obtain ⟨h₁, h₂⟩ := htest φ hφ hcomp hsupp
      exact signed_tests μ g₀ (fun i => ⇑(R n i)) (fun i => dir (A n) B i φ)
        (⇑(w n)) φ e he h₁ h₂
  · apply simultaneous_decay c D (E₀ U) C hC hunit hD hcD
    intro n
    have hnorm : E₀ U n = ∑ i, ‖R n i‖ := by
      refine Eq.trans ?_ (hproj n).2.1
      refine Finset.sum_congr rfl ?_
      intro i _
      exact congrArg ENNReal.toReal (signed_norm (volume.restrict U) (⇑(R n i)) e he)
    rw [hnorm]
    exact ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, (hproj n).2.2.1⟩

private theorem checkedExpected :
  ∀ (U V W : Set E4), V ⊆ W → W ⊆ U → volume.restrict V = volume.restrict U →
  ∀ (c D : ℕ → ℝ) (C : ℝ), 0 ≤ C →
    (∀ n, Real.sqrt (D n) ≤ 1) →
    Tendsto (fun n => Real.sqrt (D n)) atTop (𝓝 0) →
    Tendsto (fun n => |c n| * Real.sqrt (D n)) atTop (𝓝 0) →
  ∀ e : ℝ, e = 1 ∨ e = -1 →
  ∀ (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quat)
    (A : ℕ → Fin 4 → E4 → Quat) (obs : ℕ → E4 → Quat),
    let μ := volume.restrict V
    let Z₁ := Lp Quat 2 μ
    let d₀ := fun (i : Fin 4) (v : E4 → Quat) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let dir := fun (C E : Fin 4 → E4 → Quat)
      (i : Fin 4) (v : E4 → Quat) x =>
        d₀ i v x + E i x * v x - v x * C i x
    let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
    ∀ (w : ℕ → Z₁) (R : ℕ → Fin 4 → Z₁),
    (∀ n,
      (⇑(w n) =ᵐ[μ] obs n) ∧
      (∑ i, (eLpNorm (⇑(R n i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖R n i‖) ∧
      (∑ i, ‖R n i‖) ≤ C * Real.sqrt (D n) ∧
      (∀ φ : E4 → Quat,
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∀ i, (∫ x, ⟪R n i x, φ x⟫_ℝ ∂μ) +
          (∫ x, ⟪w n x, dir (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
        (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪R n i x, dir (A n) B j φ x⟫_ℝ ∂μ) = 0)) →
    let r' := fun (n : ℕ) (i : Fin 4) (z : E4) => e • R n i z
    let w₀ := fun (n : ℕ) (z : E4) => e • w n z
    let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
    (∀ n,
      (∀ i, MemLp (r' n i) 2 (volume.restrict U)) ∧
      MemLp (w₀ n) 2 μ ∧
      (w₀ n =ᵐ[volume.restrict W] (fun z => e • obs n z)) ∧
      (∀ φ : E4 → Quat,
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
          (∫ x, ⟪w₀ n x, dir (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
        (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, dir (A n) B j φ x⟫_ℝ ∂μ) = 0)) ∧
    (∀ n, E₀ U n ≤ C) ∧
    Tendsto (E₀ U) atTop (𝓝 0) ∧
    Tendsto (fun n => |c n| * E₀ U n) atTop (𝓝 0) := the_signed_projection_on_the_actual_slab_carries_both_weak_tests_and_both_scales

end KnotHolonomy.ProofExecution20261113.OriginalTheSignedProjectionOnTheActualSlabCarriesBothWeakTestsAndBothScales
