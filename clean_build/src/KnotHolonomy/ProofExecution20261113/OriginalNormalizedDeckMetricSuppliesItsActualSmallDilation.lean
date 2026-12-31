import KnotHolonomy.ProofExecution20261113.OriginalBallMetricChoicesShareTheirActualFirstRows
import KnotHolonomy.ProofExecution20261113.OriginalOrthogonalPullbackKeepsItsActualWeakJets

noncomputable section
open Set Matrix
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 210000

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedDeckMetricSuppliesItsActualSmallDilation

universe u

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 ClosedBall Sphere MetricField)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows normalFromGram)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)

def pullGram (O : E4 ≃ₗᵢ[ℝ] E4) (g : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let M : Matrix (Fin 4) (Fin 4) ℝ := rotationEntry O
  M * g * Mᵀ

def ExpectedActualNormalizedDeckMetricSuppliesItsSmallDilations : Prop :=
  ∀ (Γ : Type u) (rot : Γ → E4 ≃ₗᵢ[ℝ] E4)
    (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ),
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
    (∀ x ∈ ClosedBall, (g x).PosDef) → g 0 = 1 →
    physicalCoefficientRows g ρ G n →
    (∀ (γ : Γ) x, x ∈ ClosedBall → g (rot γ x) = pullGram (rot γ) (g x)) →
    ∀ κ > (0 : ℝ), ∀ η₀ > (0 : ℝ), ∀ η₁ > (0 : ℝ),
      ∃ s ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) s,
        let gᵣ : MetricField := fun x => g (r • x)
        let Gᵣ : MetricField := fun x => G (r • x)
        let ρᵣ : E4 → ℝ := fun x => ρ (r • x)
        let nᵣ := normalFromGram gᵣ
        (∀ i j, ContDiff ℝ ∞ (fun x => gᵣ x i j)) ∧
        (∀ x ∈ ClosedBall, (gᵣ x).PosDef) ∧
        physicalCoefficientRows gᵣ ρᵣ Gᵣ nᵣ ∧
        (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((gᵣ x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) ∧
        (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(Gᵣ x - 1) i j| ≤ min κ η₀) ∧
        (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
          |fderiv ℝ (fun y => Gᵣ y i j) x (S4StereographicMetric.basis k)| ≤ min κ η₁) ∧
        ∀ (γ : Γ) x, x ∈ ClosedBall →
          ρᵣ (rot γ x) = ρᵣ x ∧
          (gᵣ (rot γ x))⁻¹ = pullGram (rot γ) ((gᵣ x)⁻¹) ∧
          ∀ i j : Fin 4, Gᵣ (rot γ x) i j = ∑ a : Fin 4, ∑ b : Fin 4,
            rotationEntry (rot γ) i a * Gᵣ x a b * rotationEntry (rot γ) j b

open Filter

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

open private basis_rotation from
  KnotHolonomy.ProofExecution20261113.OriginalOrthogonalPullbackKeepsItsActualWeakJets

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

private theorem rotation_transpose_mul (O : E4 ≃ₗᵢ[ℝ] E4) :
    let M : Mat4 := rotationEntry O
    Mᵀ * M = 1 := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hb (i : Fin 4) : b i = S4StereographicMetric.basis i := EuclideanSpace.basisFun_apply _ _ i
  ext i j
  change (∑ k : Fin 4, rotationEntry O k i * rotationEntry O k j) = (1 : Mat4) i j
  calc
    _ = ∑ k : Fin 4, inner ℝ (O (S4StereographicMetric.basis i))
          (rotationEntry O k j • S4StereographicMetric.basis k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [real_inner_smul_right, real_inner_comm (S4StereographicMetric.basis k) (O (S4StereographicMetric.basis i))]
      exact mul_comm _ _
    _ = inner ℝ (O (S4StereographicMetric.basis i)) (O (S4StereographicMetric.basis j)) := by
      rw [← inner_sum, basis_rotation]
    _ = (1 : Mat4) i j := by
      rw [O.inner_map_map, ← hb i, ← hb j, b.inner_eq_ite, Matrix.one_apply]

private theorem pullGram_det (O : E4 ≃ₗᵢ[ℝ] E4) (A : Mat4) : (pullGram O A).det = A.det := by
  let M : Mat4 := rotationEntry O
  have hM : Mᵀ * M = 1 := rotation_transpose_mul O
  have hDet : M.det * M.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det hM
  change (M * A * Mᵀ).det = A.det
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  calc
    M.det * A.det * M.det = (M.det * M.det) * A.det := by ring
    _ = A.det := by rw [hDet, one_mul]

private theorem pullGram_inverse (O : E4 ≃ₗᵢ[ℝ] E4) (A : Mat4) (hA : IsUnit A.det) :
    (pullGram O A)⁻¹ = pullGram O (A⁻¹) := by
  let M : Mat4 := rotationEntry O
  have hM : Mᵀ * M = 1 := rotation_transpose_mul O
  apply Matrix.inv_eq_right_inv
  change (M * A * Mᵀ) * (M * A⁻¹ * Mᵀ) = 1
  calc
    _ = M * (A * ((Mᵀ * M) * (A⁻¹ * Mᵀ))) := by simp only [Matrix.mul_assoc]
    _ = M * Mᵀ := by
      rw [hM, one_mul, ← Matrix.mul_assoc A A⁻¹ Mᵀ, Matrix.mul_nonsing_inv A hA, one_mul]
    _ = 1 := by
      have hInv : M⁻¹ = Mᵀ := Matrix.inv_eq_left_inv hM
      rw [← hInv]
      exact Matrix.mul_nonsing_inv M (Matrix.isUnit_det_of_left_inverse hM)

private theorem pullGram_entry (O : E4 ≃ₗᵢ[ℝ] E4) (A : Mat4) (i j : Fin 4) :
    pullGram O A i j = ∑ a : Fin 4, ∑ b : Fin 4,
      rotationEntry O i a * A a b * rotationEntry O j b := by
  simp only [pullGram, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

private theorem rotated_closed_ball (O : E4 ≃ₗᵢ[ℝ] E4) {x : E4}
    (hx : x ∈ ClosedBall) : O x ∈ ClosedBall := by
  simpa only [ClosedBall, Metric.mem_closedBall, dist_zero_right, O.norm_map] using hx

private theorem norm_dilation_le (r : ℝ) (hr : 0 ≤ r) {x : E4} (hx : x ∈ ClosedBall) :
    ‖r • x‖ ≤ r := by
  have hNorm : ‖x‖ ≤ 1 := by simpa only [ClosedBall, Metric.mem_closedBall, dist_zero_right] using hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hNorm hr

private theorem dilated_derivative (f : E4 → ℝ) (hf : ContDiff ℝ ∞ f) (r : ℝ) (x v : E4) :
    fderiv ℝ (fun y : E4 => f (r • y)) x v = r * fderiv ℝ f (r • x) v := by
  have hScale : HasFDerivAt (fun y : E4 => r • y) (r • ContinuousLinearMap.id ℝ E4) x :=
    (hasFDerivAt_id x).const_smul r
  have hComp := (((hf.differentiable (by simp) (r • x)).hasFDerivAt).comp x hScale).fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] using
      congrArg (fun D : E4 →L[ℝ] ℝ => D v) hComp

private theorem common_derivative_bound (G : MetricField)
    (hG : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
      |fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)| ≤ M := by
  let D (x : E4) (i j k : Fin 4) : ℝ :=
    fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)
  have hD : Continuous D := continuous_pi fun i => continuous_pi fun j => continuous_pi fun k =>
    ((hG i j).continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn hD.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx i j k
  have h : ‖D x i j k‖ ≤ max M 1 := (norm_le_pi_norm (D x i j) k).trans ((norm_le_pi_norm (D x i) j).trans
    ((norm_le_pi_norm (D x) i).trans ((hM x hx).trans (le_max_left _ _))))
  simpa only [D, Real.norm_eq_abs] using h

private theorem same_deck_coefficient_rows
    (g G : MetricField) (ρ : E4 → ℝ) (O : E4 ≃ₗᵢ[ℝ] E4)
    (hPos : ∀ x ∈ ClosedBall, (g x).PosDef)
    (hCoeff : ∀ x ∈ ClosedBall, 0 < ρ x ∧ ρ x = Real.sqrt (g x).det ∧ G x = ρ x • (g x)⁻¹)
    {x : E4} (hx : x ∈ ClosedBall) (hDeck : g (O x) = pullGram O (g x)) :
    ρ (O x) = ρ x ∧ (g (O x))⁻¹ = pullGram O ((g x)⁻¹) ∧ G (O x) = pullGram O (G x) := by
  have hx' := rotated_closed_ball O hx
  have hDensity : ρ (O x) = ρ x := by
    rw [(hCoeff _ hx').2.1, (hCoeff _ hx).2.1, hDeck, pullGram_det]
  have hInv : (g (O x))⁻¹ = pullGram O ((g x)⁻¹) := by
    rw [hDeck]
    exact pullGram_inverse O (g x) (isUnit_iff_ne_zero.mpr (hPos _ hx).det_pos.ne')
  refine ⟨hDensity, hInv, ?_⟩
  rw [(hCoeff _ hx').2.2, (hCoeff _ hx).2.2, hDensity, hInv]
  simp only [pullGram, Matrix.mul_smul, Matrix.smul_mul]

theorem the_same_normalized_deck_metric_supplies_its_actual_small_dilations :
    ExpectedActualNormalizedDeckMetricSuppliesItsSmallDilations.{u} := by
  intro Γ rot g G ρ n hg hPos hg₀ hRows hDeck κ hκ η₀ hη₀ η₁ hη₁
  obtain ⟨hρ, hG, hCoeff, _⟩ := hRows
  have h₀ : (0 : E4) ∈ ClosedBall := Metric.mem_closedBall_self zero_le_one
  have hρ₀ : ρ 0 = 1 := by
    rw [(hCoeff _ h₀).2.1, hg₀, Matrix.det_one, Real.sqrt_one]
  have hG₀ : G 0 = 1 := by
    rw [(hCoeff _ h₀).2.2, hρ₀, hg₀, inv_one, one_smul]
  have hContG : Continuous g := continuous_matrix fun i j => (hg i j).continuous
  have hScalarInv : ContinuousAt (Ring.inverse : ℝ → ℝ) (g 0).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hPos _ h₀).det_pos.ne'
  have hInv : ContinuousAt (fun x : E4 => (g x)⁻¹) 0 :=
    (continuousAt_matrix_inv (g 0) hScalarInv).comp hContG.continuousAt
  have hNearInv : ∀ᶠ x : E4 in 𝓝 0, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| < (1 / 128 : ℝ) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have h : ContinuousAt (fun x : E4 => ((g x)⁻¹) i j) 0 :=
      (continuous_id.matrix_elem i j).continuousAt.comp hInv
    simpa only [Real.dist_eq, hg₀, inv_one, Matrix.sub_apply] using
      Metric.tendsto_nhds.mp h (1 / 128 : ℝ) (by norm_num)
  have hNearG : ∀ᶠ x : E4 in 𝓝 0, ∀ i j : Fin 4, |(G x - 1) i j| < min κ η₀ := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have h : ContinuousAt (fun x : E4 => G x i j) 0 := (hG i j).continuous.continuousAt
    simpa only [Real.dist_eq, hG₀, Matrix.sub_apply] using
      Metric.tendsto_nhds.mp h (min κ η₀) (lt_min hκ hη₀)
  obtain ⟨δ, hδ, hNear⟩ := Metric.mem_nhds_iff.1 (hNearInv.and hNearG)
  obtain ⟨M, hM, hDerivative⟩ := common_derivative_bound G hG
  let s := min 1 (min (δ / 2) (min κ η₁ / M))
  have hs₀ : 0 < s := lt_min zero_lt_one (lt_min (half_pos hδ) (div_pos (lt_min hκ hη₁) hM))
  have hs₁ : s ≤ 1 := min_le_left _ _
  have hsNear : s ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hsDerivative : s ≤ min κ η₁ / M := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨s, ⟨hs₀, hs₁⟩, ?_⟩
  intro r hr
  have hr₀ : 0 ≤ r := hr.1
  have hr₁ : r ≤ 1 := hr.2.trans hs₁
  have hClosed {x : E4} (hx : x ∈ ClosedBall) : r • x ∈ ClosedBall := by
    simpa only [ClosedBall, Metric.mem_closedBall, dist_zero_right] using
      (norm_dilation_le r hr₀ hx).trans hr₁
  have hSmall {x : E4} (hx : x ∈ ClosedBall) : r • x ∈ Metric.ball (0 : E4) δ := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      ((norm_dilation_le r hr₀ hx).trans (hr.2.trans hsNear)).trans_lt (half_lt_self hδ)
  have hrDerivative : r * M ≤ min κ η₁ := (le_div_iff₀ hM).1 (hr.2.trans hsDerivative)
  refine ⟨fun i j => (hg i j).comp (contDiff_id.const_smul r), fun x hx => hPos _ (hClosed hx), ?_,
    fun x hx i j => ((hNear (hSmall hx)).1 i j).le,
    fun x hx i j => ((hNear (hSmall hx)).2 i j).le, ?_, ?_⟩
  · exact ⟨hρ.comp (contDiff_id.const_smul r), fun i j => (hG i j).comp (contDiff_id.const_smul r),
      fun x hx => hCoeff _ (hClosed hx), fun _ => rfl⟩
  · intro x hx i j k
    change |fderiv ℝ (fun y : E4 => G (r • y) i j) x (S4StereographicMetric.basis k)| ≤ min κ η₁
    rw [dilated_derivative _ (hG i j), abs_mul, abs_of_nonneg hr₀]
    exact (mul_le_mul_of_nonneg_left (hDerivative _ (hClosed hx) i j k) hr₀).trans hrDerivative
  · intro γ x hx
    have h := same_deck_coefficient_rows g G ρ (rot γ) hPos hCoeff
      (hClosed hx) (hDeck γ (r • x) (hClosed hx))
    change ρ (r • rot γ x) = ρ (r • x) ∧
      (g (r • rot γ x))⁻¹ = pullGram (rot γ) ((g (r • x))⁻¹) ∧
      ∀ i j : Fin 4, G (r • rot γ x) i j = ∑ a : Fin 4, ∑ b : Fin 4,
        rotationEntry (rot γ) i a * G (r • x) a b * rotationEntry (rot γ) j b
    rw [← (rot γ).map_smul]
    refine ⟨h.1, h.2.1, fun i j => ?_⟩
    rw [h.2.2]
    exact pullGram_entry (rot γ) (G (r • x)) i j


end KnotHolonomy.ProofExecution20261113.OriginalNormalizedDeckMetricSuppliesItsActualSmallDilation
