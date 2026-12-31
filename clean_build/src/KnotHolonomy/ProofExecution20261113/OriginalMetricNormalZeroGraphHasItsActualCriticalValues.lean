import KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate
import KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualCriticalValues

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate
  (E4 V Ball ClosedBall Sphere μ σ L BoundaryLp Jet MetricField weakJet agrees graphRead
    graphDiv graphCurl metricDelta)

def ExpectedActualUnitBallCriticalValueOnSameFirstJet : Prop :=
  ∀ (p q : ℝ≥0∞), (p = 2 ∧ q = 4) ∨ (p = 3 ∧ q = 12) →
    ∀ [Fact (1 ≤ p)] [Fact (1 ≤ q)],
      ∃ C : ℝ, 0 < C ∧ ∀ (u : Lp V p μ) (J : Fin 4 → Lp V p μ),
        (∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ball →
          ∀ i : Fin 4, (∫ x : E4, ψ x • J i x ∂μ) =
            -(∫ x : E4, fderiv ℝ ψ x (S4StereographicMetric.basis i) • u x ∂μ)) →
        ∃ v : Lp V q μ, ((fun x : E4 => v x) =ᵐ[μ] fun x => u x) ∧
          ‖v‖ ≤ C * (‖u‖ + ∑ i : Fin 4, ‖J i‖)

def ExpectedSameActualMetricNormalZeroP2WithCriticalValues : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∃ (X : Submodule ℝ Jet) (tr : X →L[ℝ] BoundaryLp),
    (X : Set Jet) = {a | weakJet a} ∧ IsClosed (X : Set Jet) ∧ CompleteSpace X ∧
    (∀ a b : X, a.val.1 = b.val.1 → a = b) ∧
    (∀ (a : X) (F : E4 → V), ContDiff ℝ ∞ F → HasCompactSupport F → agrees a.val F →
      (fun θ : Sphere => tr a θ) =ᵐ[σ] fun θ => F (θ : E4)) ∧
    (∀ a : X, ∃ (F : ℕ → E4 → V) (v : ℕ → X),
      (∀ m, ContDiff ℝ ∞ (F m) ∧ HasCompactSupport (F m) ∧ agrees (v m).val (F m)) ∧
        Tendsto v atTop (nhds a)) ∧
    ∃ A C₄ : ℝ, 0 < A ∧ 0 < C₄ ∧ ∀ g : MetricField,
      (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → (∀ x ∈ ClosedBall, (g x).PosDef) →
      ∃ (ρ : E4 → ℝ) (β : Sphere → ℝ) (G : MetricField) (n : Sphere → Fin 4 → ℝ)
        (P : (Fin 4 → X) →L[ℝ] (Fin 4 → X)),
        ContDiff ℝ ∞ ρ ∧ Measurable β ∧ (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) ∧
        (∀ x ∈ ClosedBall, 0 < ρ x ∧ ρ x = Real.sqrt (g x).det ∧ G x = ρ x • (g x)⁻¹) ∧
        (∀ θ : Sphere,
          let x : E4 := θ
          let u := fun i : Fin 4 => x i
          let t := Real.sqrt (dotProduct u (((g x)⁻¹).mulVec u))
          0 < β θ ∧ β θ = ρ x * t ∧ n θ = t⁻¹ • ((g x)⁻¹).mulVec u ∧
          ∀ j : Fin 4, ∑ i : Fin 4, u i * G x i j = β θ * n θ j) ∧
        (∀ a : Fin 4 → X, ∀ i : Fin 4,
          ((fun x : E4 => (P a i).val.1 x) =ᵐ[μ] fun x =>
            ∑ j : Fin 4, G x i j • (a j).val.1 x) ∧
          (∀ k : Fin 4, (fun x : E4 => (P a i).val.2 k x) =ᵐ[μ] fun x =>
            ∑ j : Fin 4, (fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k) • (a j).val.1 x +
              G x i j • (a j).val.2 k x)) ∧
          ((fun θ : Sphere => tr (P a i) θ) =ᵐ[σ] fun θ =>
            ∑ j : Fin 4, G (θ : E4) i j • tr (a j) θ)) ∧
        (∀ a : Fin 4 → X,
          let an := fun θ : Sphere => ∑ j : Fin 4, n θ j • tr (a j) θ
          let en := fun θ : Sphere => ∑ i : Fin 4, (θ : E4) i • tr (P a i) θ
          (en =ᵐ[σ] 0 ↔ an =ᵐ[σ] 0)) ∧
        ∀ (η₀ η₁ : ℝ), 0 ≤ η₀ → 0 ≤ η₁ → 49 * A * (η₀ + η₁) ≤ 1 / 2 →
          (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ η₀) →
          (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
            |fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)| ≤ η₁) →
          ∀ a : Fin 4 → X,
            (fun θ : Sphere => ∑ j : Fin 4, n θ j • tr (a j) θ) =ᵐ[σ] (0 : Sphere → V) →
            let u := graphRead a
            let c := graphRead (P a)
            ∃ δ : L,
              ((fun x : E4 => δ x) =ᵐ[μ] metricDelta ρ G u) ∧
              ((fun x : E4 => -(graphDiv c) x) =ᵐ[μ] fun x => ρ x • δ x) ∧
              ‖u‖ ≤ 48 * (‖graphDiv c‖ + ‖graphCurl u‖) ∧
              (∀ M : ℝ, 0 ≤ M → (∀ x ∈ ClosedBall, |ρ x| ≤ M) →
                ‖u‖ ≤ 48 * (M * ‖δ‖ + ‖graphCurl u‖)) ∧
              ∃ v : Fin 4 → Lp V 4 μ,
                (∀ i : Fin 4, (fun x : E4 => v i x) =ᵐ[μ] fun x => (u i).1 x) ∧
                ‖v‖ ≤ C₄ * ‖u‖ ∧
                ∀ M : ℝ, 0 ≤ M → (∀ x ∈ ClosedBall, |ρ x| ≤ M) →
                  ‖u‖ + ‖v‖ ≤ (48 * (1 + C₄)) * (M * ‖δ‖ + ‖graphCurl u‖)


private def criticalAt (p q : ℝ≥0∞) : Prop :=
  ∀ [Fact (1 ≤ p)] [Fact (1 ≤ q)],
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Lp V p μ) (J : Fin 4 → Lp V p μ),
      (∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ball →
        ∀ i : Fin 4, (∫ x : E4, ψ x • J i x ∂μ) =
          -(∫ x : E4, fderiv ℝ ψ x (S4StereographicMetric.basis i) • u x ∂μ)) →
      ∃ v : Lp V q μ, ((fun x : E4 => v x) =ᵐ[μ] fun x => u x) ∧
        ‖v‖ ≤ C * (‖u‖ + ∑ i : Fin 4, ‖J i‖)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem criticalAt_real (r : ℝ) (hr₂ : 2 ≤ r) (hr₄ : r < 4) :
    criticalAt (ENNReal.ofReal r) (ENNReal.ofReal (4 * r / (4 - r))) := by
  intro _ _
  obtain ⟨C, hC, hEstimate⟩ :=
    OriginalCompactAdjointSobolevCoulombProduct.original_unit_ball_weak_adjoint_first_jets_have_smooth_density_and_critical_bound
      r hr₂ hr₄
  refine ⟨C, hC, ?_⟩
  intro u J hWeak
  obtain ⟨hLp, hNorm, _⟩ := hEstimate u J hWeak
  refine ⟨hLp.toLp _, hLp.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp]
  exact hNorm

theorem the_same_unit_ball_weak_first_jet_has_its_actual_critical_value :
    ExpectedActualUnitBallCriticalValueOnSameFirstJet := by
  intro p q hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h := @criticalAt_real 2 (by norm_num) (by norm_num)
    have h₂ : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have h₄ : ENNReal.ofReal (4 * (2 : ℝ) / (4 - 2)) = 4 := by norm_num
    rw [h₂, h₄] at h
    exact @h
  · have h := @criticalAt_real 3 (by norm_num) (by norm_num)
    have h₃ : ENNReal.ofReal (3 : ℝ) = 3 := by norm_num
    have h₁₂ : ENNReal.ofReal (4 * (3 : ℝ) / (4 - 3)) = 12 := by norm_num
    rw [h₃, h₁₂] at h
    exact @h

set_option backward.isDefEq.respectTransparency false in
private theorem value_and_slopes_le_field_bound (u : Fin 4 → Jet) (i : Fin 4) :
    ‖(u i).1‖ + (∑ k : Fin 4, ‖(u i).2 k‖) ≤ 5 * ‖u‖ := by
  have hCoord : ‖u i‖ ≤ ‖u‖ := norm_le_pi_norm u i
  have hValue : ‖(u i).1‖ ≤ ‖u‖ :=
    (le_max_left ‖(u i).1‖ ‖(u i).2‖).trans hCoord
  have hSlope (k : Fin 4) : ‖(u i).2 k‖ ≤ ‖u‖ :=
    (norm_le_pi_norm (u i).2 k).trans ((le_max_right ‖(u i).1‖ ‖(u i).2‖).trans hCoord)
  calc
    _ ≤ ‖u‖ + ∑ _ : Fin 4, ‖u‖ := add_le_add hValue (Finset.sum_le_sum fun k _ => hSlope k)
    _ = _ := by
      norm_num [Finset.sum_const, nsmul_eq_mul]
      ring

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_actual_curved_normal_zero_p2_graph_has_its_critical_values :
    ExpectedSameActualMetricNormalZeroP2WithCriticalValues := by
  dsimp only [ExpectedSameActualMetricNormalZeroP2WithCriticalValues]
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨X, tr, hX, hClosed, hComplete, hInject, hTrace, hSmooth, A, hA, hMetric⟩ :=
    OriginalMetricNormalZeroGraphHasItsActualP2Estimate.the_same_actual_curved_normal_zero_graph_has_its_p2_bound
  obtain ⟨C, hC, hCritical⟩ :=
    the_same_unit_ball_weak_first_jet_has_its_actual_critical_value 2 4 (Or.inl ⟨rfl, rfl⟩)
  let C₄ : ℝ := 5 * C
  have hC₄ : 0 < C₄ := mul_pos (by norm_num) hC
  refine ⟨X, tr, hX, hClosed, hComplete, hInject, hTrace, hSmooth, A, C₄, hA, hC₄, ?_⟩
  intro g hg hPos
  obtain ⟨ρ, β, G, n, P, hρ, hβ, hG, hBulk, hNormal, hRows, hZero, hBound⟩ := hMetric g hg hPos
  refine ⟨ρ, β, G, n, P, hρ, hβ, hG, hBulk, hNormal, hRows, hZero, ?_⟩
  intro η₀ η₁ hη₀ hη₁ hSmall hG₀ hG₁ a ha
  let u := graphRead a
  obtain ⟨δ, hRead, hSign, hNorm, hDensityNorm⟩ :=
    hBound η₀ η₁ hη₀ hη₁ hSmall hG₀ hG₁ a ha
  refine ⟨δ, hRead, hSign, hNorm, hDensityNorm, ?_⟩
  have hWeak (i : Fin 4) : weakJet (u i) := by
    have h : (a i).val ∈ (X : Set Jet) := (a i).property
    rw [hX] at h
    exact h
  choose v hValue hV using fun i => hCritical (u i).1 (u i).2 (hWeak i)
  have hVnorm : ‖v‖ ≤ C₄ * ‖u‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC₄.le (norm_nonneg u))).2
    intro i
    calc
      ‖v i‖ ≤ C * (‖(u i).1‖ + ∑ k : Fin 4, ‖(u i).2 k‖) := hV i
      _ ≤ C * (5 * ‖u‖) := mul_le_mul_of_nonneg_left (value_and_slopes_le_field_bound u i) hC.le
      _ = C₄ * ‖u‖ := by dsimp [C₄]; ring
  refine ⟨v, hValue, hVnorm, ?_⟩
  intro M hM hDensity
  have hBase : ‖u‖ ≤ 48 * (M * ‖δ‖ + ‖graphCurl u‖) := hDensityNorm M hM hDensity
  calc
    ‖u‖ + ‖v‖ ≤ ‖u‖ + C₄ * ‖u‖ := add_le_add le_rfl hVnorm
    _ = (1 + C₄) * ‖u‖ := by ring
    _ ≤ (1 + C₄) * (48 * (M * ‖δ‖ + ‖graphCurl u‖)) :=
      mul_le_mul_of_nonneg_left hBase (by positivity)
    _ = _ := by ring

#print axioms the_same_unit_ball_weak_first_jet_has_its_actual_critical_value
#print axioms the_same_actual_curved_normal_zero_p2_graph_has_its_critical_values

end KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualCriticalValues
