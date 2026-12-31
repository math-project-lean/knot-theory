import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricSuppliesItsActualDensityAndConormalBounds
noncomputable section
open Set Filter Function MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricDilationMakesItsActualCoefficientDefectSmall

private abbrev E4 := S4StereographicMetric.E4
private abbrev C := Metric.closedBall (0 : E4) 1
private abbrev b := S4StereographicMetric.basis

private theorem dilation_derivative (f : E4 → ℝ) (hf : ContDiff ℝ ∞ f)
    (r : ℝ) (x v : E4) :
    fderiv ℝ (fun y : E4 => f (r • y)) x v = r * fderiv ℝ f (r • x) v := by
  have hScale : HasFDerivAt (fun y : E4 => r • y) (r • ContinuousLinearMap.id ℝ E4) x :=
    (hasFDerivAt_id x).const_smul r
  have hComp := (((hf.differentiable (by simp) (r • x)).hasFDerivAt).comp x hScale).fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] using
      congrArg (fun D : E4 →L[ℝ] ℝ => D v) hComp

theorem the_same_unit_ball_metric_dilation_makes_its_actual_coefficient_defect_small :
  let E4 := S4StereographicMetric.E4
  let C := Metric.closedBall (0 : E4) 1
  let b := S4StereographicMetric.basis
  ∀ (g : E4 → Matrix (Fin 4) (Fin 4) ℝ),
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
    (∀ x ∈ C, (g x).PosDef) → g 0 = 1 →
    ∃ (ρ : E4 → ℝ) (G : E4 → Matrix (Fin 4) (Fin 4) ℝ),
      ContDiff ℝ ∞ ρ ∧ (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) ∧
      (∀ x ∈ C, ρ x = Real.sqrt (g x).det ∧ 0 < ρ x ∧ G x = ρ x • (g x)⁻¹) ∧
      G 0 = 1 ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
          ∀ r : ℝ, 0 < r → r ≤ r₀ →
            let gᵣ := fun x : E4 => g (r • x)
            let ρᵣ := fun x : E4 => ρ (r • x)
            let Gᵣ := fun x : E4 => G (r • x)
            (∀ x ∈ C, (gᵣ x).PosDef ∧ ρᵣ x = Real.sqrt (gᵣ x).det ∧ Gᵣ x = ρᵣ x • (gᵣ x)⁻¹) ∧
            ∀ x ∈ C, ∀ i j : Fin 4,
              |Gᵣ x i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ ε ∧
              ∀ k : Fin 4,
                fderiv ℝ (fun y => Gᵣ y i j) x (b k) =
                  r * fderiv ℝ (fun y => G y i j) (r • x) (b k) ∧
                |fderiv ℝ (fun y => Gᵣ y i j) x (b k)| ≤ ε := by
  dsimp only
  intro g hg hSPD hOrigin
  obtain ⟨ρ, _, G, _, mρ, _, _, _, _, _, _, m₁, hρ, _, hG, hBounds,
    hMetric, _, _, _, _, hDerivative⟩ :=
    OriginalUnitBallMetricSuppliesItsActualDensityAndConormalBounds.the_same_unit_ball_metric_supplies_its_actual_density_and_conormal_bounds
      g hg hSPD
  have hZero : (0 : E4) ∈ C := Metric.mem_closedBall_self (by norm_num)
  have hρZero : ρ 0 = 1 := by
    rw [(hMetric 0 hZero).1, hOrigin, Matrix.det_one, Real.sqrt_one]
  have hGZero : G 0 = 1 := by
    rw [(hMetric 0 hZero).2.1, hρZero, hOrigin, inv_one, one_smul]
  refine ⟨ρ, G, hρ, hG, fun x hx => ?_, hGZero, ?_⟩
  · exact ⟨(hMetric x hx).1, lt_of_lt_of_le hBounds.1 (hMetric x hx).2.2.1, (hMetric x hx).2.1⟩
  · intro ε hε
    have hNear (i j : Fin 4) : ∀ᶠ x : E4 in 𝓝 0,
        |G x i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| < ε := by
      have hCont : Tendsto (fun x : E4 => G x i j) (𝓝 0) (𝓝 (G 0 i j)) :=
        (hG i j).continuous.continuousAt
      simpa only [Real.dist_eq, hGZero] using Metric.tendsto_nhds.mp hCont ε hε
    have hNearAll : ∀ᶠ x : E4 in 𝓝 0, ∀ i j : Fin 4,
        |G x i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| < ε :=
      eventually_all.2 fun i => eventually_all.2 fun j => hNear i j
    obtain ⟨δ, hδ, hSmall⟩ := Metric.mem_nhds_iff.1 hNearAll
    have hm₁ : 0 ≤ m₁ := hBounds.2.2.2.2.2.2.2
    have hmPos : 0 < m₁ + 1 := by positivity
    let r₀ := min 1 (min (δ / 2) (ε / (m₁ + 1)))
    have hr₀ : 0 < r₀ := lt_min (by norm_num) (lt_min (by positivity) (div_pos hε hmPos))
    have hr₀One : r₀ ≤ 1 := min_le_left _ _
    have hr₀Near : r₀ ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr₀Grad : r₀ ≤ ε / (m₁ + 1) := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨r₀, hr₀, hr₀One, ?_⟩
    intro r hr hrL
    have hDilationNorm {x : E4} (hx : x ∈ C) : ‖r • x‖ ≤ r := by
      have hxN : ‖x‖ ≤ 1 := by
        simpa only [C, Metric.mem_closedBall, dist_zero_right] using hx
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hxN hr.le
    have hInC {x : E4} (hx : x ∈ C) : r • x ∈ C := by
      simpa only [C, Metric.mem_closedBall, dist_zero_right] using
        (hDilationNorm hx).trans (hrL.trans hr₀One)
    have hrGrad : r * (m₁ + 1) ≤ ε := (le_div_iff₀ hmPos).1 (hrL.trans hr₀Grad)
    refine ⟨fun x hx => ⟨hSPD _ (hInC hx), (hMetric _ (hInC hx)).1, (hMetric _ (hInC hx)).2.1⟩, ?_⟩
    intro x hx i j
    have hxSmall : r • x ∈ Metric.ball (0 : E4) δ := by
      have hHalf : δ / 2 < δ := by linarith
      simpa only [Metric.mem_ball, dist_zero_right] using
        ((hDilationNorm hx).trans (hrL.trans hr₀Near)).trans_lt hHalf
    have hValue := (hSmall hxSmall i j).le
    refine ⟨hValue, ?_⟩
    intro k
    have hChain := dilation_derivative (fun y : E4 => G y i j) (hG i j) r x (b k)
    refine ⟨hChain, ?_⟩
    change |fderiv ℝ (fun y : E4 => G (r • y) i j) x (b k)| ≤ ε
    rw [hChain, abs_mul, abs_of_pos hr]
    calc
      _ ≤ r * m₁ := mul_le_mul_of_nonneg_left (hDerivative _ (hInC hx) i j k) hr.le
      _ ≤ r * (m₁ + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hr.le
      _ ≤ ε := hrGrad

#print axioms the_same_unit_ball_metric_dilation_makes_its_actual_coefficient_defect_small

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricDilationMakesItsActualCoefficientDefectSmall
