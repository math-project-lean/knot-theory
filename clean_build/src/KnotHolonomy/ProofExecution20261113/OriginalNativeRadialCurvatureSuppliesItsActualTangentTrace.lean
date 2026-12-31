import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms
import KnotHolonomy.Dots.Development.SphereIntegration.NativeMeasure

noncomputable section

open Set MeasureTheory Matrix
open scoped ENNReal BigOperators InnerProductSpace ContDiff
open KnotHolonomy.Unknotting.KnotType

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeRadialCurvatureSuppliesItsActualTangentTrace

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

local instance : MeasurableSpace V := borel V

def ExpectedWholeB2726 : Prop :=
  ∀ (center : E4) (g : MetricField)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V),
    let F := fun (x : E4) i j =>
      curvatureRow (fun k => A k x) (fun k l => J k l x) i j
    let basis := S4StereographicMetric.basis
    let proj := fun (p : S3) (i : Fin 4) =>
      basis i - ⟪basis i, (p : E4)⟫_ℝ • (p : E4)
    let evalF := fun (x u v : E4) =>
      ∑ i : Fin 4, ∑ j : Fin 4, (u i * v j) • F x i j
    let normalised := fun (r : ℝ) (p : S3) =>
      coordinateTwoSquare (fun i j =>
        evalF (center + r • (p : E4)) (proj p i) (proj p j))
    let trace := fun (r : ℝ) (p : S3) =>
      coordinateTwoSquare (fun i j =>
        evalF (center + r • (p : E4)) (r • proj p i) (r • proj p j))
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
    (∀ x ∈ Metric.closedBall center 1, (g x).PosDef) → g center = 1 →
    (∀ i j, Measurable (fun x => F x i j)) →
    (∀ p i, ⟪proj p i, (p : E4)⟫_ℝ = 0 ∧ ‖proj p i‖ ≤ 1) ∧
    (∀ r p, trace r p = r ^ 4 * normalised r p) ∧
    Measurable (fun z : ℝ × S3 => ENNReal.ofReal (trace z.1 z.2)) ∧
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ p : S3,
        0 ≤ trace r p ∧
        trace r p ≤ 64 * r ^ 4 * nativeObservedEnergyDensity g A J (center + r • (p : E4)) ∧
        ENNReal.ofReal (trace r p) ≤
          (64 : ℝ≥0∞) * ENNReal.ofReal (r ^ 4) *
            ENNReal.ofReal (nativeObservedEnergyDensity g A J (center + r • (p : E4)))


open OriginalUnitBallDilationPreservesItsActualFormFiberNorms
  (metricTwoSquare the_same_normalized_dilation_keeps_its_actual_form_fiber_comparisons)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000

local instance : BorelSpace V := ⟨rfl⟩

private def sphereProjection (p : S3) (i : Fin 4) : E4 :=
  S4StereographicMetric.basis i - ⟪S4StereographicMetric.basis i, (p : E4)⟫_ℝ • (p : E4)

private def evaluateCurvature (F : Fin 4 → Fin 4 → V) (u v : E4) : V :=
  ∑ i : Fin 4, ∑ j : Fin 4, (u i * v j) • F i j

private theorem sphere_point_norm (p : S3) : ‖(p : E4)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using p.property

private theorem projection_tangent_and_norm (p : S3) (i : Fin 4) :
    ⟪sphereProjection p i, (p : E4)⟫_ℝ = 0 ∧ ‖sphereProjection p i‖ ≤ 1 := by
  have hp := sphere_point_norm p
  have hb : ‖S4StereographicMetric.basis i‖ = 1 := by
    change ‖(PiLp.single 2 i (1 : ℝ) : E4)‖ = 1
    rw [PiLp.norm_single, norm_one]
  constructor
  · rw [sphereProjection, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp]
    ring
  · have hsq : ‖sphereProjection p i‖ ^ 2 =
        1 - ⟪S4StereographicMetric.basis i, (p : E4)⟫_ℝ ^ 2 := by
      rw [sphereProjection, norm_sub_sq_real, real_inner_smul_right, norm_smul,
        hb, hp, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      (by nlinarith only [hsq, sq_nonneg ⟪S4StereographicMetric.basis i, (p : E4)⟫_ℝ])

private theorem evaluateCurvature_scale (F : Fin 4 → Fin 4 → V) (r : ℝ) (u v : E4) :
    evaluateCurvature F (r • u) (r • v) = r ^ 2 • evaluateCurvature F u v := by
  unfold evaluateCurvature
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  ring

private theorem trace_scale (F : Fin 4 → Fin 4 → V) (r : ℝ) (p : S3) :
    coordinateTwoSquare (fun i j => evaluateCurvature F (r • sphereProjection p i)
      (r • sphereProjection p j)) =
      r ^ 4 * coordinateTwoSquare (fun i j => evaluateCurvature F (sphereProjection p i)
        (sphereProjection p j)) := by
  have hRow (i j : Fin 4) :
      ‖evaluateCurvature F (r • sphereProjection p i) (r • sphereProjection p j)‖ ^ 2 =
        r ^ 4 * ‖evaluateCurvature F (sphereProjection p i) (sphereProjection p j)‖ ^ 2 := by
    rw [evaluateCurvature_scale, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  unfold coordinateTwoSquare
  simp_rw [hRow, ← Finset.mul_sum]
  ring

private theorem coordinate_two_nonneg (F : Fin 4 → Fin 4 → V) : 0 ≤ coordinateTwoSquare F := by
  unfold coordinateTwoSquare
  positivity

private theorem evaluateCurvature_norm_sq_le (F : Fin 4 → Fin 4 → V)
    (u v : E4) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖evaluateCurvature F u v‖ ^ 2 ≤ ∑ i : Fin 4, ∑ j : Fin 4, ‖F i j‖ ^ 2 := by
  let a (ij : Fin 4 × Fin 4) : ℝ := |u ij.1| * |v ij.2|
  let b (ij : Fin 4 × Fin 4) : ℝ := ‖F ij.1 ij.2‖
  have hTriangle : ‖evaluateCurvature F u v‖ ≤ ∑ ij, a ij * b ij := by
    rw [Fintype.sum_prod_type]
    unfold evaluateCurvature
    calc
      _ ≤ ∑ i : Fin 4, ‖∑ j : Fin 4, (u i * v j) • F i j‖ := norm_sum_le _ _
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        simpa only [a, b, norm_smul, Real.norm_eq_abs, abs_mul] using
          norm_sum_le Finset.univ (fun j : Fin 4 => (u i * v j) • F i j)
  have hWeights : (∑ ij, a ij ^ 2) = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    calc
      _ = ∑ i : Fin 4, |u i| ^ 2 * ∑ j : Fin 4, |v j| ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp only [a, mul_pow, Finset.mul_sum]
      _ = (∑ i : Fin 4, |u i| ^ 2) * ∑ j : Fin 4, |v j| ^ 2 := by rw [Finset.sum_mul]
      _ = _ := by simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs]
  have hUnit (w : E4) (hw : ‖w‖ ≤ 1) : ‖w‖ ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg w) hw 2
  have hWeightBound : (∑ ij, a ij ^ 2) ≤ 1 := by
    rw [hWeights]
    calc
      ‖u‖ ^ 2 * ‖v‖ ^ 2 ≤ 1 * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hUnit u hu) (sq_nonneg _)
      _ ≤ 1 := by simpa only [one_mul] using hUnit v hv
  calc
    _ ≤ (∑ ij, a ij * b ij) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTriangle 2
    _ ≤ (∑ ij, a ij ^ 2) * ∑ ij, b ij ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    _ ≤ 1 * ∑ ij, b ij ^ 2 := mul_le_mul_of_nonneg_right hWeightBound (by positivity)
    _ = _ := by simp only [one_mul, Fintype.sum_prod_type, b]

private theorem projected_coordinate_bound (F : Fin 4 → Fin 4 → V) (p : S3) :
    coordinateTwoSquare (fun i j => evaluateCurvature F (sphereProjection p i)
      (sphereProjection p j)) ≤ 16 * coordinateTwoSquare F := by
  have hEach (i j : Fin 4) : ‖evaluateCurvature F (sphereProjection p i)
      (sphereProjection p j)‖ ^ 2 ≤ ∑ k : Fin 4, ∑ l : Fin 4, ‖F k l‖ ^ 2 :=
    evaluateCurvature_norm_sq_le F _ _ (projection_tangent_and_norm p i).2
      (projection_tangent_and_norm p j).2
  unfold coordinateTwoSquare
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ _ : Fin 4, ∑ _ : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, ‖F k l‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => hEach i j) (by norm_num)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

private theorem continuous_sphereProjection (i : Fin 4) : Continuous (fun p : S3 => sphereProjection p i) := by
  have hInner : Continuous (fun p : S3 => ⟪S4StereographicMetric.basis i, (p : E4)⟫_ℝ) :=
    continuous_const.inner continuous_subtype_val
  exact continuous_const.sub (hInner.smul continuous_subtype_val)

private theorem measurable_radial_trace (center : E4) (F : E4 → Fin 4 → Fin 4 → V)
    (hF : ∀ i j, Measurable (fun x => F x i j)) :
    Measurable (fun z : ℝ × S3 => ENNReal.ofReal (coordinateTwoSquare (fun i j =>
      evaluateCurvature (F (center + z.1 • (z.2 : E4)))
        (z.1 • sphereProjection z.2 i) (z.1 • sphereProjection z.2 j)))) := by
  have hPoint : Continuous (fun z : ℝ × S3 => center + z.1 • (z.2 : E4)) :=
    continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
  have hVec (i : Fin 4) : Continuous (fun z : ℝ × S3 => z.1 • sphereProjection z.2 i) :=
    continuous_fst.smul ((continuous_sphereProjection i).comp continuous_snd)
  have hEval (i j : Fin 4) : Measurable (fun z : ℝ × S3 =>
      evaluateCurvature (F (center + z.1 • (z.2 : E4)))
        (z.1 • sphereProjection z.2 i) (z.1 • sphereProjection z.2 j)) := by
    unfold evaluateCurvature
    refine Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ => ?_
    have hk : Measurable (fun z : ℝ × S3 => (z.1 • sphereProjection z.2 i) k) :=
      ((PiLp.continuous_apply 2 _ k).comp (hVec i)).measurable
    have hl : Measurable (fun z : ℝ × S3 => (z.1 • sphereProjection z.2 j) l) :=
      ((PiLp.continuous_apply 2 _ l).comp (hVec j)).measurable
    exact (hk.mul hl).smul ((hF k l).comp hPoint.measurable)
  apply ENNReal.measurable_ofReal.comp
  unfold coordinateTwoSquare
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => (hEval i j).norm.pow_const 2)

theorem the_same_native_radial_curvature_supplies_its_actual_tangent_trace :
    ExpectedWholeB2726 := by
  delta ExpectedWholeB2726
  intro center g A J F basis proj evalF normalised trace hSmooth hPositive hCenter hMeas
  have hTrace (r : ℝ) (p : S3) : trace r p = r ^ 4 * normalised r p :=
    trace_scale (F (center + r • (p : E4))) r p
  refine ⟨projection_tangent_and_norm, hTrace, measurable_radial_trace center F hMeas, ?_⟩
  let g₀ : MetricField := fun x => g (center + x)
  have hG₀Smooth (i j : Fin 4) : ContDiff ℝ ∞ (fun x => g₀ x i j) :=
    (hSmooth i j).comp (contDiff_const.add contDiff_id)
  have hG₀Positive (x : E4) (hx : x ∈ Metric.closedBall (0 : E4) 1) : (g₀ x).PosDef := by
    apply hPositive
    simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using hx
  have hG₀Center : g₀ 0 = 1 := by simpa only [g₀, add_zero] using hCenter
  obtain ⟨ρ, G, _, _, _, hReady⟩ :=
    the_same_normalized_dilation_keeps_its_actual_form_fiber_comparisons
      g₀ hG₀Smooth hG₀Positive hG₀Center
  obtain ⟨r₀, hr₀, hr₀One, hDilation⟩ := hReady (1 / 128) (by norm_num) le_rfl
  refine ⟨r₀, hr₀, hr₀One, ?_⟩
  intro r hr hrUpper p
  have hp : (p : E4) ∈ Metric.closedBall (0 : E4) 1 := by
    rw [mem_closedBall_zero_iff, sphere_point_norm]
  obtain ⟨_, hVol, _, _, hVolNear, _, _, hMetric⟩ := hDilation r hr.le hrUpper (p : E4) hp
  let x := center + r • (p : E4)
  have hVolRead : ρ (r • (p : E4)) = Real.sqrt (g x).det := hVol
  have hVolLower : (1 / 2 : ℝ) ≤ ρ (r • (p : E4)) := by
    have lower := (abs_le.mp hVolNear).1
    linarith only [lower]
  have hMetricLower : (1 / 2 : ℝ) * coordinateTwoSquare (F x) ≤
      metricTwoSquare (g x)⁻¹ (F x) := (hMetric (F x)).1
  have hMetricNonneg : 0 ≤ metricTwoSquare (g x)⁻¹ (F x) :=
    (mul_nonneg (by norm_num) (coordinate_two_nonneg (F x))).trans hMetricLower
  have hEnergyRead : nativeObservedEnergyDensity g A J x =
      ρ (r • (p : E4)) * metricTwoSquare (g x)⁻¹ (F x) := by
    change Real.sqrt (g x).det * (Real.sqrt (metricTwoSquare (g x)⁻¹ (F x))) ^ 2 = _
    rw [← hVolRead, Real.sq_sqrt hMetricNonneg]
  have hEnergyBound : coordinateTwoSquare (F x) ≤ 4 * nativeObservedEnergyDensity g A J x := by
    rw [hEnergyRead]
    have hMul := mul_le_mul_of_nonneg_right hVolLower hMetricNonneg
    linarith only [hMetricLower, hMul]
  have hTraceNonneg : 0 ≤ trace r p := coordinate_two_nonneg _
  have hTraceBound : trace r p ≤ 64 * r ^ 4 * nativeObservedEnergyDensity g A J x := by
    calc
      trace r p = r ^ 4 * normalised r p := hTrace r p
      _ ≤ r ^ 4 * (16 * coordinateTwoSquare (F x)) :=
        mul_le_mul_of_nonneg_left (projected_coordinate_bound (F x) p) (by positivity)
      _ ≤ r ^ 4 * (16 * (4 * nativeObservedEnergyDensity g A J x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEnergyBound (by norm_num)) (by positivity)
      _ = _ := by ring
  refine ⟨hTraceNonneg, hTraceBound, ?_⟩
  have hENNReal := ENNReal.ofReal_le_ofReal hTraceBound
  rwa [ENNReal.ofReal_mul (by positivity : 0 ≤ (64 : ℝ) * r ^ 4),
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (64 : ℝ)), ENNReal.ofReal_ofNat] at hENNReal

end KnotHolonomy.ProofExecution20261113.OriginalNativeRadialCurvatureSuppliesItsActualTangentTrace
