import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl

noncomputable section
open MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactFourDimensionalJetsControlTheirActualProducts

universe u

open OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl (E4 Ball)

def ExpectedActualCompactFourDimensionalJetsControlTheirL4AndUniformValues : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [FiniteDimensional ℝ V],
    let δ := fun (f : E4 → V) (i : Fin 4) x =>
      fderiv ℝ f x (S4StereographicMetric.basis i)
    let N₂ := fun (f : E4 → V) => (eLpNorm f 2 volume).toReal
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : E4 → V), ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ball →
        (eLpNorm f 4 volume).toReal ≤ C * (∑ i : Fin 4, N₂ (δ f i)) ∧
        ∀ x, ‖f x‖ ≤ C *
          (∑ i : Fin 4, ∑ j : Fin 4, N₂ (δ (δ f i) j) +
           ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, N₂ (δ (δ (δ f i) j) k))

set_option maxHeartbeats 8500000
open Set Filter
open scoped NNReal

open OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl
  (ClosedBall μ the_same_unit_ball_smooth_fields_have_their_actual_morrey_control)
open private opNorm_le_sum_basis finrank_E4 from
  KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct

private abbrev coordinateDerivative {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E4 → V) (i : Fin 4) (x : E4) : V :=
  fderiv ℝ f x (S4StereographicMetric.basis i)

private abbrev realLp {V : Type u} [NormedAddCommGroup V] (f : E4 → V)
    (p : ℝ≥0∞) (σ : Measure E4) : ℝ := (eLpNorm f p σ).toReal

private theorem coordinate_smooth {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E4 → V} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (coordinateDerivative f i) :=
  (hf.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem coordinate_compact {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E4 → V} (hc : HasCompactSupport f) (i : Fin 4) :
    HasCompactSupport (coordinateDerivative f i) :=
  hc.fderiv_apply ℝ (S4StereographicMetric.basis i)

private theorem coordinate_support {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E4 → V} (i : Fin 4) : tsupport (coordinateDerivative f i) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i)

private theorem eLpNorm_fderiv_le_coordinates {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E4 → V} (hf : ContDiff ℝ ∞ f) (σ : Measure E4) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fderiv ℝ f) p σ ≤ ∑ i : Fin 4, eLpNorm (coordinateDerivative f i) p σ := by
  let n := fun (i : Fin 4) x => ‖coordinateDerivative f i x‖
  have hPoint : eLpNorm (fderiv ℝ f) p σ ≤ eLpNorm (fun x => ∑ i : Fin 4, n i x) p σ :=
    eLpNorm_mono_real (hf.continuous_fderiv (by simp)).aestronglyMeasurable
      (fun x => opNorm_le_sum_basis (fderiv ℝ f x))
  have hSum : (fun x => ∑ i : Fin 4, n i x) = ∑ i : Fin 4, n i := by
    funext x
    exact (Finset.sum_apply x (Finset.univ : Finset (Fin 4)) n).symm
  rw [hSum] at hPoint
  refine hPoint.trans ((eLpNorm_sum_le (f := n) (s := Finset.univ) (μ := σ) hp).trans_eq ?_)
  exact Finset.sum_congr rfl fun i _ =>
    eLpNorm_norm _ (coordinate_smooth hf i).continuous.aestronglyMeasurable

private theorem realLp_fderiv_le_coordinates {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E4 → V} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (σ : Measure E4) [IsLocallyFiniteMeasure σ] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    realLp (fderiv ℝ f) p σ ≤ ∑ i : Fin 4, realLp (coordinateDerivative f i) p σ := by
  have hRows (i : Fin 4) : MemLp (coordinateDerivative f i) p σ :=
    (coordinate_smooth hf i).continuous.memLp_of_hasCompactSupport (coordinate_compact hc i)
  change (eLpNorm (fderiv ℝ f) p σ).toReal ≤ ∑ i : Fin 4, (eLpNorm (coordinateDerivative f i) p σ).toReal
  rw [← ENNReal.toReal_sum (fun i _ => (hRows i).eLpNorm_ne_top)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _ => (hRows i).eLpNorm_ne_top))
    (eLpNorm_fderiv_le_coordinates hf σ hp)

private theorem sobolev_coordinates {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f : E4 → V} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {p q : ℝ≥0} (hp : 1 ≤ p)
    (hq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (4 : ℝ)⁻¹) :
    realLp f q volume ≤ (SNormLESNormFDerivOfEqConst V (volume : Measure E4) p : ℝ) *
      ∑ i : Fin 4, realLp (coordinateDerivative f i) p volume := by
  have hDim : Module.finrank ℝ E4 = 4 := finrank_E4
  have hDimPos : 0 < Module.finrank ℝ E4 := by rw [hDim]; decide
  have hEq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (Module.finrank ℝ E4 : ℝ)⁻¹ := by
    rw [hDim]
    exact hq
  let C := SNormLESNormFDerivOfEqConst V (volume : Measure E4) p
  have hSob := eLpNorm_le_eLpNorm_fderiv_of_eq (p := p) (p' := q) (volume : Measure E4)
    (hf.of_le (by simp) : ContDiff ℝ 1 f) hc hp hDimPos hEq
  have hF : MemLp (fderiv ℝ f) p (volume : Measure E4) :=
    (hf.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have hToReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (a := (C : ℝ≥0∞)) ENNReal.coe_ne_top hF.eLpNorm_ne_top) hSob
  have hp' : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  calc
    _ ≤ (C : ℝ) * realLp (fderiv ℝ f) p volume := by
      simpa only [C, ENNReal.toReal_mul, ENNReal.coe_toReal] using hToReal
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (realLp_fderiv_le_coordinates hf hc volume hp') C.coe_nonneg

private theorem realLp_restrict_eq {V : Type u} [NormedAddCommGroup V] {f : E4 → V}
    (hC : Continuous f) (hS : tsupport f ⊆ Ball) (p : ℝ≥0∞) :
    realLp f p μ = realLp f p volume := by
  exact congrArg ENNReal.toReal (eLpNorm_restrict_eq_of_support_subset
    hC.aestronglyMeasurable ((subset_tsupport f).trans hS))

private abbrev unitVolumeFactor : ℝ := (μ univ ^ (1 / 12 : ℝ)).toReal

private theorem realLp_three_from_four {V : Type u} [NormedAddCommGroup V] {f : E4 → V}
    (hC : Continuous f) (hK : HasCompactSupport f) (hS : tsupport f ⊆ Ball) :
    realLp f 3 volume ≤ realLp f 4 volume * unitVolumeFactor := by
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ := (volume : Measure E4))).ne
  have hExp : 1 / (3 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal = (1 / 12 : ℝ) := by norm_num
  have hFin : μ univ ^ (1 / 12 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  have h4 : MemLp f 4 μ := hC.memLp_of_hasCompactSupport hK
  have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ)
    (p := 3) (q := 4) (by norm_num) hC.aestronglyMeasurable
  rw [hExp] at hH
  rw [← realLp_restrict_eq hC hS 3, ← realLp_restrict_eq hC hS 4]
  simpa only [realLp, unitVolumeFactor, ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top h4.eLpNorm_ne_top hFin) hH

private abbrev sobolevConstant (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (p : ℝ) : ℝ :=
  (SNormLESNormFDerivOfEqConst V (volume : Measure E4) p : ℝ)

private theorem compact_value_l12 {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f : E4 → V} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hB : tsupport f ⊆ Ball) :
    realLp f 12 μ ≤
      (sobolevConstant V 3 * (sobolevConstant V 2 * unitVolumeFactor)) *
        ∑ i : Fin 4, ∑ j : Fin 4, realLp (coordinateDerivative (coordinateDerivative f i) j) 2 volume := by
  have h12 : realLp f 12 volume ≤ sobolevConstant V 3 *
      ∑ i : Fin 4, realLp (coordinateDerivative f i) 3 volume :=
    sobolev_coordinates hf hc (p := 3) (q := 12) (by norm_num) (by norm_num)
  have hCoord (i : Fin 4) : realLp (coordinateDerivative f i) 3 volume ≤
      (sobolevConstant V 2 * unitVolumeFactor) *
        ∑ j : Fin 4, realLp (coordinateDerivative (coordinateDerivative f i) j) 2 volume := by
    have hSmooth := coordinate_smooth hf i
    have hSupport := coordinate_compact hc i
    have hL4 : realLp (coordinateDerivative f i) 4 volume ≤ sobolevConstant V 2 *
        ∑ j : Fin 4, realLp (coordinateDerivative (coordinateDerivative f i) j) 2 volume :=
      sobolev_coordinates hSmooth hSupport (p := 2) (q := 4) (by norm_num) (by norm_num)
    have h3 := realLp_three_from_four hSmooth.continuous hSupport ((coordinate_support i).trans hB)
    have hT := h3.trans (mul_le_mul_of_nonneg_right hL4 ENNReal.toReal_nonneg)
    simpa only [mul_assoc, mul_comm unitVolumeFactor] using hT
  rw [realLp_restrict_eq hf.continuous hB]
  refine h12.trans ?_
  have hC3 : 0 ≤ sobolevConstant V 3 := NNReal.coe_nonneg _
  have hSum : (∑ i : Fin 4, realLp (coordinateDerivative f i) 3 volume) ≤
      ∑ i : Fin 4, (sobolevConstant V 2 * unitVolumeFactor) *
        ∑ j : Fin 4, realLp (coordinateDerivative (coordinateDerivative f i) j) 2 volume :=
    Finset.sum_le_sum fun i _ => hCoord i
  rw [← Finset.mul_sum] at hSum
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hSum hC3

theorem the_actual_compact_four_dimensional_jets_control_their_l4_and_uniform_values :
    ExpectedActualCompactFourDimensionalJetsControlTheirL4AndUniformValues.{u} := by
  intro V _ _ _ _ δ N₂
  obtain ⟨Cₘ, hCₘ, hMorrey⟩ := the_same_unit_ball_smooth_fields_have_their_actual_morrey_control V
  let C₂ := sobolevConstant V 2
  let C₁₂ := sobolevConstant V 3 * (C₂ * unitVolumeFactor)
  let C := max C₂ (Cₘ * C₁₂) + 1
  have hC₂ : 0 ≤ C₂ := NNReal.coe_nonneg _
  have hC₂le : C₂ ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hCMle : Cₘ * C₁₂ ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hC : 0 < C := add_pos_of_nonneg_of_pos (hC₂.trans (le_max_left _ _)) zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro f hf hc hB
  have hInitial : realLp f 4 volume ≤ C₂ * ∑ i : Fin 4, N₂ (δ f i) :=
    sobolev_coordinates hf hc (p := 2) (q := 4) (by norm_num) (by norm_num)
  refine ⟨hInitial.trans (mul_le_mul_of_nonneg_right hC₂le (Finset.sum_nonneg fun _ _ =>
    ENNReal.toReal_nonneg)), ?_⟩
  let S₂ := ∑ i : Fin 4, ∑ j : Fin 4, N₂ (δ (δ f i) j)
  let S₃ := ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, N₂ (δ (δ (δ f i) j) k)
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg
  have hS₃ : 0 ≤ S₃ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => ENNReal.toReal_nonneg
  have hValue : realLp f 12 μ ≤ C₁₂ * S₂ := compact_value_l12 hf hc hB
  have hGrad : realLp (fderiv ℝ f) 12 μ ≤ C₁₂ * S₃ := by
    have hOp := realLp_fderiv_le_coordinates hf hc μ (p := 12) (by norm_num)
    refine hOp.trans ?_
    change (∑ i : Fin 4, realLp (coordinateDerivative f i) 12 μ) ≤
      C₁₂ * ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        realLp (coordinateDerivative (coordinateDerivative (coordinateDerivative f i) j) k) 2 volume
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      compact_value_l12 (coordinate_smooth hf i) (coordinate_compact hc i)
        ((coordinate_support i).trans hB)
  intro x
  change ‖f x‖ ≤ C * (S₂ + S₃)
  by_cases hx : x ∈ ClosedBall
  · calc
      _ ≤ Cₘ * (realLp f 12 μ + realLp (fderiv ℝ f) 12 μ) := (hMorrey f hf).1 x hx
      _ ≤ Cₘ * (C₁₂ * S₂ + C₁₂ * S₃) := mul_le_mul_of_nonneg_left (add_le_add hValue hGrad) hCₘ.le
      _ = (Cₘ * C₁₂) * (S₂ + S₃) := by rw [← mul_add, ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCMle (add_nonneg hS₂ hS₃)
  · have hZero : f x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hx (Metric.ball_subset_closedBall (hB hs)))
    rw [hZero, norm_zero]
    exact mul_nonneg hC.le (add_nonneg hS₂ hS₃)


end KnotHolonomy.ProofExecution20261113.OriginalCompactFourDimensionalJetsControlTheirActualProducts
