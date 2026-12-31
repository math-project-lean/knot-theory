import KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct

noncomputable section

open Set MeasureTheory
open scoped ENNReal _root_.Topology ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl

universe u

abbrev E4 := S4StereographicMetric.E4
abbrev Ball := Metric.ball (0 : E4) 1
abbrev ClosedBall := Metric.closedBall (0 : E4) 1
abbrev μ : Measure E4 := (volume : Measure E4).restrict Ball

def ExpectedActualSmoothUnitBallMorrey : Prop :=
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W],
    ∃ C : ℝ, 0 < C ∧
    ∀ (F : E4 → W), ContDiff ℝ ∞ F →
      let N := (eLpNorm (fun x => fderiv ℝ F x) 12 μ).toReal
      (∀ x ∈ ClosedBall, ‖F x‖ ≤ C * ((eLpNorm F 12 μ).toReal + N)) ∧
      ∀ x ∈ ClosedBall, ∀ y ∈ ClosedBall,
        ‖F x - F y‖ ≤ C * N * ‖x - y‖ ^ (2 / 3 : ℝ)

local instance {W : Type*} [TopologicalSpace W] : SecondCountableTopologyEither E4 W :=
  secondCountableTopologyEither_of_left E4 W

private abbrev V (U : Set E4) : ℝ := (volume : Measure E4).real U

private lemma dim_four : Module.finrank ℝ E4 = 4 := by
  simp [E4, S4StereographicMetric.E4]

private lemma integrableOn_unit {W : Type*} [NormedAddCommGroup W] {g : E4 → W}
    (hg : Continuous g) {U : Set E4} (hU : MeasurableSet U) (hUB : U ⊆ Ball) :
    IntegrableOn g U volume :=
  hg.continuousOn.integrableOn_of_subset_isCompact (isCompact_closedBall _ _) hU
    (hUB.trans Metric.ball_subset_closedBall)
    (ne_top_of_le_ne_top (measure_ball_lt_top (μ := (volume : Measure E4))).ne (measure_mono hUB))

private lemma isFiniteMeasure_unit {U : Set E4} (hUB : U ⊆ Ball) :
    IsFiniteMeasure ((volume : Measure E4).restrict U) :=
  ⟨by simpa only [Measure.restrict_apply_univ] using
    (measure_mono hUB).trans_lt (measure_ball_lt_top (μ := (volume : Measure E4)))⟩

private lemma memLp_unit {W : Type*} [NormedAddCommGroup W] {g : E4 → W}
    (hg : Continuous g) {U : Set E4} (hU : MeasurableSet U) (hUB : U ⊆ Ball)
    (p : ℝ≥0∞) :
    MemLp g p ((volume : Measure E4).restrict U) := by
  have := isFiniteMeasure_unit hUB
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn
    hg.continuousOn
  apply MemLp.of_bound hg.aestronglyMeasurable K
  exact (ae_restrict_iff' hU).mpr
    (Filter.Eventually.of_forall fun x hx => hK x (Metric.ball_subset_closedBall (hUB hx)))

private lemma lp12_toReal_eq {W : Type*} [NormedAddCommGroup W] {g : E4 → W}
    (hg : Continuous g) :
    (eLpNorm g 12 μ).toReal = (∫ z in Ball, ‖g z‖ ^ (12 : ℝ)) ^ (1 / 12 : ℝ) := by
  rw [(memLp_unit hg Metric.isOpen_ball.measurableSet (Subset.rfl) 12).eLpNorm_eq_integral_rpow_norm
    (by norm_num) (by norm_num)]
  rw [show (12 : ℝ≥0∞).toReal = (12 : ℝ) by norm_num, ← one_div, ENNReal.toReal_ofReal]
  have h : 0 ≤ ∫ z in Ball, ‖g z‖ ^ (12 : ℝ) :=
    integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg (g z)) _
  exact Real.rpow_nonneg h _

private lemma integrate_norm_le {W : Type*} [NormedAddCommGroup W] {g : E4 → W}
    (hg : Continuous g) {U : Set E4} (hU : MeasurableSet U) (hUB : U ⊆ Ball) :
    (∫ z in U, ‖g z‖) ≤ V U ^ (11 / 12 : ℝ) *
      (∫ z in U, ‖g z‖ ^ (12 : ℝ)) ^ (1 / 12 : ℝ) := by
  have := isFiniteMeasure_unit hUB
  have hpq : (12 : ℝ).HolderConjugate (12 / 11 : ℝ) :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure E4).restrict U)
    (f := fun z => ‖g z‖) (g := fun _ => (1 : ℝ)) hpq
    (Filter.Eventually.of_forall fun z => norm_nonneg (g z))
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (memLp_unit hg.norm hU hUB _) (memLp_const 1)
  simpa [V, mul_comm, measureReal_def, div_div_eq_mul_div] using h

/-- The affine segment map with starting point fixed. -/
private def segment (x : E4) (t : ℝ) (z : E4) : E4 := x + t • (z - x)

private lemma segment_mem_ball (x z : E4) (hx : x ∈ ClosedBall) (hz : z ∈ Ball)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : segment x t z ∈ Ball := by
  have hx' : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  rw [Metric.mem_ball, dist_zero_right]
  have heq : segment x t z = (1 - t) • x + t • z := by
    simp [segment, sub_smul, smul_sub]
    abel
  rw [heq]
  calc
    ‖(1 - t) • x + t • z‖ ≤ ‖(1 - t) • x‖ + ‖t • z‖ := norm_add_le _ _
    _ = (1 - t) * ‖x‖ + t * ‖z‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_pos ht.1]
    _ < (1 - t) * 1 + t * 1 :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr ht.2))
        (mul_lt_mul_of_pos_left hz' ht.1)
    _ = 1 := by ring

private lemma affine_integral_le {g : E4 → ℝ} (hg : Continuous g) (hg₀ : ∀ z, 0 ≤ g z)
    {U : Set E4} (hU : MeasurableSet U) (hUB : U ⊆ Ball) {x : E4} (hx : x ∈ ClosedBall)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ z in U, g (segment x t z)) ≤ (t ^ 4)⁻¹ * ∫ z in Ball, g z := by
  have hmap : segment x t '' U ⊆ Ball := by
    rintro _ ⟨z, hz, rfl⟩
    exact segment_mem_ball x z hx (hUB hz) ht
  let D : E4 →L[ℝ] E4 := t • ContinuousLinearMap.id ℝ E4
  have hderiv (z : E4) : HasFDerivAt (segment x t) D z := by
    change HasFDerivAt (fun a => x + t • (a - x)) D z
    exact (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x).const_smul t).const_add x
  have hinj : Function.Injective (segment x t) := by
    intro a b hab
    have h : t • (a - x) = t • (b - x) := add_left_cancel hab
    have h' := congrArg (fun v : E4 => t⁻¹ • v) h
    simpa [smul_smul, ht.1.ne'] using h'
  have hdet : |D.det| = t ^ 4 := by
    change |(t • LinearMap.id (R := ℝ) (M := E4)).det| = _
    rw [LinearMap.det_smul, LinearMap.det_id, dim_four, mul_one, abs_of_nonneg (by positivity)]
  have hsub := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure E4) hU
    (fun z _ => (hderiv z).hasFDerivWithinAt) hinj.injOn g
  simp_rw [hdet, smul_eq_mul, integral_const_mul] at hsub
  have hbound := setIntegral_mono_set (integrableOn_unit hg Metric.isOpen_ball.measurableSet
    (Subset.rfl)) (Filter.Eventually.of_forall hg₀)
    (Filter.Eventually.of_forall hmap)
  rw [hsub, mul_comm] at hbound
  exact ((le_div_iff₀ (pow_pos ht.1 4)).mpr hbound).trans_eq (div_eq_inv_mul _ _)

private lemma integrate_segment_derivative_le {W : Type u} [NormedAddCommGroup W]
    {g : E4 → W} (hg : Continuous g) {x : E4} (hx : x ∈ ClosedBall)
    {U : Set E4} (hU : MeasurableSet U) (hUB : U ⊆ Ball)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ z in U, ‖g (segment x t z)‖) ≤ V U ^ (11 / 12 : ℝ) *
      (eLpNorm g 12 μ).toReal * t ^ (-1 / 3 : ℝ) := by
  have hg' : Continuous (fun z => g (segment x t z)) :=
    hg.comp (by unfold segment; fun_prop)
  have hpow : Continuous (fun z => ‖g z‖ ^ (12 : ℝ)) := by
    exact hg.norm.rpow_const (fun _ => Or.inr (by norm_num))
  have hscale : ((t ^ 4)⁻¹ : ℝ) ^ (1 / 12 : ℝ) = t ^ (-1 / 3 : ℝ) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul ht.1.le 4,
      ← Real.rpow_neg ht.1.le]
    norm_num
  calc
    _ ≤ V U ^ (11 / 12 : ℝ) *
        (∫ z in U, ‖g (segment x t z)‖ ^ (12 : ℝ)) ^ (1 / 12 : ℝ) :=
      integrate_norm_le hg' hU hUB
    _ ≤ V U ^ (11 / 12 : ℝ) * (((t ^ 4)⁻¹ *
        ∫ z in Ball, ‖g z‖ ^ (12 : ℝ)) ^ (1 / 12 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      apply Real.rpow_le_rpow (integral_nonneg (fun _ => by positivity)) _ (by norm_num)
      exact affine_integral_le hpow (fun _ => by positivity) hU hUB hx ht
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (integral_nonneg (fun _ => by positivity)), hscale,
        lp12_toReal_eq hg]
      ring

private lemma fundamental_segment {W : Type u} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] {F : E4 → W} (hF : ContDiff ℝ ∞ F)
    (x z : E4) :
    F z - F x = ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ F (segment x t z) (z - x) := by
  have hpath (t : ℝ) : HasDerivAt (fun s => segment x s z) (z - x) t := by
    simpa [segment] using HasDerivAt.const_add x ((hasDerivAt_id t).smul_const (z - x))
  have hF' (t : ℝ) : HasDerivAt (fun s => F (segment x s z))
      (fderiv ℝ F (segment x t z) (z - x)) t :=
    (hF.differentiable (by norm_num) (segment x t z)).hasFDerivAt.comp_hasDerivAt t (hpath t)
  have hC : Continuous (fun t => fderiv ℝ F (segment x t z) (z - x)) := by
    have h := hF.continuous_fderiv (by norm_num)
    unfold segment
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hF' t) (hC.intervalIntegrable (μ := volume) 0 1)
  simpa [intervalIntegral.integral_of_le zero_le_one, segment] using hFTC.symm

private lemma kernel_integral :
    (∫ t in Ioc (0 : ℝ) 1, t ^ (-1 / 3 : ℝ)) = (3 / 2 : ℝ) := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by norm_num))]
  norm_num [Real.zero_rpow, Real.one_rpow]


private lemma integrate_difference_le {W : Type u} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] {F : E4 → W} (hF : ContDiff ℝ ∞ F)
    {x : E4} (hx : x ∈ ClosedBall) {U : Set E4} (hU : MeasurableSet U) (hUB : U ⊆ Ball)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL : ∀ z ∈ U, ‖z - x‖ ≤ L) :
    (∫ z in U, ‖F z - F x‖) ≤
      L * (3 / 2 : ℝ) * V U ^ (11 / 12 : ℝ) * (eLpNorm (fderiv ℝ F) 12 μ).toReal := by
  let g := fderiv ℝ F
  let k := fun (z : E4) (t : ℝ) => ‖g (segment x t z)‖
  have hg : Continuous g := hF.continuous_fderiv (by norm_num)
  have hk : Continuous (Function.uncurry k) := by
    unfold Function.uncurry k segment
    fun_prop
  have hprod : Integrable (Function.uncurry k)
      (((volume : Measure E4).restrict U).prod ((volume : Measure ℝ).restrict (Ioc 0 1))) := by
    rw [Measure.prod_restrict]
    have hs : IsCompact (ClosedBall ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    exact (hk.continuousOn.integrableOn_compact hs).mono_set
      (Set.prod_mono (hUB.trans Metric.ball_subset_closedBall) Ioc_subset_Icc_self)
  have houter : IntegrableOn (fun z => ∫ t in Ioc (0 : ℝ) 1, k z t) U volume :=
    hprod.integral_prod_left
  have hinner : IntegrableOn (fun t => ∫ z in U, k z t) (Ioc (0 : ℝ) 1) volume :=
    hprod.integral_prod_right
  have hpoint : ∀ z ∈ U, ‖F z - F x‖ ≤ L * ∫ t in Ioc (0 : ℝ) 1, k z t := by
    intro z hz
    have hc₁ : Continuous (fun t => ‖g (segment x t z) (z - x)‖) := by
      unfold segment
      fun_prop
    have hc₂ : Continuous (fun t => L * k z t) := by
      unfold k segment
      fun_prop
    have hInt {f : ℝ → ℝ} (hf : Continuous f) :
        IntegrableOn f (Ioc (0 : ℝ) 1) volume :=
      (hf.intervalIntegrable 0 1).1
    rw [fundamental_segment hF x z]
    calc
      _ ≤ ∫ t in Ioc (0 : ℝ) 1, ‖g (segment x t z) (z - x)‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc (0 : ℝ) 1, L * k z t :=
        setIntegral_mono_on (hInt hc₁) (hInt hc₂) measurableSet_Ioc fun t _ =>
          ((g (segment x t z)).le_opNorm (z - x)).trans (by
            rw [mul_comm L]
            exact mul_le_mul_of_nonneg_left (hL z hz) (norm_nonneg _))
      _ = _ := integral_const_mul _ _
  have hpow : IntegrableOn (fun t : ℝ => t ^ (-1 / 3 : ℝ)) (Ioc 0 1) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num) (a := 0) (b := 1)).1
  calc
    _ ≤ ∫ z in U, L * ∫ t in Ioc (0 : ℝ) 1, k z t :=
      setIntegral_mono_on (integrableOn_unit (hF.continuous.sub continuous_const).norm hU hUB)
        (houter.const_mul L) hU hpoint
    _ = L * ∫ t in Ioc (0 : ℝ) 1, ∫ z in U, k z t := by
      rw [integral_const_mul, integral_integral_swap hprod]
    _ ≤ L * ∫ t in Ioc (0 : ℝ) 1,
        (V U ^ (11 / 12 : ℝ) * (eLpNorm g 12 μ).toReal) * t ^ (-1 / 3 : ℝ) := by
      have hInt := hpow.const_mul (V U ^ (11 / 12 : ℝ) * (eLpNorm g 12 μ).toReal)
      have hle := setIntegral_mono_on hinner hInt measurableSet_Ioc
        (fun t ht => integrate_segment_derivative_le hg hx hU hUB ht)
      exact mul_le_mul_of_nonneg_left hle hL₀
    _ = _ := by rw [integral_const_mul, kernel_integral]; ring

private lemma volume_ball_pos (c : E4) {r : ℝ} (hr : 0 < r) : 0 < V (Metric.ball c r) := by
  exact ENNReal.toReal_pos
    (ne_of_gt (Metric.isOpen_ball.measure_pos volume ⟨c, Metric.mem_ball_self hr⟩))
    (measure_ball_lt_top (μ := (volume : Measure E4))).ne

private lemma volume_ball_scale (c : E4) {r : ℝ} (hr : 0 < r) :
    V (Metric.ball c r) = r ^ 4 * V Ball := by
  simp only [V, measureReal_def]
  rw [Measure.addHaar_ball_of_pos _ c hr, dim_four, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

private lemma volume_power_split {U : Set E4} (hV : 0 < V U) :
    V U ^ (11 / 12 : ℝ) = V U * V U ^ (-1 / 12 : ℝ) := by
  rw [show (11 / 12 : ℝ) = 1 + (-1 / 12) by norm_num, Real.rpow_add hV, Real.rpow_one]

/-- A ball of radius one eighth of the separation fits inside the unit ball close to both points. -/
private lemma common_ball {x y : E4} (hx : x ∈ ClosedBall) (hy : y ∈ ClosedBall)
    (hxy : x ≠ y) :
    let d := ‖x - y‖
    ∃ c : E4, Metric.ball c (d / 8) ⊆ Ball ∧
      ∀ z ∈ Metric.ball c (d / 8), ‖z - x‖ ≤ 2 * d ∧ ‖z - y‖ ≤ 2 * d := by
  dsimp only
  set d := ‖x - y‖ with hd
  have hx' : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hy' : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hd₀ : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hd₂ : d ≤ 2 := (norm_sub_le x y).trans (by linarith)
  let c := (1 - d / 4) • x
  have ha : 0 ≤ 1 - d / 4 := by linarith
  have hc : ‖c‖ ≤ 1 - d / 4 := by
    dsimp [c]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha hx'
  have hcx : ‖c - x‖ ≤ d / 4 := by
    have he : c - x = -(d / 4) • x := by
      simp [c, sub_smul]
    rw [he, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hx'
  refine ⟨c, ?_, ?_⟩
  · intro z hz
    have hz' : ‖z - c‖ < d / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    rw [Metric.mem_ball, dist_zero_right]
    have hh : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
      simpa using norm_add_le (z - c) c
    linarith
  · intro z hz
    have hz' : ‖z - c‖ < d / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hh : ‖z - x‖ ≤ ‖z - c‖ + ‖c - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hh' : ‖z - y‖ ≤ ‖z - x‖ + d := norm_sub_le_norm_sub_add_norm_sub _ _ _
    exact ⟨by linarith, by linarith⟩


theorem the_same_unit_ball_smooth_fields_have_their_actual_morrey_control :
    ExpectedActualSmoothUnitBallMorrey.{u} := by
  intro W _ _ _
  let K := V Ball ^ (-1 / 12 : ℝ)
  let H := (8 : ℝ) ^ (1 / 3 : ℝ)
  let C := max (3 * K) (6 * K * H)
  have hVB : 0 < V Ball := volume_ball_pos 0 zero_lt_one
  have hK : 0 < K := Real.rpow_pos_of_pos hVB _
  have hH : 0 < H := Real.rpow_pos_of_pos (by norm_num) _
  have hC₁ : 3 * K ≤ C := le_max_left _ _
  have hC₂ : 6 * K * H ≤ C := le_max_right _ _
  refine ⟨C, (by positivity : (0 : ℝ) < 3 * K).trans_le hC₁, ?_⟩
  intro F hF
  dsimp only
  let N := (eLpNorm (fderiv ℝ F) 12 μ).toReal
  let M := (eLpNorm F 12 μ).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hDiff {U : Set E4} (hU : MeasurableSet U) (hUB : U ⊆ Ball) (x : E4) :
      IntegrableOn (fun z => ‖F z - F x‖) U volume :=
    integrableOn_unit (hF.continuous.sub continuous_const).norm hU hUB
  constructor
  · intro x hx
    change ‖F x‖ ≤ C * (M + N)
    have hδ : ∀ z ∈ Ball, ‖z - x‖ ≤ (2 : ℝ) := by
      intro z hz
      have hx' : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      exact (norm_sub_le _ _).trans (by linarith)
    have hB := Metric.isOpen_ball (x := (0 : E4)) (ε := 1) |>.measurableSet
    have hInt := integrableOn_unit hF.continuous.norm hB (Subset.rfl)
    have hD := hDiff hB (Subset.rfl) x
    have hMbound : (∫ z in Ball, ‖F z‖) ≤ V Ball ^ (11 / 12 : ℝ) * M := by
      rw [show M = _ from lp12_toReal_eq hF.continuous]
      exact integrate_norm_le hF.continuous hB (Subset.rfl)
    have hNbound := integrate_difference_le hF hx hB (Subset.rfl)
      (by norm_num : (0 : ℝ) ≤ 2) hδ
    have hbound : V Ball * ‖F x‖ ≤ V Ball * (K * M + 3 * K * N) := by
      calc
        _ = ∫ _z in Ball, ‖F x‖ := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ z in Ball, (‖F z‖ + ‖F z - F x‖) :=
          setIntegral_mono_on (integrable_const _) (hInt.add hD) hB fun z _ => by
            simpa only [sub_sub_cancel] using norm_sub_le (F z) (F z - F x)
        _ = (∫ z in Ball, ‖F z‖) + ∫ z in Ball, ‖F z - F x‖ := integral_add hInt hD
        _ ≤ V Ball ^ (11 / 12 : ℝ) * M + 2 * (3 / 2 : ℝ) *
            V Ball ^ (11 / 12 : ℝ) * N := add_le_add hMbound hNbound
        _ = _ := by rw [volume_power_split hVB]; dsimp only [K]; ring
    calc
      _ ≤ K * M + 3 * K * N := le_of_mul_le_mul_left hbound hVB
      _ ≤ (3 * K) * (M + N) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (show K ≤ 3 * K by linarith) hM) le_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₁ (add_nonneg hM hN)
  · intro x hx y hy
    change ‖F x - F y‖ ≤ C * N * ‖x - y‖ ^ (2 / 3 : ℝ)
    by_cases hxy : x = y
    · subst y
      simp [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
    set d := ‖x - y‖
    have hd₀ : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    obtain ⟨c, hc, hdist⟩ := common_ball hx hy hxy
    let U := Metric.ball c (d / 8)
    have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet
    have := isFiniteMeasure_unit hc
    have hVU : 0 < V U := volume_ball_pos c (by positivity)
    have hDx := hDiff hU hc x
    have hDy := hDiff hU hc y
    have hTwo : 0 ≤ 2 * d := by positivity
    have hNx := integrate_difference_le hF hx hU hc hTwo (fun z hz => (hdist z hz).1)
    have hNy := integrate_difference_le hF hy hU hc hTwo (fun z hz => (hdist z hz).2)
    have hbound : V U * ‖F x - F y‖ ≤ V U * (6 * d * V U ^ (-1 / 12 : ℝ) * N) := by
      calc
        _ = ∫ _z in U, ‖F x - F y‖ := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ z in U, (‖F z - F x‖ + ‖F z - F y‖) :=
          setIntegral_mono_on (integrable_const _) (hDx.add hDy) hU fun z _ => by
            simpa only [norm_sub_rev (F x) (F z)] using
              norm_sub_le_norm_sub_add_norm_sub (F x) (F z) (F y)
        _ = (∫ z in U, ‖F z - F x‖) + ∫ z in U, ‖F z - F y‖ := integral_add hDx hDy
        _ ≤ _ := (add_le_add hNx hNy).trans_eq (by rw [volume_power_split hVU]; ring)
    have hvolume : V U ^ (-1 / 12 : ℝ) = d ^ (-1 / 3 : ℝ) * H * K := by
      change V (Metric.ball c (d / 8)) ^ (-1 / 12 : ℝ) = _
      rw [volume_ball_scale c (by positivity), Real.mul_rpow (by positivity) hVB.le,
        ← Real.rpow_natCast_mul (show 0 ≤ d / 8 by positivity) 4]
      norm_num
      rw [Real.div_rpow hd₀.le (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8)]
      norm_num [H, K]
    have hd : d * d ^ (-1 / 3 : ℝ) = d ^ (2 / 3 : ℝ) := by
      calc
        _ = d ^ (1 : ℝ) * d ^ (-1 / 3 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hd₀]; norm_num
    calc
      _ ≤ 6 * d * V U ^ (-1 / 12 : ℝ) * N := le_of_mul_le_mul_left hbound hVU
      _ = (6 * K * H) * N * d ^ (2 / 3 : ℝ) := by rw [hvolume, ← hd]; ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ hN)
          (Real.rpow_nonneg hd₀.le _)

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl
