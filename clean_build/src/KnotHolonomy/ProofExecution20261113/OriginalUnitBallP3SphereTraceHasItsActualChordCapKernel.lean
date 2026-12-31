import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseCommutesWithItsActualOrthogonalDomainAction
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open MeasureTheory Filter Set Function Metric
open scoped InnerProductSpace BigOperators ENNReal NNReal Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereTraceHasItsActualChordCapKernel

private abbrev X := S4StereographicMetric.E4
private abbrev S := ↥(sphere (0 : X) 1)
private abbrev σ : Measure S := (volume : Measure X).toSphere

private abbrev chord (x y : S) : ℝ := dist (x : X) (y : X)
private abbrev angle (x y : S) : ℝ := Real.arccos (inner ℝ (x : X) (y : X))
private abbrev cap (x : S) (r : ℝ) : Set S := {y : S | chord x y ≤ r}

private theorem sphere_norm (x : S) : ‖(x : X)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.property

private theorem chord_le_angle (x y : S) : chord x y ≤ angle x y := by
  let z := inner ℝ (x : X) (y : X)
  let θ := angle x y
  have hz : |z| ≤ 1 := by
    simpa only [sphere_norm, mul_one] using abs_real_inner_le_norm (x : X) (y : X)
  have hcos : Real.cos θ = z := Real.cos_arccos (abs_le.mp hz).1 (abs_le.mp hz).2
  have hcosHalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    exact Real.cos_two_mul_eq_one_sub _
  have hdist : chord x y ^ 2 = 2 - 2 * z := by
    change dist (x : X) (y : X) ^ 2 = _
    rw [dist_eq_norm_sub, norm_sub_pow_two_real, sphere_norm, sphere_norm]
    change (1 : ℝ) ^ 2 - 2 * z + 1 ^ 2 = _
    ring
  have hsq : chord x y ^ 2 ≤ θ ^ 2 := calc
    _ = 4 * Real.sin (θ / 2) ^ 2 := by rw [hdist, ← hcos, hcosHalf]; ring
    _ ≤ _ := by nlinarith only [Real.sin_sq_le_sq (x := θ / 2)]
  exact (sq_le_sq₀ dist_nonneg (Real.arccos_nonneg z)).mp hsq

private theorem cap_measurable (x : S) (r : ℝ) : MeasurableSet (cap x r) :=
  measurableSet_le ((continuous_const.dist continuous_subtype_val).measurable) measurable_const

private abbrev radiusDomain := ↥(Ioi (0 : ℝ))
private abbrev radialMeasure : Measure radiusDomain := Measure.volumeIoiPow 3

private def low (r : ℝ) (hr : r ≤ 1) : radiusDomain :=
  ⟨1 - r / 2, by change 0 < 1 - r / 2; linarith⟩

private def high : radiusDomain := ⟨1, by norm_num⟩

private theorem radial_shell_mass (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) :
    ENNReal.ofReal (r / 8) ≤ radialMeasure (Ico (low r h1) high) := by
  have hset : Ico (low r h1) high = Iio high \ Iio (low r h1) := by
    ext s
    simp [and_comm]
  have hm : Iio (low r h1) ⊆ Iio high := by
    apply Iio_subset_Iio
    change 1 - r / 2 ≤ 1
    linarith
  rw [hset, measure_sdiff hm measurableSet_Iio.nullMeasurableSet (by
    rw [Measure.volumeIoiPow_apply_Iio]
    exact ENNReal.ofReal_ne_top)]
  rw [Measure.volumeIoiPow_apply_Iio, Measure.volumeIoiPow_apply_Iio]
  norm_num [low, high]
  rw [← ENNReal.ofReal_sub _ (by positivity : 0 ≤ (1 - r / 2) ^ 4 / (4 : ℝ))]
  apply ENNReal.ofReal_le_ofReal
  have ht0 : 0 ≤ 1 - r / 2 := by linarith
  have ht1 : 1 - r / 2 ≤ 1 := by linarith
  have ht : (1 - r / 2) ^ 4 ≤ 1 - r / 2 := calc
    _ = (1 - r / 2) * (1 - r / 2) ^ 3 := by ring
    _ ≤ (1 - r / 2) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht0 ht1) ht0
    _ = _ := mul_one _
  linarith

private theorem radial_pair_close (x y : S) (r t : ℝ) (h0 : 0 < r)
    (hxy : chord x y ≤ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ht : 1 - r / 2 ≤ t) :
    dist (t • (y : X)) (x : X) < 2 * r := by
  have hFirst : dist (t • (y : X)) (t • (x : X)) = t * chord x y := by
    rw [dist_eq_norm_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact congrArg (t * ·) (dist_eq_norm_sub _ _ |>.symm.trans (dist_comm _ _))
  have hSecond : dist (t • (x : X)) (x : X) = 1 - t := by
    have h : t • (x : X) - (x : X) = (t - 1) • (x : X) := by rw [sub_smul, one_smul]
    rw [dist_eq_norm_sub, h, norm_smul, sphere_norm, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr ht1), mul_one]
    ring
  calc
    _ ≤ dist (t • (y : X)) (t • (x : X)) + dist (t • (x : X)) (x : X) := dist_triangle _ _ _
    _ ≤ t * r + (1 - t) := by
      rw [hFirst, hSecond]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hxy ht0) _
    _ ≤ r + r / 2 := add_le_add (mul_le_of_le_one_left h0.le ht1) (by linarith)
    _ < _ := by linarith

private theorem finrank_four : Module.finrank ℝ X = 4 := by
  simp [X, S4StereographicMetric.E4]

private theorem cap_shell_volume (x : S) (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) :
    σ (cap x r) * radialMeasure (Ico (low r h1) high) ≤
      (volume : Measure X) (ball (x : X) (2 * r)) := by
  let e := homeomorphUnitSphereProd X
  let T := cap x r ×ˢ Ico (low r h1) high
  have hMeas : MeasurableSet T := (cap_measurable x r).prod measurableSet_Ico
  have hP := (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure X))
  rw [finrank_four] at hP
  have hPre := hP.measure_preimage hMeas.nullMeasurableSet
  change (volume : Measure X).comap Subtype.val (e ⁻¹' T) = (σ.prod radialMeasure) T at hPre
  rw [comap_subtype_coe_apply (measurableSet_singleton (0 : X)).compl,
    show T = cap x r ×ˢ Ico (low r h1) high from rfl, Measure.prod_prod] at hPre
  rw [← hPre]
  apply measure_mono
  rintro z ⟨w, hw, rfl⟩
  let p := e w
  have hp : p ∈ T := hw
  have hAct : (w : X) = (p.2 : ℝ) • (p.1 : X) := by
    have he := congrArg Subtype.val (e.symm_apply_apply w)
    exact he.symm
  rw [hAct]
  apply mem_ball.mpr
  have hLo : 1 - r / 2 ≤ (p.2 : ℝ) := hp.2.1
  have hHi : (p.2 : ℝ) ≤ 1 := hp.2.2.le
  exact radial_pair_close x p.1 r p.2 h0 hp.1 p.2.property.le hHi hLo

private abbrev ballMass : ℝ≥0∞ := (volume : Measure X) (ball 0 1)
private abbrev capConstant : ℝ := 128 * ballMass.toReal

private theorem cap_bound (x : S) (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) :
    σ (cap x r) ≤ ENNReal.ofReal (capConstant * r ^ 3) := by
  have hv : (volume : Measure X) (ball (x : X) (2 * r)) =
      ENNReal.ofReal ((2 * r) ^ 4) * ballMass := by
    rw [Measure.addHaar_ball _ _ (by positivity), finrank_four]
  have hMajor := (mul_le_mul_of_nonneg_left (radial_shell_mass r h0 h1) (zero_le : 0 ≤ σ (cap x r))).trans
    (cap_shell_volume x r h0 h1)
  rw [hv] at hMajor
  have hMassFinite : ballMass ≠ ∞ := measure_ball_lt_top.ne
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMassFinite) hMajor
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ r / (8 : ℝ)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * r) ^ 4)] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top σ (cap x r))]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_iff_right₀ h0).mp
  calc
    r * (σ (cap x r)).toReal = ((σ (cap x r)).toReal * (r / 8)) * 8 := by ring
    _ ≤ ((2 * r) ^ 4 * ballMass.toReal) * 8 := mul_le_mul_of_nonneg_right h (by norm_num)
    _ = r * (capConstant * r ^ 3) := by dsimp only [capConstant]; ring


private abbrev dyadic (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
private abbrev weight (n : ℕ) : ℝ := 4 * ((dyadic n) ^ 2)⁻¹

private theorem dyadic_pos (n : ℕ) : 0 < dyadic n := pow_pos (by norm_num) _
private theorem dyadic_le_one (n : ℕ) : dyadic n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

private theorem weight_nonneg (n : ℕ) : 0 ≤ weight n :=
  mul_nonneg (by norm_num) (inv_nonneg.mpr (sq_nonneg _))

private theorem weight_read (n : ℕ) : ((dyadic (n + 1)) ^ 2)⁻¹ = weight n := by
  have h : dyadic (n + 1) = dyadic n / 2 := by
    rw [dyadic, pow_succ]
    ring
  rw [h]
  change ((dyadic n / 2) ^ 2)⁻¹ = 4 * ((dyadic n) ^ 2)⁻¹
  generalize dyadic n = a at *
  by_cases ha : a = 0
  · simp [ha]
  field_simp
  norm_num

private theorem weight_mass (n : ℕ) : weight n * (capConstant * dyadic n ^ 3) =
    4 * capConstant * dyadic n := by
  have hn := (dyadic_pos n).ne'
  change 4 * ((dyadic n) ^ 2)⁻¹ * (capConstant * dyadic n ^ 3) = _
  generalize dyadic n = a at *
  field_simp

private def capTerm (x : S) (n : ℕ) : S → ℝ≥0∞ :=
  (cap x (dyadic n)).indicator (fun _ => ENNReal.ofReal (weight n))

private theorem capTerm_measurable (x : S) (n : ℕ) : Measurable (capTerm x n) :=
  measurable_const.indicator (cap_measurable x _)

private theorem capTerm_int_bound (x : S) (n : ℕ) :
    (∫⁻ y, capTerm x n y ∂σ) ≤ ENNReal.ofReal (4 * capConstant * dyadic n) := by
  rw [capTerm, lintegral_indicator_const (cap_measurable x _)]
  calc
    _ ≤ ENNReal.ofReal (weight n) * ENNReal.ofReal (capConstant * dyadic n ^ 3) :=
      mul_le_mul_of_nonneg_left (cap_bound x _ (dyadic_pos n) (dyadic_le_one n)) zero_le
    _ = _ := by rw [← ENNReal.ofReal_mul (weight_nonneg n), weight_mass]

private abbrev kernel (x y : S) : ℝ := ((angle x y) ^ 2)⁻¹

private theorem kernel_nonneg (x y : S) : 0 ≤ kernel x y := inv_nonneg.mpr (sq_nonneg _)

private theorem kernel_measurable (x : S) : Measurable (kernel x) := by
  have hin : Continuous (fun y : S => inner ℝ (x : X) (y : X)) :=
    continuous_const.inner continuous_subtype_val
  have ha : Continuous (angle x) := Real.continuous_arccos.comp hin
  exact (ha.pow 2).measurable.inv

private theorem kernel_majorant (x y : S) :
    ENNReal.ofReal (kernel x y) ≤ 1 + ∑' n, capTerm x n y := by
  by_cases hz : chord x y = 0
  · have hxy : x = y := Subtype.ext (dist_eq_zero.mp hz)
    subst y
    have hInner : inner ℝ (x : X) (x : X) = 1 := by
      rw [real_inner_self_eq_norm_sq, sphere_norm]
      norm_num
    simp only [kernel, angle, hInner, Real.arccos_one, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      inv_zero, ENNReal.ofReal_zero, zero_le]
  have hChord : 0 < chord x y := lt_of_le_of_ne dist_nonneg (Ne.symm hz)
  have hAngle : 0 < angle x y := hChord.trans_le (chord_le_angle x y)
  by_cases hNear : chord x y ≤ 1
  · obtain ⟨n, hb, ha⟩ := exists_nat_pow_near_of_lt_one hChord hNear
      (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
    have hD : dyadic (n + 1) ≤ angle x y := hb.le.trans (chord_le_angle x y)
    have hInv : kernel x y ≤ ((dyadic (n + 1)) ^ 2)⁻¹ :=
      (inv_le_inv₀ (pow_pos hAngle _) (pow_pos (dyadic_pos _) _)).mpr
        (pow_le_pow_left₀ (dyadic_pos _).le hD 2)
    have hMem : y ∈ cap x (dyadic n) := ha
    calc
      _ ≤ ENNReal.ofReal (weight n) := by rw [← weight_read]; exact ENNReal.ofReal_le_ofReal hInv
      _ = capTerm x n y := by rw [capTerm, indicator_of_mem hMem]
      _ ≤ ∑' k, capTerm x k y := ENNReal.le_tsum (f := fun k => capTerm x k y) n
      _ ≤ _ := le_add_of_nonneg_left zero_le
  · have hFar : 1 ≤ angle x y := (le_of_lt (lt_of_not_ge hNear)).trans (chord_le_angle x y)
    have hk : kernel x y ≤ 1 := by
      have hs : (1 : ℝ) ≤ angle x y ^ (2 : ℕ) := by
        simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hFar 2
      simpa only [inv_one] using (inv_le_inv₀ (pow_pos hAngle 2) zero_lt_one).mpr hs
    have he : ENNReal.ofReal (kernel x y) ≤ 1 := by
      simpa using ENNReal.ofReal_le_ofReal hk
    exact he.trans (le_add_of_nonneg_right zero_le)

private theorem dyadic_total :
    (∑' n, ENNReal.ofReal (4 * capConstant * dyadic n)) = ENNReal.ofReal (8 * capConstant) := by
  have h : HasSum dyadic (2 : ℝ) := by
    have h₂ := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)
    norm_num at h₂
    exact h₂
  have h' : HasSum (fun n => 4 * capConstant * dyadic n) (8 * capConstant) := by
    convert h.mul_left (4 * capConstant) using 1
    ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n =>
    mul_nonneg (by positivity) (dyadic_pos n).le)
    h'.summable, h'.tsum_eq]

private theorem kernel_lintegral (x : S) :
    (∫⁻ y, ENNReal.ofReal (kernel x y) ∂σ) ≤ σ univ + ENNReal.ofReal (8 * capConstant) := by
  calc
    _ ≤ ∫⁻ y, 1 + ∑' n, capTerm x n y ∂σ := lintegral_mono (kernel_majorant x)
    _ = σ univ + ∑' n, ∫⁻ y, capTerm x n y ∂σ := by
      rw [lintegral_add_left (measurable_const : Measurable (fun _ : S => (1 : ℝ≥0∞))),
        lintegral_const, one_mul, lintegral_tsum (fun n => (capTerm_measurable x n).aemeasurable)]
    _ ≤ σ univ + ENNReal.ofReal (8 * capConstant) := by
      rw [← dyadic_total]
      exact add_le_add_right (ENNReal.tsum_le_tsum (capTerm_int_bound x)) _

private theorem kernel_integral (x : S) :
    Integrable (kernel x) σ ∧ (∫ y, kernel x y ∂σ) ≤ (σ univ).toReal + 8 * capConstant := by
  have hN : 0 ≤ᵐ[σ] kernel x := ae_of_all _ (kernel_nonneg x)
  have hm := (kernel_measurable x).aestronglyMeasurable (μ := σ)
  have hBound := kernel_lintegral x
  have hSt : σ univ ≠ ∞ := measure_ne_top _ _
  have hFin : σ univ + ENNReal.ofReal (8 * capConstant) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hSt, ENNReal.ofReal_ne_top⟩
  have hI : Integrable (kernel x) σ :=
    (lintegral_ofReal_ne_top_iff_integrable hm hN).mp (ne_top_of_le_ne_top hFin hBound)
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hN hm]
  have h := ENNReal.toReal_mono hFin hBound
  rwa [ENNReal.toReal_add hSt ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h


theorem the_same_original_sphere_trace_has_its_actual_chord_cap_kernel :
  let E4 := S4StereographicMetric.E4
  let S := ↥(Metric.sphere (0 : E4) 1)
  let σ : Measure S := (volume : Measure E4).toSphere
  let chord := fun (x y : S) => dist (x : E4) (y : E4)
  let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
  (∀ x y : S, chord x y ≤ dS x y) ∧
  ∃ C : ℝ, 0 < C ∧
    (∀ (x : S) (r : ℝ), 0 < r → r ≤ 1 →
      σ {y : S | chord x y ≤ r} ≤ ENNReal.ofReal (C * r ^ 3)) ∧
    ∀ x : S,
      Integrable (fun y : S => ((dS x y) ^ 2)⁻¹) σ ∧
      (∫ y : S, ((dS x y) ^ 2)⁻¹ ∂σ) ≤ C := by
  dsimp only
  refine ⟨chord_le_angle, (σ univ).toReal + 9 * capConstant + 1, ?_, ?_, ?_⟩
  · positivity
  · intro x r h0 h1
    refine (cap_bound x r h0 h1).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hc : 0 ≤ capConstant := by positivity
    linarith only [hc, ENNReal.toReal_nonneg (a := σ univ)]
  · intro x
    obtain ⟨hInt, hBound⟩ := kernel_integral x
    refine ⟨hInt, hBound.trans ?_⟩
    have hc : 0 ≤ capConstant := by positivity
    linarith only [hc]

#print axioms the_same_original_sphere_trace_has_its_actual_chord_cap_kernel

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereTraceHasItsActualChordCapKernel

