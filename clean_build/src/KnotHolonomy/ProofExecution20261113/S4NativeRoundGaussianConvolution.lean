import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

noncomputable section

open MeasureTheory Set Filter
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped InnerProductSpace Topology NNReal ENNReal BigOperators
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4NativeRoundGaussianConvolution

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B634:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_70102e4b4771_B634_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B634" then
    IO.FS.withFile "B634_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev roundAngle (x y : S4) : ℝ := InnerProductGeometry.angle (x : E5) (y : E5)

private def gaussian (a : ℝ) (x y : S4) : ℝ := Real.exp (-(roundAngle x y ^ 2) / a)

private theorem sphere_norm (x : S4) : ‖(x : E5)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using x.property

private theorem angle_eq_acos (x y : S4) :
    roundAngle x y = Real.arccos (inner ℝ (x : E5) (y : E5)) := by
  simp only [roundAngle, InnerProductGeometry.angle, sphere_norm, mul_one, div_one]

private theorem chord_le_angle (x y : S4) : dist x y ≤ roundAngle x y := by
  let θ := roundAngle x y
  have hθ₀ : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
  have hθπ : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  have hCos : Real.cos θ = inner ℝ (x : E5) (y : E5) := by
    simpa only [sphere_norm, mul_one, div_one] using
      InnerProductGeometry.cos_angle (x : E5) (y : E5)
  have hDouble : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    exact Real.cos_two_mul_eq_one_sub (θ / 2)
  have hSq : dist x y ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    change ‖(x : E5) - (y : E5)‖ ^ 2 = _
    rw [norm_sub_sq_real, sphere_norm, sphere_norm, ← hCos, hDouble]
    ring
  have hs : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hChord : dist x y = 2 * Real.sin (θ / 2) :=
    (sq_eq_sq₀ dist_nonneg (mul_nonneg (by norm_num) hs)).mp hSq
  rw [hChord]
  linarith [Real.sin_le (show 0 ≤ θ / 2 by positivity)]

private theorem continuous_angle : Continuous (fun p : S4 × S4 => roundAngle p.1 p.2) := by
  have hx : Continuous (fun p : S4 × S4 => (p.1 : E5)) :=
    continuous_subtype_val.comp continuous_fst
  have hy : Continuous (fun p : S4 × S4 => (p.2 : E5)) :=
    continuous_subtype_val.comp continuous_snd
  convert Real.continuous_arccos.comp (hx.inner hy) using 1
  exact funext fun p => angle_eq_acos p.1 p.2

private theorem gaussian_pos (a : ℝ) (x y : S4) : 0 < gaussian a x y :=
  Real.exp_pos _

private theorem gaussian_le_one (a : ℝ) (ha : 0 < a) (x y : S4) : gaussian a x y ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ha.le)

private theorem gaussian_continuous_left (a : ℝ) (y : S4) :
    Continuous (fun x => gaussian a x y) := by
  have hθ := continuous_angle.comp (continuous_id.prodMk (continuous_const (y := y)))
  exact (((hθ.pow 2).neg).div_const a).rexp

private theorem gaussian_continuous_right (a : ℝ) (x : S4) :
    Continuous (gaussian a x) := by
  have hθ := continuous_angle.comp ((continuous_const (y := x)).prodMk continuous_id)
  exact (((hθ.pow 2).neg).div_const a).rexp

private theorem summands_scaled (x y : Fin 4 → ℝ) (d₁ d₂ : ℝ) :
    (∑ i : Fin 4, (2 * x i / d₁) * (2 * y i / d₂)) =
      4 * (∑ i : Fin 4, x i * y i) / (d₁ * d₂) := by
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem reflection_products (x y : E4) (i : Fin 4) :
    reflection x i * reflection y i = x i * y i := by
  by_cases hi : i = 0 <;> simp [reflection, hi]

private theorem stereo_inner (c : Bool) (x y : E4) :
    inner ℝ (sigma c x) (sigma c y) =
      ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) + 4 * inner ℝ x y) /
        (denominator x * denominator y) := by
  have hd₁ : denominator x ≠ 0 := (denominator_positive x).ne'
  have hd₂ : denominator y ≠ 0 := (denominator_positive y).ne'
  cases c
  · simp only [sigma, Bool.false_eq_true, ite_false, sigmaZero, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ (n := 4), Fin.cases_zero, Fin.cases_succ]
    simp_rw [mul_comm (2 * y _ / _) (2 * x _ / _), mul_comm (y _) (x _)]
    rw [summands_scaled]
    field_simp [hd₁, hd₂]
  · simp only [sigma, ite_true, sigmaInfinity, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ (n := 4), Fin.cases_zero, Fin.cases_succ]
    simp_rw [mul_comm (2 * reflection y _ / _) (2 * reflection x _ / _), mul_comm (y _) (x _)]
    rw [summands_scaled]
    simp_rw [reflection_products]
    field_simp [hd₁, hd₂]
    ring

private theorem stereo_chord_sq (c : Bool) (x y : E4) :
    dist (sphereMap c x) (sphereMap c y) ^ 2 =
      4 * dist x y ^ 2 / (denominator x * denominator y) := by
  have hx : ‖sigma c x‖ = 1 := sphere_norm (sphereMap c x)
  have hy : ‖sigma c y‖ = 1 := sphere_norm (sphereMap c y)
  change ‖sigma c x - sigma c y‖ ^ 2 = _
  rw [dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, hx, hy, stereo_inner]
  have hdx : 1 + ‖x‖ ^ 2 ≠ 0 := (denominator_positive x).ne'
  have hdy : 1 + ‖y‖ ^ 2 ≠ 0 := (denominator_positive y).ne'
  unfold denominator
  field_simp [hdx, hdy]
  ring

private theorem chord_controls_chart (c : Bool) {x y : E4}
    (hx : x ∈ Metric.closedBall (0 : E4) 1) (hy : y ∈ Metric.closedBall (0 : E4) 1) :
    dist x y ≤ dist (sphereMap c x) (sphereMap c y) := by
  have hden {z : E4} (hz : z ∈ Metric.closedBall (0 : E4) 1) : denominator z ≤ 2 := by
    have hnorm : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have hsq : ‖z‖ ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg z) hnorm 2
    unfold denominator
    linarith
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [stereo_chord_sq]
  apply (le_div_iff₀ (mul_pos (denominator_positive x) (denominator_positive y))).2
  have hd : denominator x * denominator y ≤ 4 :=
    (mul_le_mul (hden hx) (hden hy) (denominator_positive y).le (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg (dist x y))]

run_cmd recordBoundary "ANGLE_AND_EXACT_STEREOGRAPHIC_CHORD"

private theorem shifted_gaussian4 (a : ℝ) (ha : 0 < a) (p : E4) :
    Integrable (fun q : E4 => Real.exp (-(‖q-p‖ ^ 2) / (4*a))) (volume : Measure E4) ∧
      (∫ q : E4, Real.exp (-(‖q-p‖ ^ 2) / (4*a))) = (4 * Real.pi) ^ 2 * a ^ 2 := by
  let b : ℝ := 1 / (4*a)
  have hb : 0 < b := by dsimp [b]; positivity
  let φ : E4 → ℝ := fun q => Real.exp (-b * ‖q‖ ^ 2)
  have hComplex : Integrable (fun q : E4 => (φ q : ℂ)) (volume : Measure E4) := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := E4) (b := (b : ℂ)) (show 0 < (b : ℂ).re from hb) (0 : ℂ) (0 : E4)
    simpa only [φ, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow,
      zero_mul, add_zero] using h
  have hBase : Integrable φ (volume : Measure E4) := by
    simpa only [Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.integrable_comp hComplex
  have hInt := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E4) hb
  have hDim : Module.finrank ℝ E4 = 4 := @finrank_euclideanSpace_fin ℝ _ 4
  have hIntegral : (∫ q : E4, φ q) = (Real.pi / b) ^ (2 : ℕ) := by
    simpa only [φ, hDim, Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num, Real.rpow_two] using hInt
  have hShift : (fun q : E4 => Real.exp (-(‖q-p‖ ^ 2) / (4*a))) = fun q => φ (q + (-p)) := by
    funext q
    change Real.exp (-(‖q - p‖ ^ 2) / (4*a)) = Real.exp (-b * ‖q + (-p)‖ ^ 2)
    rw [← sub_eq_add_neg]
    congr 1
    dsimp [b]
    ring
  rw [hShift]
  refine ⟨(measurePreserving_add_right (volume : Measure E4) (-p)).integrable_comp_of_integrable hBase, ?_⟩
  rw [integral_add_right_eq_self φ (-p), hIntegral]
  have hb' : Real.pi / b = (4 * Real.pi) * a := by
    dsimp [b]
    field_simp [ha.ne']
  rw [hb', mul_pow]

run_cmd recordBoundary "FOUR_DIMENSIONAL_SHIFTED_GAUSSIAN"

private def hemisphere (c : Bool) : Set S4 :=
  if c then {p | (p : E5) 0 < 0} else {p | 0 ≤ (p : E5) 0}

private theorem hemisphere_measurable (c : Bool) : MeasurableSet (hemisphere c) := by
  have h : Continuous (fun p : S4 => (p : E5) 0) :=
    (PiLp.proj 2 (fun _ : Fin 5 => ℝ) 0 : E5 →L[ℝ] ℝ).cont.comp continuous_subtype_val
  cases c
  · exact measurableSet_le measurable_const h.measurable
  · exact measurableSet_lt h.measurable measurable_const

private theorem hemisphere_chart_near (c : Bool) (x : E4)
    (hx : sphereMap c x ∈ hemisphere c) : x ∈ Metric.closedBall (0 : E4) 1 := by
  have hd := denominator_positive x
  have hsq : ‖x‖ ^ 2 ≤ 1 := by
    cases c
    · change 0 ≤ (1 - ‖x‖ ^ 2) / denominator x at hx
      have h := (le_div_iff₀ hd).mp hx
      linarith
    · change (‖x‖ ^ 2 - 1) / denominator x < 0 at hx
      have h := (div_lt_iff₀ hd).mp hx
      linarith
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by simpa using hsq)

private theorem density_le_sixteen (x : E4) : conformalFactor x ^ 4 ≤ 16 := by
  have hz : conformalFactor x ≤ 2 := by
    unfold conformalFactor
    apply (div_le_iff₀ (denominator_positive x)).mpr
    unfold denominator
    nlinarith only [sq_nonneg (‖x‖)]
  calc
    conformalFactor x ^ 4 ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (conformalFactor_positive x).le hz 4
    _ = 16 := by norm_num

private theorem mass_on_hemisphere (a : ℝ) (ha : 0 < a) (p : S4) (c : Bool) :
    (∫ z, (hemisphere c).indicator (gaussian a p) z ∂S4RoundVolume.roundVolume) ≤
      16 * ((4 * Real.pi) ^ 2 * a ^ 2) := by
  let unitBall := Metric.closedBall (0 : E4) 1
  have hMap : Continuous (sphereMap c) := (sphereMap_smooth c 0).continuous
  have hdist : Continuous (fun x : E4 => dist (sphereMap c x) p) := hMap.dist continuous_const
  have hBall : IsCompact unitBall := isCompact_closedBall _ _
  have hnonempty : unitBall.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨q, hq, hNear⟩ := hBall.exists_isMinOn hnonempty hdist.continuousOn
  let φ : E4 → ℝ := fun x => Real.exp (-(‖x-q‖ ^ 2) / (4*a))
  obtain ⟨hφI, hφ⟩ := shifted_gaussian4 a ha q
  let f : S4 → ℝ := (hemisphere c).indicator (gaussian a p)
  have hMeas : Measurable f :=
    (gaussian_continuous_right a p).measurable.indicator (hemisphere_measurable c)
  have hNonneg (x : E4) : 0 ≤ conformalFactor x ^ 4 * f (sphereMap c x) :=
    mul_nonneg (pow_nonneg (conformalFactor_positive x).le 4)
      (Set.indicator_nonneg (fun z _ => (gaussian_pos a p z).le) _)
  have hDom (x : E4) : conformalFactor x ^ 4 * f (sphereMap c x) ≤ 16 * φ x := by
    by_cases hx : sphereMap c x ∈ hemisphere c
    · have hxBall := hemisphere_chart_near c x hx
      have hMin : dist (sphereMap c q) p ≤ dist (sphereMap c x) p := hNear hxBall
      have hdistBound : ‖x-q‖ ≤ 2 * roundAngle p (sphereMap c x) := by
        rw [← dist_eq_norm]
        have h₁ := chord_controls_chart c hxBall hq
        have h₂ := dist_triangle (sphereMap c x) p (sphereMap c q)
        have h₃ : dist (sphereMap c x) p ≤ roundAngle p (sphereMap c x) := by
          rw [dist_comm]
          exact chord_le_angle p (sphereMap c x)
        have h₄ : dist p (sphereMap c q) ≤ dist (sphereMap c x) p := by
          rw [dist_comm]
          exact hMin
        linarith
      have hSq : ‖x-q‖ ^ 2 ≤ 4 * roundAngle p (sphereMap c x) ^ 2 := by
        calc
          _ ≤ (2 * roundAngle p (sphereMap c x)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hdistBound 2
          _ = _ := by ring
      have hExp : gaussian a p (sphereMap c x) ≤ φ x := by
        apply Real.exp_le_exp.mpr
        apply (le_div_iff₀ (show 0 < 4*a by positivity)).mpr
        rw [show -(roundAngle p (sphereMap c x) ^ 2) / a * (4*a) =
          -(4 * roundAngle p (sphereMap c x) ^ 2) by field_simp [ha.ne']]
        linarith
      rw [show f (sphereMap c x) = gaussian a p (sphereMap c x) from Set.indicator_of_mem hx _]
      exact mul_le_mul (density_le_sixteen x) hExp (gaussian_pos a p _).le (by norm_num)
    · rw [show f (sphereMap c x) = 0 from Set.indicator_of_notMem hx _, mul_zero]
      exact mul_nonneg (by norm_num) (Real.exp_pos _).le
  change (∫ z, f z ∂S4RoundVolume.roundVolume) ≤ _
  rw [(S4OutwardRoundVolumeMeasure.roundVolume_stereographic_integral c).2 f hMeas]
  calc
    _ ≤ ∫ x : E4, 16 * φ x := integral_mono_of_nonneg (Eventually.of_forall hNonneg)
      (hφI.const_mul 16) (Eventually.of_forall hDom)
    _ = _ := by rw [integral_const_mul, hφ]

private theorem mass_round_gaussian (a : ℝ) (ha : 0 < a) (p : S4) :
    Integrable (gaussian a p) S4RoundVolume.roundVolume ∧
      (∫ z, gaussian a p z ∂S4RoundVolume.roundVolume) ≤ (32 * (4 * Real.pi) ^ 2) * a ^ 2 := by
  let _ : IsFiniteMeasure S4RoundVolume.roundVolume :=
    S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  have hInt : Integrable (gaussian a p) S4RoundVolume.roundVolume := by
    refine (integrable_const (1 : ℝ)).mono' (gaussian_continuous_right a p).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussian_pos a p z).le]
      exact gaussian_le_one a ha p z
  refine ⟨hInt, ?_⟩
  let f₀ := (hemisphere false).indicator (gaussian a p)
  let f₁ := (hemisphere true).indicator (gaussian a p)
  have h₀ : Integrable f₀ S4RoundVolume.roundVolume :=
    hInt.indicator (hemisphere_measurable false)
  have h₁ : Integrable f₁ S4RoundVolume.roundVolume :=
    hInt.indicator (hemisphere_measurable true)
  have hSum : (gaussian a p) = fun z => f₀ z + f₁ z := by
    funext z
    by_cases h : 0 ≤ (z : E5) 0
    · have h' : ¬ (z : E5) 0 < 0 := not_lt_of_ge h
      simp [f₀, f₁, hemisphere, h, h']
    · have h' : (z : E5) 0 < 0 := lt_of_not_ge h
      simp [f₀, f₁, hemisphere, h, h']
  rw [hSum, integral_add h₀ h₁]
  have hA : (∫ z, f₀ z ∂S4RoundVolume.roundVolume) ≤ 16 * ((4 * Real.pi) ^ 2 * a ^ 2) :=
    mass_on_hemisphere a ha p false
  have hB : (∫ z, f₁ z ∂S4RoundVolume.roundVolume) ≤ 16 * ((4 * Real.pi) ^ 2 * a ^ 2) :=
    mass_on_hemisphere a ha p true
  calc
    _ ≤ 16 * ((4 * Real.pi) ^ 2 * a ^ 2) + 16 * ((4 * Real.pi) ^ 2 * a ^ 2) :=
      add_le_add hA hB
    _ = _ := by ring

run_cmd recordBoundary "SAME_B212_MEASURE_ONE_GAUSSIAN_MASS"

private theorem weighted_angle_bound {c s t A B D : ℝ}
    (hc : 0 < c) (hs : 0 < s) (ht : 0 < t)
    (hD : 0 ≤ D) (hTriangle : D ≤ A+B) :
    D ^ 2 / (c*(s+t)) ≤ A ^ 2 / (c*s) + B ^ 2 / (c*t) := by
  have hPos : 0 < c*(s+t) := mul_pos hc (add_pos hs ht)
  have hSquare : D ^ 2 ≤ (A+B) ^ 2 := pow_le_pow_left₀ hD hTriangle 2
  have hIdentity :
      (A ^ 2 / (c*s) + B ^ 2 / (c*t)) * (c*(s+t)) - (A+B) ^ 2 =
        (t*A-s*B) ^ 2 / (s*t) := by
    field_simp [hc.ne', hs.ne', ht.ne']
    ring
  apply (div_le_iff₀ hPos).mpr
  linarith only [hIdentity, hSquare, div_nonneg (sq_nonneg (t*A-s*B)) (mul_nonneg hs.le ht.le)]

private theorem gaussian_convolution_bound (c s t : ℝ) (x y : S4)
    (hc : 0 < c) (hs : 0 < s) (ht : 0 < t) :
    Integrable (fun z => gaussian (c*s) x z * gaussian (c*t) z y) S4RoundVolume.roundVolume ∧
      (∫ z, gaussian (c*s) x z * gaussian (c*t) z y ∂S4RoundVolume.roundVolume) ≤
       (16 * (32 * (4 * Real.pi) ^ 2) * c ^ 2) * (s*t/(s+t)) ^ 2 *
        gaussian (2*c*(s+t)) x y := by
  let _ : IsFiniteMeasure S4RoundVolume.roundVolume :=
    S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  have hCont : Continuous (fun z => gaussian (c*s) x z * gaussian (c*t) z y) :=
    (gaussian_continuous_right (c*s) x).mul (gaussian_continuous_left (c*t) y)
  have hInt : Integrable (fun z => gaussian (c*s) x z * gaussian (c*t) z y)
      S4RoundVolume.roundVolume := by
    refine (integrable_const (1 : ℝ)).mono' hCont.aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussian_pos _ _ _).le (gaussian_pos _ _ _).le)]
      simpa only [one_mul] using mul_le_mul (gaussian_le_one _ (mul_pos hc hs) _ _)
        (gaussian_le_one _ (mul_pos hc ht) _ _) (gaussian_pos _ _ _).le (by norm_num : (0 : ℝ) ≤ 1)
  refine ⟨hInt, ?_⟩
  let u := min s t
  let p : S4 := if s ≤ t then x else y
  have hu : 0 < u := lt_min hs ht
  have hShort (z : S4) :
      roundAngle p z ^ 2 / (c*u) ≤
        roundAngle x z ^ 2 / (c*s) + roundAngle z y ^ 2 / (c*t) := by
    by_cases h : s ≤ t
    · simp only [p, u, ite_eq_left h, min_eq_left h]
      exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (mul_nonneg hc.le ht.le))
    · have h' : t ≤ s := le_of_lt (lt_of_not_ge h)
      simp only [p, u, ite_eq_right h, min_eq_right h', InnerProductGeometry.angle_comm (y : E5) (z : E5)]
      exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (mul_nonneg hc.le hs.le))
  let centerFactor : ℝ := gaussian (2*c*(s+t)) x y
  have hPointwise (z : S4) : gaussian (c*s) x z * gaussian (c*t) z y ≤
      centerFactor * gaussian (2*c*u) p z := by
    have hLong := weighted_angle_bound hc hs ht (InnerProductGeometry.angle_nonneg (x : E5) (y : E5))
      (InnerProductGeometry.angle_le_angle_add_angle (x : E5) (z : E5) (y : E5))
    have hArithmetic :
        -(roundAngle x z ^ 2) / (c*s) + -(roundAngle z y ^ 2) / (c*t) ≤
          -(roundAngle x y ^ 2 / (c*(s+t)) + roundAngle p z ^ 2 / (c*u)) / 2 := by
      rw [neg_div, neg_div]
      linarith only [hLong, hShort z]
    have hSplit :
        -(roundAngle x y ^ 2 / (c*(s+t)) + roundAngle p z ^ 2 / (c*u)) / 2 =
          -(roundAngle x y ^ 2) / (2*c*(s+t)) + -(roundAngle p z ^ 2) / (2*c*u) := by
      field_simp [hc.ne', hu.ne', (add_pos hs ht).ne']
      ring
    simp only [centerFactor, gaussian, ← Real.exp_add, ← hSplit]
    exact Real.exp_le_exp.mpr hArithmetic
  have hU : u ≤ 2 * (s*t/(s+t)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (add_pos hs ht)).mpr
    by_cases h : s ≤ t
    · rw [show u = s from min_eq_left h]
      nlinarith only [mul_le_mul_of_nonneg_left h hs.le]
    · have h' : t ≤ s := le_of_lt (lt_of_not_ge h)
      rw [show u = t from min_eq_right h']
      nlinarith only [mul_le_mul_of_nonneg_left h' ht.le]
  have hScale : (2*c*u)^2 ≤ (4*c*(s*t/(s+t)))^2 := by
    apply pow_le_pow_left₀ (by positivity) _ 2
    calc
      2*c*u ≤ (2*c)*(2*(s*t/(s+t))) :=
        mul_le_mul_of_nonneg_left hU (by positivity)
      _ = _ := by ring
  obtain ⟨hOneInt, hOne⟩ := mass_round_gaussian (2*c*u) (by positivity) p
  have hFactor : 0 ≤ centerFactor := (gaussian_pos _ _ _).le
  have hConst : 0 ≤ (32 * (4 * Real.pi) ^ 2 : ℝ) := by positivity
  calc
    _ ≤ ∫ z, centerFactor * gaussian (2*c*u) p z ∂S4RoundVolume.roundVolume :=
      integral_mono hInt (hOneInt.const_mul centerFactor) hPointwise
    _ = centerFactor * (∫ z, gaussian (2*c*u) p z ∂S4RoundVolume.roundVolume) :=
      integral_const_mul _ _
    _ ≤ centerFactor * ((32 * (4 * Real.pi) ^ 2) * (2*c*u)^2) :=
      mul_le_mul_of_nonneg_left hOne hFactor
    _ ≤ centerFactor * ((32 * (4 * Real.pi) ^ 2) * (4*c*(s*t/(s+t)))^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hScale hConst) hFactor
    _ = _ := by change centerFactor * _ = _ * centerFactor; ring

run_cmd recordBoundary "WEIGHTED_TWO_TIME_CONVOLUTION"

theorem original_round_volume_has_uniform_gaussian_mass_and_convolution :
    let d := fun (x y : S4) => InnerProductGeometry.angle (x : E5) (y : E5)
    let G := fun (a : ℝ) (x y : S4) => Real.exp (-(d x y ^ 2) / a)
    let μ := S4RoundVolume.roundVolume
    (∀ x y : S4, d x y = Real.arccos (inner ℝ (x : E5) (y : E5)) ∧
      dist x y ≤ d x y ∧ d x y = d y x) ∧
    (∀ x z y : S4, d x y ≤ d x z + d z y) ∧
    Continuous (fun p : S4 × S4 => d p.1 p.2) ∧
    ∃ C : ℝ, 0 < C ∧
      (∀ (a : ℝ) (x : S4), 0 < a →
        Integrable (fun z => G a x z) μ ∧ (∫ z, G a x z ∂μ) ≤ C * a ^ 2) ∧
      ∀ (c s t : ℝ) (x y : S4), 0 < c → 0 < s → 0 < t →
        Integrable (fun z => G (c * s) x z * G (c * t) z y) μ ∧
        (∫ z, G (c * s) x z * G (c * t) z y ∂μ) ≤
          (16 * C * c ^ 2) * (s * t / (s + t)) ^ 2 * G (2 * c * (s + t)) x y := by
  intro d G μ
  refine ⟨?_, ?_, continuous_angle, 32 * (4 * Real.pi) ^ 2, by positivity,
    (fun a x ha => mass_round_gaussian a ha x), gaussian_convolution_bound⟩
  · intro x y
    exact ⟨angle_eq_acos x y, chord_le_angle x y, InnerProductGeometry.angle_comm _ _⟩
  · intro x z y
    exact InnerProductGeometry.angle_le_angle_add_angle (x : E5) (z : E5) (y : E5)

run_cmd recordBoundary "SAME_ROUND_GAUSSIAN_THEOREM_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeRoundGaussianConvolution
