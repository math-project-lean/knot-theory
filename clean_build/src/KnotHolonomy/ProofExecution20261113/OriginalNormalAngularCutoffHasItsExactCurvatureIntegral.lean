import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Interval _root_.Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalAngularCutoffHasItsExactCurvatureIntegral

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B833:{stage}:NOT_PASS {stamp}"
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_27225e096e9b_B833_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Plane := ℝ × ℝ

private def radius (x : Plane) : ℝ := Real.sqrt (x.1 ^ 2 + x.2 ^ 2)
private def punctured : Set Plane := ({(0 : Plane)} : Set Plane)ᶜ
private def eta₁ (χ : ℝ → ℝ) (x : Plane) : ℝ := -x.2 * χ (radius x) / (radius x)^2
private def eta₂ (χ : ℝ → ℝ) (x : Plane) : ℝ := x.1 * χ (radius x) / (radius x)^2
private def curvature (χ : ℝ → ℝ) (x : Plane) : ℝ := deriv χ (radius x) / radius x

private theorem squares_pos (x : Plane) (hx : x ≠ 0) : 0 < x.1 ^ 2 + x.2 ^ 2 := by
  by_contra! h
  have h₁ : x.1 ^ 2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  have h₂ : x.2 ^ 2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  apply hx
  exact Prod.ext (by simpa using h₁) (by simpa using h₂)

private theorem radius_pos (x : Plane) (hx : x ≠ 0) : 0 < radius x :=
  Real.sqrt_pos.2 (squares_pos x hx)

private theorem radius_sq (x : Plane) : radius x ^ 2 = x.1 ^ 2 + x.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

@[simp] private theorem radius_zero : radius (0 : Plane) = 0 := by simp [radius]

private theorem continuous_radius : Continuous radius :=
  Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))

private theorem smooth_radius : ContDiffOn ℝ ∞ radius punctured := by
  have h : ContDiff ℝ ∞ (fun x : Plane => x.1 ^ 2 + x.2 ^ 2) := by fun_prop
  exact h.contDiffOn.sqrt (fun x hx => (squares_pos x hx).ne')

private def radiusDerivative (x : Plane) : Plane →L[ℝ] ℝ :=
  (radius x)⁻¹ • (x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem radiusDerivative_apply (x v : Plane) :
    radiusDerivative x v = (x.1 * v.1 + x.2 * v.2) / radius x := by
  simp [radiusDerivative, div_eq_inv_mul, mul_add]

private theorem hasFDerivAt_radius (x : Plane) (hx : x ≠ 0) :
    HasFDerivAt radius (radiusDerivative x) x := by
  have h₁ : HasFDerivAt (@Prod.fst ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) x := hasFDerivAt_fst
  have h₂ : HasFDerivAt (@Prod.snd ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
  convert ((h₁.pow 2).add (h₂.pow 2)).sqrt (squares_pos x hx).ne' using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    rw [radiusDerivative_apply]
    change _ = (1 / (2 * radius x)) * ((2 • x.1 ^ (2 - 1 : ℕ)) * v.1 +
      (2 • x.2 ^ (2 - 1 : ℕ)) * v.2)
    norm_num
    field_simp [(radius_pos x hx).ne']

private theorem eta_smooth (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    ContDiffOn ℝ ∞ (eta₁ χ) punctured ∧ ContDiffOn ℝ ∞ (eta₂ χ) punctured := by
  have hc : ContDiffOn ℝ ∞ (fun x => χ (radius x)) punctured :=
    hχ.comp_contDiffOn smooth_radius
  have hn (x : Plane) (hx : x ∈ punctured) : radius x ^ 2 ≠ 0 :=
    pow_ne_zero _ (radius_pos x hx).ne'
  have hs : ContDiffOn ℝ ∞ (fun x => radius x ^ 2) punctured := smooth_radius.pow _
  have hf : ContDiffOn ℝ ∞ (@Prod.fst ℝ ℝ) punctured := contDiff_fst.contDiffOn
  have hg : ContDiffOn ℝ ∞ (@Prod.snd ℝ ℝ) punctured := contDiff_snd.contDiffOn
  exact ⟨(hg.neg.mul hc).div hs hn, (hf.mul hc).div hs hn⟩

private theorem eta_values_and_curl (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (x : Plane)
    (hx : x ≠ 0) :
    eta₁ χ x * x.1 + eta₂ χ x * x.2 = 0 ∧
    eta₁ χ x * (-x.2) + eta₂ χ x * x.1 = χ (radius x) ∧
    fderiv ℝ (eta₂ χ) x (1, 0) - fderiv ℝ (eta₁ χ) x (0, 1) = curvature χ x := by
  let t := radius x
  have ht : t ≠ 0 := (radius_pos x hx).ne'
  have hsq : t ^ 2 = x.1 ^ 2 + x.2 ^ 2 := radius_sq x
  refine ⟨?_, ?_, ?_⟩
  · change (-x.2 * χ t / t^2) * x.1 + (x.1 * χ t / t^2) * x.2 = 0
    field_simp [ht]
    ring
  · change (-x.2 * χ t / t^2) * (-x.2) + (x.1 * χ t / t^2) * x.1 = χ t
    field_simp [ht]
    rw [hsq]
    ring
  · let w : ℝ → ℝ := fun u => χ u / u^2
    let w' := (deriv χ t * t^2 - χ t * (2 * t)) / (t^2)^2
    have hden : HasDerivAt (fun u : ℝ => u^2) (2 * t) t := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using hasDerivAt_pow 2 t
    have hw : HasDerivAt w w' t :=
      ((hχ.differentiable (by simp) t).hasDerivAt.div hden (pow_ne_zero _ ht))
    have hwr : HasFDerivAt (fun y => w (radius y)) (w' • radiusDerivative x) x :=
      hw.comp_hasFDerivAt_of_eq x (hasFDerivAt_radius x hx) rfl
    have h₁ : HasFDerivAt (@Prod.fst ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) x := hasFDerivAt_fst
    have h₂ : HasFDerivAt (@Prod.snd ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
    have he₁ : eta₁ χ = fun y => -y.2 * w (radius y) := by
      funext y
      exact mul_div_assoc _ _ _
    have he₂ : eta₂ χ = fun y => y.1 * w (radius y) := by
      funext y
      exact mul_div_assoc _ _ _
    have hg : HasFDerivAt (fun y : Plane => -y.2) (-(ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
      h₂.neg
    rw [he₁, he₂, (h₁.fun_mul hwr).fderiv, (hg.fun_mul hwr).fderiv]
    have hD₁ : radiusDerivative x (1, 0) = x.1 / t := by
      rw [radiusDerivative_apply]
      simp [t]
    have hD₂ : radiusDerivative x (0, 1) = x.2 / t := by
      rw [radiusDerivative_apply]
      simp [t]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hD₁, hD₂]
    change (x.1 * (w' * (x.1 / t)) + w t * 1) -
      (-x.2 * (w' * (x.2 / t)) + w t * (-1)) = deriv χ t / t
    calc
      _ = 2 * w t + w' * ((x.1 ^ 2 + x.2 ^ 2) / t) := by ring
      _ = _ := by
        rw [← hsq]
        dsimp only [w, w']
        field_simp [ht]
        ring

run_cmd recordBoundary "ACTUAL_POSITIVE_NORMAL_ANGULAR_VALUES_AND_CURL"

private theorem derivative_zero_below (χ : ℝ → ℝ) (a : ℝ)
    (h : ∀ t : ℝ, t ≤ a → χ t = 1) {t : ℝ} (ht : t < a) : deriv χ t = 0 := by
  have heq : χ =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [Iio_mem_nhds ht] with u hu
    exact h u (le_of_lt hu)
  rw [heq.deriv_eq, deriv_const]

private theorem derivative_zero_above (χ : ℝ → ℝ) (b : ℝ)
    (h : ∀ t : ℝ, b ≤ t → χ t = 0) {t : ℝ} (ht : b < t) : deriv χ t = 0 := by
  have heq : χ =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact h u (le_of_lt hu)
  rw [heq.deriv_eq, deriv_const]

private theorem curvature_zero (χ : ℝ → ℝ) (a b : ℝ)
    (hOne : ∀ t : ℝ, t ≤ a → χ t = 1) (hZero : ∀ t : ℝ, b ≤ t → χ t = 0)
    (x : Plane) (hx : radius x < a ∨ b < radius x) : curvature χ x = 0 := by
  unfold curvature
  rcases hx with h | h
  · rw [derivative_zero_below χ a hOne h, zero_div]
  · rw [derivative_zero_above χ b hZero h, zero_div]

private theorem curvature_continuous (χ : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hχ : ContDiff ℝ ∞ χ) (hOne : ∀ t : ℝ, t ≤ a → χ t = 1) :
    Continuous (curvature χ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (continuousAt_const : ContinuousAt (fun _ : Plane => (0 : ℝ)) (0 : Plane)).congr_of_eventuallyEq
    have hh : ∀ᶠ y in 𝓝 (0 : Plane), radius y ∈ Iio a :=
      continuous_radius.continuousAt (Iio_mem_nhds (by simpa only [radius_zero] using ha))
    filter_upwards [hh] with y hy
    exact (congrArg (fun z : ℝ => z / radius y)
      (derivative_zero_below χ a hOne hy)).trans (zero_div _)
  · exact ((hχ.continuous_deriv (by simp)).comp continuous_radius).continuousAt.div
      continuous_radius.continuousAt (radius_pos x hx).ne'

private theorem curvature_compact (χ : ℝ → ℝ) (b : ℝ)
    (hZero : ∀ t : ℝ, b ≤ t → χ t = 0) : HasCompactSupport (curvature χ) := by
  have hK : IsCompact (Icc (-b) b ×ˢ Icc (-b) b) := isCompact_Icc.prod isCompact_Icc
  apply hK.of_isClosed_subset (isClosed_tsupport (curvature χ))
  apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
  intro x hx
  have hr : radius x ≤ b := by
    by_contra! h
    apply hx
    unfold curvature
    rw [derivative_zero_above χ b hZero h, zero_div]
  have h₁ : |x.1| ≤ radius x := Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg x.2))
  have h₂ : |x.2| ≤ radius x := Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg x.1))
  exact ⟨abs_le.mp (h₁.trans hr), abs_le.mp (h₂.trans hr)⟩

run_cmd recordBoundary "ACTUAL_CONTINUOUS_CURVATURE_AND_COMPACT_CUTOFF_SUPPORT"

private theorem radius_polar_inverse (p : Plane) (hp : p ∈ polarCoord.target) :
    radius (polarCoord.symm p) = p.1 := by
  have h : (p.1 * Real.cos p.2)^2 + (p.1 * Real.sin p.2)^2 = p.1 ^ 2 :=
    calc
      _ = p.1 ^ 2 * (Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  change Real.sqrt ((p.1 * Real.cos p.2)^2 + (p.1 * Real.sin p.2)^2) = p.1
  rw [h, Real.sqrt_sq hp.1.le]

private theorem integral_curve (χ : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hχ : ContDiff ℝ ∞ χ) (hOne : ∀ t : ℝ, t ≤ a → χ t = 1)
    (hZero : ∀ t : ℝ, b ≤ t → χ t = 0) :
    (∫ x : Plane, curvature χ x ∂(volume : Measure Plane)) = -(2 * Real.pi) := by
  have hb : 0 ≤ b := (ha.trans hab).le
  have hRad : (∫ s in Ioi (0 : ℝ), deriv χ s) = -1 := by
    calc
      _ = ∫ s in Ioc (0 : ℝ) b, deriv χ s := by
        have hsub : Ioc (0 : ℝ) b ⊆ Ioi 0 := fun _ ht => ht.1
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub ?_
        intro s hs
        have hsb : b < s := lt_of_not_ge (fun h => hs.2 ⟨hs.1,h⟩)
        exact derivative_zero_above χ b hZero hsb
      _ = ∫ s in (0 : ℝ)..b, deriv χ s := (intervalIntegral.integral_of_le hb).symm
      _ = χ b - χ 0 := intervalIntegral.integral_deriv_eq_sub
        (fun s _ => hχ.differentiable (by simp) s) ((hχ.continuous_deriv (by simp)).intervalIntegrable _ _)
      _ = _ := by rw [hZero b le_rfl, hOne 0 ha.le, zero_sub]
  have hArg : (∫ v in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), smul_eq_mul, mul_one]
    ring
  calc
    _ = ∫ p in polarCoord.target, p.1 • curvature χ (polarCoord.symm p) :=
      (integral_comp_polarCoord_symm (curvature χ)).symm
    _ = ∫ p in polarCoord.target, deriv χ p.1 := by
      apply setIntegral_congr_fun polarCoord.open_target.measurableSet
      intro p hp
      have hn : p.1 ≠ 0 := hp.1.ne'
      change p.1 * (deriv χ (radius (polarCoord.symm p)) / radius (polarCoord.symm p)) = deriv χ p.1
      rw [radius_polar_inverse p hp, mul_div_cancel₀ _ hn]
    _ = (∫ u in Ioi (0 : ℝ), deriv χ u) * (∫ v in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      simpa only [polarCoord_target, mul_one] using
        (setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
          (deriv χ) (fun _ : ℝ => (1 : ℝ)) (Ioi 0) (Ioo (-Real.pi) Real.pi))
    _ = _ := by rw [hRad, hArg, neg_one_mul]

run_cmd recordBoundary "ACTUAL_POLAR_JACOBIAN_PRODUCT_FTC_AND_SIGN"

theorem the_original_normal_angular_cutoff_has_its_exact_curvature_integral :
let N := ℝ × ℝ;
let r := fun x : N => Real.sqrt (x.1^2 + x.2^2);
let P := ({(0 : N)} : Set N)ᶜ;
∀ (a b : ℝ) (χ : ℝ → ℝ), 0 < a → a < b → ContDiff ℝ ∞ χ →
  (∀ t : ℝ, t ≤ a → χ t = 1) → (∀ t : ℝ, b ≤ t → χ t = 0) →
  let η₁ := fun x : N => -x.2 * χ (r x) / (r x)^2;
  let η₂ := fun x : N => x.1 * χ (r x) / (r x)^2;
  let Ω := fun x : N => deriv χ (r x) / r x;
  ContDiffOn ℝ ∞ η₁ P ∧ ContDiffOn ℝ ∞ η₂ P ∧
  (∀ x : N, x ≠ 0 →
    η₁ x * x.1 + η₂ x * x.2 = 0 ∧
    η₁ x * (-x.2) + η₂ x * x.1 = χ (r x) ∧
    fderiv ℝ η₂ x (1,0) - fderiv ℝ η₁ x (0,1) = Ω x) ∧
  Continuous Ω ∧ HasCompactSupport Ω ∧
  (∀ x : N, r x < a ∨ b < r x → Ω x = 0) ∧
  Integrable Ω (volume : Measure N) ∧
  (∫ x : N, Ω x ∂(volume : Measure N)) = -(2 * Real.pi)
:= by
  intro N r P a b χ ha hab hχ hOne hZero form₁ form₂ Ω
  obtain ⟨h₁, h₂⟩ := eta_smooth χ hχ
  have hc := curvature_continuous χ a ha hχ hOne
  have hCompact := curvature_compact χ b hZero
  exact ⟨h₁, h₂, eta_values_and_curl χ hχ, hc, hCompact,
    curvature_zero χ a b hOne hZero, hc.integrable_of_hasCompactSupport hCompact,
    integral_curve χ a b ha hab hχ hOne hZero⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalNormalAngularCutoffHasItsExactCurvatureIntegral
