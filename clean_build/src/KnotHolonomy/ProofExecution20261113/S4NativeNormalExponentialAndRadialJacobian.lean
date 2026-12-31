import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
open MeasureTheory Set Filter KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped InnerProductSpace Topology NNReal ENNReal BigOperators ContDiff Pointwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1700000

set_option linter.style.haveILetI false

private def b635Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B635:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_45c743f82b41_B635_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B635" then
    IO.FS.withFile "B635_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b635Boundary "BEGIN"



namespace KnotHolonomy.ProofExecution20261113.S4NativeNormalExponentialAndRadialJacobian

private theorem sinc_mul_arg (r : ℝ) : Real.sinc r * r = Real.sin r := by
  by_cases h : r = 0
  · simp [h]
  · rw [Real.sinc_of_ne_zero h, div_mul_cancel₀ _ h]

private theorem sinc_abs_arg (r : ℝ) : Real.sinc |r| = Real.sinc r := by
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Real.sinc_neg]

private theorem sinc_pos_before_pi {r : ℝ} (h : 0 ≤ r) (hπ : r < Real.pi) :
    0 < Real.sinc r := by
  rcases h.eq_or_lt with hr | hr
  · simp [← hr]
  · rw [Real.sinc_of_ne_zero hr.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hr hπ) hr

private def evenCoeff (k n : ℕ) : ℝ := (-1 : ℝ) ^ n / ↑((2*n+k).factorial)

private def evenExtension (k : ℕ) : ℝ → ℝ :=
  FormalMultilinearSeries.ofScalarsSum (E := ℝ) (evenCoeff k)

private theorem evenExtension_smooth (k : ℕ) : ContDiff ℝ ∞ (evenExtension k) := by
  let P := FormalMultilinearSeries.ofScalars ℝ (evenCoeff k)
  have hRad : P.radius = ⊤ := by
    apply P.radius_eq_top_of_summable_norm
    intro r
    refine ((NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).summable).of_nonneg_of_le ?_ ?_
    · exact fun n => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _)
    · intro n
      rw [show ‖P n‖ = ‖evenCoeff k n‖ from FormalMultilinearSeries.ofScalars_norm _ _ _]
      have hfac : (↑(n.factorial) : ℝ) ≤ ↑((2*n+k).factorial) := by
        exact_mod_cast Nat.factorial_le (show n ≤ 2*n+k by omega)
      have hn : (0 : ℝ) < ↑(n.factorial) := by exact_mod_cast Nat.factorial_pos n
      rw [evenCoeff, norm_div, norm_pow, norm_neg, norm_one, one_pow]
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_left (pow_nonneg r.coe_nonneg _) hn hfac
  have hAnalytic := P.analyticOnNhd
  rw [hRad, Metric.eball_top] at hAnalytic
  exact hAnalytic.contDiff

private theorem evenExtension_cos (r : ℝ) :
    evenExtension 0 (r ^ 2) = Real.cos r := by
  rw [Real.cos_eq_tsum, evenExtension, FormalMultilinearSeries.ofScalars_sum_eq]
  apply tsum_congr
  intro n
  rw [evenCoeff, Nat.add_zero, ← pow_mul, smul_eq_mul]
  ring

private theorem evenExtension_sinc (r : ℝ) :
    evenExtension 1 (r ^ 2) = Real.sinc r := by
  by_cases hr : r = 0
  · subst r
    simp [evenExtension, evenCoeff]
  · apply (mul_right_cancel₀ hr)
    rw [sinc_mul_arg, Real.sin_eq_tsum, evenExtension, FormalMultilinearSeries.ofScalars_sum_eq,
      ← tsum_mul_right]
    apply tsum_congr
    intro n
    rw [evenCoeff, ← pow_mul, smul_eq_mul, pow_succ]
    ring

private theorem radial_cos_smooth {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : ContDiff ℝ ∞ (fun v : V => Real.cos ‖v‖) := by
  have h := (evenExtension_smooth 0).comp (contDiff_norm_sq ℝ (E := V) (n := ∞))
  exact (show (fun v : V => evenExtension 0 (‖v‖ ^ 2)) = fun v => Real.cos ‖v‖ from
    funext fun v => evenExtension_cos ‖v‖) ▸ h

private theorem radial_sinc_smooth {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : ContDiff ℝ ∞ (fun v : V => Real.sinc ‖v‖) := by
  have h := (evenExtension_smooth 1).comp (contDiff_norm_sq ℝ (E := V) (n := ∞))
  exact (show (fun v : V => evenExtension 1 (‖v‖ ^ 2)) = fun v => Real.sinc ‖v‖ from
    funext fun v => evenExtension_sinc ‖v‖) ▸ h

run_cmd b635Boundary "ACTUAL_RADIAL_SINC_AND_COS_SMOOTH_AT_CENTER"

private abbrev NormalTangent635 (p : S4) := (ℝ ∙ (p : E5))ᗮ

private theorem unitNorm (p : S4) : ‖(p : E5)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp p.property

private theorem normal_inner (p : S4) (v : NormalTangent635 p) :
    inner ℝ (p : E5) (v : E5) = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property

private theorem normal_finrank (p : S4) : Module.finrank ℝ (NormalTangent635 p) = 4 := by
  letI : Fact (Module.finrank ℝ E5 = 4 + 1) := ⟨by simp [E5]⟩
  apply Submodule.finrank_orthogonal_span_singleton
  exact norm_ne_zero_iff.mp (by rw [unitNorm]; exact one_ne_zero)

private def normalAmbient (p : S4) (v : NormalTangent635 p) : E5 :=
  Real.cos ‖v‖ • (p : E5) + Real.sinc ‖v‖ • (v : E5)

private theorem normalAmbient_norm (p : S4) (v : NormalTangent635 p) :
    ‖normalAmbient p v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  change ‖Real.cos ‖v‖ • (p : E5) + Real.sinc ‖v‖ • (v : E5)‖ ^ 2 = 1 ^ 2
  have hOrth : inner ℝ (Real.cos ‖v‖ • (p : E5)) (Real.sinc ‖v‖ • (v : E5)) = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, normal_inner, mul_zero, mul_zero]
  rw [norm_add_sq_real, hOrth, mul_zero, add_zero]
  simp only [norm_smul, Real.norm_eq_abs, unitNorm, mul_one, mul_pow, sq_abs, one_pow]
  change Real.cos ‖v‖ ^ 2 + Real.sinc ‖v‖ ^ 2 * ‖v‖ ^ 2 = 1
  rw [← mul_pow, sinc_mul_arg, Real.cos_sq_add_sin_sq]

private def sphereExp (p : S4) (v : NormalTangent635 p) : S4 :=
  ⟨normalAmbient p v, mem_sphere_zero_iff_norm.mpr (normalAmbient_norm p v)⟩

private theorem sphereExp_zero (p : S4) : sphereExp p 0 = p := by
  apply Subtype.ext
  change normalAmbient p 0 = (p : E5)
  simp [normalAmbient]

private def θ (p x : S4) : ℝ := InnerProductGeometry.angle (p : E5) (x : E5)

private theorem inner_eq_cos (p x : S4) : inner ℝ (p : E5) (x : E5) = Real.cos (θ p x) :=
  InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one (unitNorm p) (unitNorm x)

private def orthPart (p x : S4) : E5 :=
  (x : E5) - inner ℝ (p : E5) (x : E5) • (p : E5)

private theorem orthPart_mem (p x : S4) : orthPart p x ∈ NormalTangent635 p := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  simp [orthPart, inner_sub_right, real_inner_smul_right]

private theorem orthPart_norm (p x : S4) : ‖orthPart p x‖ = Real.sin (θ p x) := by
  have hSin : 0 ≤ Real.sin (θ p x) := InnerProductGeometry.sin_angle_nonneg (p : E5) (x : E5)
  apply (sq_eq_sq₀ (norm_nonneg _) hSin).mp
  rw [orthPart, norm_sub_sq_real, norm_smul, real_inner_smul_right,
    real_inner_comm (p : E5) (x : E5), unitNorm x, unitNorm p, mul_one,
    Real.norm_eq_abs, sq_abs, inner_eq_cos]
  nlinarith [Real.sin_sq_add_cos_sq (θ p x)]

private def sphereLog (p x : S4) : NormalTangent635 p :=
  ⟨(Real.sinc (θ p x))⁻¹ • orthPart p x, (NormalTangent635 p).smul_mem _ (orthPart_mem p x)⟩

private theorem sphereLog_norm (p x : S4) (hx : θ p x < Real.pi) :
    ‖sphereLog p x‖ = θ p x := by
  have hS : 0 < Real.sinc (θ p x) :=
    sinc_pos_before_pi (InnerProductGeometry.angle_nonneg (p : E5) (x : E5)) hx
  change ‖(Real.sinc (θ p x))⁻¹ • orthPart p x‖ = θ p x
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hS), orthPart_norm, ← sinc_mul_arg]
  rw [← mul_assoc, inv_mul_cancel₀ hS.ne', one_mul]

private theorem sphereExp_log (p x : S4) (hx : θ p x < Real.pi) :
    sphereExp p (sphereLog p x) = x := by
  have hS : 0 < Real.sinc (θ p x) :=
    sinc_pos_before_pi (InnerProductGeometry.angle_nonneg (p : E5) (x : E5)) hx
  apply Subtype.ext
  change Real.cos ‖sphereLog p x‖ • (p : E5) +
      Real.sinc ‖sphereLog p x‖ • ((Real.sinc (θ p x))⁻¹ • orthPart p x) = (x : E5)
  rw [sphereLog_norm p x hx, smul_smul, mul_inv_cancel₀ hS.ne', one_smul,
    ← inner_eq_cos, orthPart]
  abel

private theorem inner_exp (p : S4) (v : NormalTangent635 p) :
    inner ℝ (p : E5) (sphereExp p v : E5) = Real.cos ‖v‖ := by
  change inner ℝ (p : E5) (normalAmbient p v) = Real.cos ‖v‖
  simp [normalAmbient, inner_add_right, real_inner_smul_right, normal_inner]

private theorem sphereExp_angle (p : S4) (v : NormalTangent635 p) (hv : ‖v‖ < Real.pi) :
    θ p (sphereExp p v) = ‖v‖ := by
  refine Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    ⟨norm_nonneg _, hv.le⟩ ?_
  exact (inner_eq_cos p (sphereExp p v)).symm.trans (inner_exp p v)

private theorem sphereLog_exp (p : S4) (v : NormalTangent635 p) (hv : ‖v‖ < Real.pi) :
    sphereLog p (sphereExp p v) = v := by
  have hS := sinc_pos_before_pi (norm_nonneg v) hv
  apply Subtype.ext
  change (Real.sinc (θ p (sphereExp p v)))⁻¹ • orthPart p (sphereExp p v) = (v : E5)
  have hPart : orthPart p (sphereExp p v) = Real.sinc ‖v‖ • (v : E5) := by
    rw [orthPart, inner_exp]
    change Real.cos ‖v‖ • (p : E5) + Real.sinc ‖v‖ • (v : E5) -
      Real.cos ‖v‖ • (p : E5) = _
    abel
  rw [sphereExp_angle p v hv, hPart, smul_smul, inv_mul_cancel₀ hS.ne', one_smul]

run_cmd b635Boundary "EXACT_ROUND_SPHERE_AND_TWO_ANGULAR_INVERSES"

private def normalRad (p : S4) (v w : NormalTangent635 p) : NormalTangent635 p :=
  (inner ℝ v w / ‖v‖ ^ 2) • v

private def normalAng (p : S4) (v w : NormalTangent635 p) : NormalTangent635 p :=
  w - normalRad p v w

private def radialUnit (p : S4) (v : NormalTangent635 p) : E5 :=
  (-Real.sin ‖v‖) • (p : E5) + (Real.cos ‖v‖ / ‖v‖) • (v : E5)

private theorem normalAmbient_smooth (p : S4) : ContDiff ℝ ∞ (normalAmbient p) :=
  (radial_cos_smooth.smul contDiff_const).add
    (radial_sinc_smooth.smul (NormalTangent635 p).subtypeL.contDiff)

private theorem radialEven_deriv_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (k : ℕ) :
    HasFDerivAt (fun v : V => evenExtension k (‖v‖ ^ 2)) (0 : V →L[ℝ] ℝ) 0 := by
  have hNorm : HasFDerivAt (fun v : V => ‖v‖ ^ 2) (0 : V →L[ℝ] ℝ) 0 := by
    simpa using (hasStrictFDerivAt_norm_sq (0 : V)).hasFDerivAt
  have hOuter := ((evenExtension_smooth k).differentiable (by simp) (0 : ℝ)).hasFDerivAt
  have hOut : HasFDerivAt (evenExtension k) (fderiv ℝ (evenExtension k) 0) (‖(0 : V)‖ ^ 2) := by
    simpa using hOuter
  simpa only [Function.comp_def, ContinuousLinearMap.comp_zero] using hOut.comp (0 : V) hNorm

private theorem normalAmbient_fderiv_zero (p : S4) (w : NormalTangent635 p) :
    fderiv ℝ (normalAmbient p) 0 w = (w : E5) := by
  have hCos : HasFDerivAt (fun v : NormalTangent635 p => Real.cos ‖v‖) (0 : NormalTangent635 p →L[ℝ] ℝ) 0 := by
    have h := radialEven_deriv_zero (V := NormalTangent635 p) 0
    simpa only [evenExtension_cos] using h
  have hSinc : HasFDerivAt (fun v : NormalTangent635 p => Real.sinc ‖v‖) (0 : NormalTangent635 p →L[ℝ] ℝ) 0 := by
    have h := radialEven_deriv_zero (V := NormalTangent635 p) 1
    simpa only [evenExtension_sinc] using h
  have hLin := (NormalTangent635 p).subtypeL.hasFDerivAt (x := 0)
  have h := (hCos.smul_const (p : E5)).add (hSinc.smul hLin)
  have hF : fderiv ℝ (normalAmbient p) 0 = _ := h.fderiv
  rw [hF]
  simp

private theorem norm_fderiv_ne_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : V) (hr : 0 < ‖v‖) :
    HasFDerivAt (fun w : V => ‖w‖) (‖v‖⁻¹ • innerSL ℝ v) v := by
  have h := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.sqrt (pow_ne_zero 2 hr.ne')
  rw [show (fun w : V => Real.sqrt (‖w‖ ^ 2)) = (fun w => ‖w‖) from
    funext fun w => Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq (norm_nonneg v)] at h
  convert h using 1
  ext w
  simp only [_root_.smul_apply, smul_eq_mul, innerSL_apply_apply]
  field_simp [hr.ne']
  simp only [two_nsmul]
  ring

private theorem normalAmbient_fderiv (p : S4) (v w : NormalTangent635 p) (hr : 0 < ‖v‖) :
    fderiv ℝ (normalAmbient p) v w =
      (inner ℝ v w / ‖v‖) • radialUnit p v + Real.sinc ‖v‖ • (normalAng p v w : E5) := by
  let r := ‖v‖
  have hNorm := norm_fderiv_ne_zero v hr
  have hCos := hNorm.cos.smul_const (p : E5)
  have hQuotScalar : HasDerivAt (fun s : ℝ => Real.sin s / s)
      ((Real.cos r * r - Real.sin r) / r ^ 2) r := by
    change HasDerivAt (Real.sin / id) _ r
    simpa only [id_eq, mul_one, one_mul] using (Real.hasDerivAt_sin r).div (hasDerivAt_id r) hr.ne'
  have hQuot := hQuotScalar.comp_hasFDerivAt v hNorm
  have hInc := (NormalTangent635 p).subtypeL.hasFDerivAt (x := v)
  have hFull := hCos.add (hQuot.smul hInc)
  have hGerm : normalAmbient p =ᶠ[𝓝 v] fun z : NormalTangent635 p =>
      Real.cos ‖z‖ • (p : E5) + (Real.sin ‖z‖ / ‖z‖) • (z : E5) := by
    have hSet : IsOpen {z : NormalTangent635 p | ‖z‖ ≠ 0} := isOpen_ne.preimage continuous_norm
    have hn : ∀ᶠ z : NormalTangent635 p in 𝓝 v, ‖z‖ ≠ 0 := hSet.mem_nhds hr.ne'
    filter_upwards [hn] with z hz
    rw [normalAmbient, Real.sinc_of_ne_zero hz]
  rw [(hFull.congr_of_eventuallyEq hGerm).fderiv]
  have ha : ‖v‖⁻¹ * inner ℝ v w = inner ℝ v w / ‖v‖ := by ring
  simp only [radialUnit, normalAng, normalRad, Submodule.coe_sub, Submodule.coe_smul,
    _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, Submodule.subtypeL_apply, innerSL_apply_apply, smul_eq_mul,
    ← ha, Real.sinc_of_ne_zero hr.ne', smul_add, smul_sub, smul_smul, Function.comp_apply]
  have hP : -Real.sin ‖v‖ * ‖v‖⁻¹ * inner ℝ v w =
      ‖v‖⁻¹ * inner ℝ v w * -Real.sin ‖v‖ := by ring
  rw [hP]
  have hV : ((Real.cos r * r - Real.sin r) / r ^ 2) * ‖v‖⁻¹ * inner ℝ v w =
      (‖v‖⁻¹ * inner ℝ v w) * (Real.cos ‖v‖ / ‖v‖) -
        (Real.sin ‖v‖ / ‖v‖) * (inner ℝ v w / ‖v‖ ^ 2) := by
    dsimp only [r]
    field_simp [hr.ne']
  rw [hV, sub_smul]
  abel

private theorem normalAmbient_along (p : S4) (v : NormalTangent635 p) :
    (fun t : ℝ => normalAmbient p (t • v)) = (fun t : ℝ =>
      Real.cos (t * ‖v‖) • (p : E5) + (Real.sin (t * ‖v‖) / ‖v‖) • (v : E5)) := by
  funext t
  by_cases hv : v = 0
  · simp [hv, normalAmbient]
  have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hNorm : ‖t • v‖ = |t * ‖v‖| := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg v)]
  have hcos : Real.cos |t * ‖v‖| = Real.cos (t * ‖v‖) := by
    rcases le_total 0 (t * ‖v‖) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  have hsin : Real.sinc (t * ‖v‖) * t = Real.sin (t * ‖v‖) / ‖v‖ := by
    apply (eq_div_iff hr).2
    rw [mul_assoc, sinc_mul_arg]
  rw [normalAmbient, hNorm, hcos, sinc_abs_arg, Submodule.coe_smul, smul_smul, hsin]

private theorem normal_geodesic (p : S4) (v : NormalTangent635 p) (s : ℝ) :
    let r := ‖v‖
    let velocity := fun t : ℝ => (-r * Real.sin (t * r)) • (p : E5) +
      Real.cos (t * r) • (v : E5)
    HasDerivAt (fun t : ℝ => (sphereExp p (t • v) : E5)) (velocity s) s ∧
    HasDerivAt velocity (-(r ^ 2) • (sphereExp p (s • v) : E5)) s := by
  intro r velocity
  by_cases hv : v = 0
  · subst v
    simpa [r, velocity, sphereExp_zero] using
      And.intro (hasDerivAt_const s (p : E5)) (hasDerivAt_const s (0 : E5))
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hv
  have hR : HasDerivAt (fun t : ℝ => t * r) r s := by
    simpa using (hasDerivAt_id s).mul_const r
  constructor
  · change HasDerivAt (fun t => normalAmbient p (t • v)) (velocity s) s
    rw [normalAmbient_along]
    refine ((hR.cos.smul_const (p : E5)).add ((hR.sin.div_const r).smul_const (v : E5))).congr_deriv ?_
    change _ = (-r * Real.sin (s * r)) • (p : E5) + Real.cos (s * r) • (v : E5)
    rw [mul_div_cancel_right₀ _ hr, neg_mul, mul_comm (Real.sin (s * r)) r, ← neg_mul]
  · refine (((hR.sin.const_mul (-r)).smul_const (p : E5)).add
      (hR.cos.smul_const (v : E5))).congr_deriv ?_
    change _ = -(r ^ 2) • normalAmbient p (s • v)
    rw [congrFun (normalAmbient_along p v) s, smul_add, smul_smul, smul_smul]
    have hcos : -r * (Real.cos (s * r) * r) = -(r ^ 2) * Real.cos (s * r) := by ring
    have hsin : -Real.sin (s * r) * r = -(r ^ 2) * (Real.sin (s * r) / r) := by
      field_simp [hr]
    rw [hcos, hsin]

run_cmd b635Boundary "TRUE_RADIAL_DERIVATIVE_AND_GREAT_CIRCLE_ACCELERATION"

private theorem normalAng_orth (p : S4) (v w : NormalTangent635 p) (hr : 0 < ‖v‖) :
    inner ℝ v (normalAng p v w) = 0 := by
  rw [normalAng, inner_sub_right, normalRad, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne'), sub_self]

private theorem radialUnit_norm_sq (p : S4) (v : NormalTangent635 p) (hr : 0 < ‖v‖) :
    inner ℝ (radialUnit p v) (radialUnit p v) = 1 := by
  have hpv := normal_inner p v
  have hvp : inner ℝ (v : E5) (p : E5) = 0 := (real_inner_comm (p : E5) (v : E5)).trans hpv
  have hPow : (Real.cos ‖v‖ / ‖v‖) ^ 2 * ‖v‖ ^ 2 = Real.cos ‖v‖ ^ 2 := by
    rw [← mul_pow, div_mul_cancel₀ _ hr.ne']
  calc
    _ = Real.sin ‖v‖ ^ 2 + (Real.cos ‖v‖ / ‖v‖) ^ 2 * ‖v‖ ^ 2 := by
      simp only [radialUnit, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hpv, hvp, real_inner_self_eq_norm_sq, mul_zero, add_zero, zero_add]
      simp only [norm_smul, Real.norm_eq_abs, unitNorm, mul_one, mul_pow, sq_abs, neg_sq]
      rfl
    _ = 1 := by rw [hPow, Real.sin_sq_add_cos_sq]

private theorem radialUnit_ang_inner (p : S4) (v w : NormalTangent635 p) (hr : 0 < ‖v‖) :
    inner ℝ (radialUnit p v) (normalAng p v w : E5) = 0 := by
  have hp := normal_inner p (normalAng p v w)
  have hv : inner ℝ (v : E5) (normalAng p v w : E5) = 0 := normalAng_orth p v w hr
  simp [radialUnit, inner_add_left, real_inner_smul_left, hp, hv]

private theorem normalRad_inner (p : S4) (v u w : NormalTangent635 p) (hr : 0 < ‖v‖) :
    inner ℝ (normalRad p v u) (normalRad p v w) =
      (inner ℝ v u / ‖v‖) * (inner ℝ v w / ‖v‖) := by
  simp only [normalRad, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hr.ne']

private theorem normalAng_inner (p : S4) (v u w : NormalTangent635 p) (hr : 0 < ‖v‖) :
    inner ℝ (normalAng p v u) (normalAng p v w) =
      inner ℝ u w - inner ℝ (normalRad p v u) (normalRad p v w) := by
  have hV (z : NormalTangent635 p) : z = normalRad p v z + normalAng p v z := by
    simp [normalAng]
  have hA : inner ℝ (normalRad p v u) (normalAng p v w) = 0 := by
    rw [normalRad, real_inner_smul_left, normalAng_orth p v w hr, mul_zero]
  have hB : inner ℝ (normalAng p v u) (normalRad p v w) = 0 := by
    rw [real_inner_comm (normalRad p v w) (normalAng p v u)]
    rw [normalRad, real_inner_smul_left, normalAng_orth p v u hr, mul_zero]
  have hInner : inner ℝ u w =
      inner ℝ (normalRad p v u) (normalRad p v w) + inner ℝ (normalAng p v u) (normalAng p v w) := by
    calc
      _ = inner ℝ (normalRad p v u + normalAng p v u)
          (normalRad p v w + normalAng p v w) := congrArg₂ (inner ℝ) (hV u) (hV w)
      _ = _ := by simp [inner_add_left, inner_add_right, hA, hB]
  linarith

private theorem normalAmbient_metric (p : S4) (v u w : NormalTangent635 p) :
    inner ℝ (fderiv ℝ (normalAmbient p) v u) (fderiv ℝ (normalAmbient p) v w) =
      inner ℝ (normalRad p v u) (normalRad p v w) +
        Real.sinc ‖v‖ ^ 2 * inner ℝ (normalAng p v u) (normalAng p v w) := by
  by_cases hv : v = 0
  · subst v
    rw [normalAmbient_fderiv_zero, normalAmbient_fderiv_zero]
    simp [normalRad, normalAng]
  have hr := norm_pos_iff.mpr hv
  have hu : inner ℝ (normalAng p v u : E5) (radialUnit p v) = 0 :=
    (real_inner_comm (radialUnit p v) (normalAng p v u : E5)).trans (radialUnit_ang_inner p v u hr)
  have hw := radialUnit_ang_inner p v w hr
  rw [normalAmbient_fderiv p v u hr, normalAmbient_fderiv p v w hr, normalRad_inner p v u w hr]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    radialUnit_norm_sq p v hr, hu, hw, mul_zero, zero_add, add_zero, mul_one]
  have hInner : inner ℝ (normalAng p v u : E5) (normalAng p v w : E5) =
      inner ℝ (normalAng p v u) (normalAng p v w) := rfl
  rw [hInner]
  ring

private theorem rankOne4_det (a : ℝ) (ha : a ≠ 0) (u : Fin 4 → ℝ)
    (hu : ∑ i, u i * u i = 1) :
    Matrix.det (fun i j : Fin 4 => a * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j +
      (1 - a) * (u i * u j)) = a ^ 3 := by
  let c := (1 - a) / a
  let B : Matrix (Fin 4) (Fin 4) ℝ :=
    1 + Matrix.replicateCol Unit (fun i => c * u i) * Matrix.replicateRow Unit u
  have hc : a * c = 1 - a := by dsimp [c]; field_simp [ha]
  have hEq : (fun i j : Fin 4 => a * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j +
      (1 - a) * (u i * u j)) = a • B := by
    ext i j
    simp only [B, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Fintype.sum_unique]
    rw [mul_add, ← hc]
    ring
  have hDot : u ⬝ᵥ (fun i => c * u i) = c := by
    calc
      _ = ∑ i, c * (u i * u i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = c := by rw [← Finset.mul_sum, hu, mul_one]
  have hDet : B.det = 1 + c := by
    change (1 + Matrix.replicateCol Unit (fun i => c * u i) * Matrix.replicateRow Unit u).det = _
    rw [Matrix.det_one_add_replicateCol_mul_replicateRow, hDot]
  rw [hEq, Matrix.det_smul, hDet, Fintype.card_fin]
  dsimp [c]
  field_simp [ha]
  ring

private theorem normalAmbient_det (p : S4) (v : NormalTangent635 p)
    (b : OrthonormalBasis (Fin 4) ℝ (NormalTangent635 p)) (hv : ‖v‖ < Real.pi) :
    Matrix.det (fun i j => inner ℝ (fderiv ℝ (normalAmbient p) v (b i))
      (fderiv ℝ (normalAmbient p) v (b j))) = Real.sinc ‖v‖ ^ 6 := by
  have hB (i j : Fin 4) : inner ℝ (b i) (b j) = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
    simpa only [Matrix.one_apply] using (orthonormal_iff_ite.mp b.orthonormal i j)
  by_cases hv0 : v = 0
  · subst v
    have hI : (fun i j => inner ℝ (fderiv ℝ (normalAmbient p) 0 (b i))
          (fderiv ℝ (normalAmbient p) 0 (b j))) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j
      rw [normalAmbient_fderiv_zero, normalAmbient_fderiv_zero]
      exact hB i j
    simp [hI]
  have hr := norm_pos_iff.mpr hv0
  let a := Real.sinc ‖v‖ ^ 2
  have ha : a ≠ 0 := pow_ne_zero 2 (sinc_pos_before_pi hr.le hv).ne'
  let u (i : Fin 4) : ℝ := inner ℝ v (b i) / ‖v‖
  have hu : ∑ i, u i * u i = 1 := by
    calc
      _ = (∑ i, inner ℝ v (b i) * inner ℝ (b i) v) / ‖v‖ ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_comm v (b i)]
        dsimp [u]
        ring
      _ = _ := by
        rw [b.sum_inner_mul_inner, real_inner_self_eq_norm_sq, div_self (pow_ne_zero 2 hr.ne')]
  have hG : (fun i j => inner ℝ (fderiv ℝ (normalAmbient p) v (b i))
      (fderiv ℝ (normalAmbient p) v (b j))) =
      (fun i j : Fin 4 => a * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j + (1 - a) * (u i * u j)) := by
    ext i j
    rw [normalAmbient_metric, normalAng_inner p v (b i) (b j) hr,
      normalRad_inner p v (b i) (b j) hr, hB i j]
    change u i * u j + a * ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j - u i * u j) = _
    ring
  rw [hG, rankOne4_det a ha u hu]
  dsimp [a]
  ring

private theorem normalAmbient_jacobian (p : S4) (v : NormalTangent635 p)
    (b : OrthonormalBasis (Fin 4) ℝ (NormalTangent635 p)) (hv : ‖v‖ < Real.pi) :
    let Gram : Matrix (Fin 4) (Fin 4) ℝ := fun i j => inner ℝ
      (fderiv ℝ (normalAmbient p) v (b i)) (fderiv ℝ (normalAmbient p) v (b j))
    Matrix.det Gram = Real.sinc ‖v‖ ^ 6 ∧
      0 < Real.sqrt (Matrix.det Gram) ∧ Real.sqrt (Matrix.det Gram) = Real.sinc ‖v‖ ^ 3 := by
  intro Gram
  have hDet : Gram.det = Real.sinc ‖v‖ ^ 6 := normalAmbient_det p v b hv
  have hs := sinc_pos_before_pi (norm_nonneg _) hv
  have hEq : Real.sqrt Gram.det = Real.sinc ‖v‖ ^ 3 := by
    rw [hDet, show Real.sinc ‖v‖ ^ 6 = (Real.sinc ‖v‖ ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  exact ⟨hDet, hEq ▸ pow_pos hs 3, hEq⟩

run_cmd b635Boundary "ACTUAL_ORTHONORMAL_GRAM_DET_AND_VOLUME"

theorem round_sphere_normal_exponential_has_exact_radial_metric_and_jacobian :
∀ p : S4,
    let V := (ℝ ∙ (p : E5))ᗮ
    let angle := fun (x : S4) => InnerProductGeometry.angle (p : E5) (x : E5)
    let rad := fun (v w : V) => (inner ℝ v w / ‖v‖ ^ 2) • v
    let ang := fun (v w : V) => w - rad v w
    Module.finrank ℝ V = 4 ∧
    ∃ (expP : V → S4) (logP : S4 → V),
      (∀ v : V, (expP v : E5) =
        Real.cos ‖v‖ • (p : E5) + Real.sinc ‖v‖ • (v : E5)) ∧
      expP 0 = p ∧
      (∀ x : S4, angle x < Real.pi →
        (logP x : E5) = (Real.sinc (angle x))⁻¹ •
          ((x : E5) - inner ℝ (p : E5) (x : E5) • (p : E5)) ∧
        ‖logP x‖ = angle x ∧ expP (logP x) = x) ∧
      (∀ v : V, ‖v‖ < Real.pi → angle (expP v) = ‖v‖ ∧ logP (expP v) = v) ∧
      ContDiff ℝ ∞ (fun v : V => (expP v : E5)) ∧
      ContDiff ℝ ∞ (fun v : V => Real.sinc ‖v‖) ∧
      (∀ (v : V) (s : ℝ),
        let r := ‖v‖
        let velocity := fun t : ℝ => (-r * Real.sin (t * r)) • (p : E5) +
          Real.cos (t * r) • (v : E5)
        HasDerivAt (fun t : ℝ => (expP (t • v) : E5)) (velocity s) s ∧
        HasDerivAt velocity (-(r ^ 2) • (expP (s • v) : E5)) s) ∧
      let D := fun v : V => fderiv ℝ (fun v₁ : V => (expP v₁ : E5)) v
      (∀ w : V, D 0 w = (w : E5)) ∧
      (∀ v w : V, 0 < ‖v‖ →
        D v w = (inner ℝ v w / ‖v‖) •
          ((-Real.sin ‖v‖) • (p : E5) + (Real.cos ‖v‖ / ‖v‖) • (v : E5)) +
            Real.sinc ‖v‖ • (ang v w : E5)) ∧
      (∀ v u w : V, inner ℝ (D v u) (D v w) =
        inner ℝ (rad v u) (rad v w) +
          Real.sinc ‖v‖ ^ 2 * inner ℝ (ang v u) (ang v w)) ∧
      ∀ (v : V) (b : OrthonormalBasis (Fin 4) ℝ V), ‖v‖ < Real.pi →
        let Gram : Matrix (Fin 4) (Fin 4) ℝ := fun i j => inner ℝ (D v (b i)) (D v (b j))
        Matrix.det Gram = Real.sinc ‖v‖ ^ 6 ∧
        0 < Real.sqrt (Matrix.det Gram) ∧ Real.sqrt (Matrix.det Gram) = Real.sinc ‖v‖ ^ 3
 := by
  intro p V angle rad ang
  refine ⟨normal_finrank p, sphereExp p, sphereLog p, (fun _ => rfl), sphereExp_zero p,
    ?_, ?_, normalAmbient_smooth p, radial_sinc_smooth, normal_geodesic p, ?_⟩
  · intro x hx
    exact ⟨rfl, sphereLog_norm p x hx, sphereExp_log p x hx⟩
  · intro v hv
    exact ⟨sphereExp_angle p v hv, sphereLog_exp p v hv⟩
  · intro D
    exact ⟨normalAmbient_fderiv_zero p, normalAmbient_fderiv p, normalAmbient_metric p,
      normalAmbient_jacobian p⟩

run_cmd b635Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeNormalExponentialAndRadialJacobian
