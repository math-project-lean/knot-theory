import KnotHolonomy.ProofExecution20261113.S4ChartCompactlySupportedDivergence
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BigOperators ContDiff InnerProductSpace _root_.Topology Interval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalFourBallBoundaryFlux

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B788:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ff0ad7d2130f_B788_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev E := S4StereographicMetric.E4
private abbrev S := ↥(Metric.sphere (0 : E) 1)
private abbrev D := Metric.closedBall (0 : E) 1
private abbrev σ : Measure S := (volume : Measure E).toSphere
private abbrev Pos := Set.Ioi (0 : ℝ)
private abbrev b := S4StereographicMetric.basis

private theorem dimension_four : Module.finrank ℝ E = 4 := by simp [E, S4StereographicMetric.E4]

private theorem sphere_total_area : σ.real Set.univ = 2 * Real.pi^2 := by
  rw [Measure.toSphere_real_apply_univ, dimension_four, measureReal_def,
    InnerProductSpace.volume_ball_of_dim_even (E := E) (k := 2) (by exact dimension_four)]
  norm_num [ENNReal.toReal_ofReal (show 0 ≤ Real.pi^2 / 2 by positivity)]
  ring

private theorem unit_norm (u : S) : ‖(u : E)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.property

private theorem norm_radius_smul (u : S) {r : ℝ} (hr : 0 ≤ r) : ‖r • (u : E)‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, unit_norm, mul_one]

private theorem polar_integral (g : E → ℝ) (hg : Integrable g (volume : Measure E)) :
    (∫ x : E, g x ∂(volume : Measure E)) =
      ∫ u : S, (∫ r in Ioi (0 : ℝ), r^3 * g (r • (u : E))) ∂σ := by
  let μ : Measure E := volume
  let X := ({0}ᶜ : Set E)
  let e : X ≃ᵐ S × Pos := (homeomorphUnitSphereProd E).toMeasurableEquiv
  let C := μ.comap ((↑) : X → E)
  let ρ := Measure.volumeIoiPow 3
  have hE : MeasurePreserving e C (σ.prod ρ) := by
    change MeasurePreserving (homeomorphUnitSphereProd E) (μ.comap ((↑) : X → E)) (μ.toSphere.prod ρ)
    simpa only [dimension_four, Nat.reduceSub] using μ.measurePreserving_homeomorphUnitSphereProd
  have hInv (z : S × Pos) : ((e.symm z : X) : E) = (z.2 : ℝ) • (z.1 : E) := by
    rcases z with ⟨u, r⟩
    rfl
  have hX : MeasurableSet X := (measurableSet_singleton _).compl
  have hgSub : Integrable (fun x : X => g x) C := by
    apply (integrableOn_iff_comap_subtypeVal hX).1
    exact hg.integrableOn
  have hgProd : Integrable (fun z : S × Pos => g ((z.2 : ℝ) • (z.1 : E))) (σ.prod ρ) := by
    have h := hE.symm.integrable_comp_of_integrable hgSub
    change Integrable (fun z => g (e.symm z)) (σ.prod ρ) at h
    simpa only [hInv] using h
  calc
    (∫ x : E, g x ∂μ) = ∫ x : X, g x ∂C := by
      simpa only [X, C, restrict_compl_singleton] using (integral_subtype_comap (μ := μ) hX g).symm
    _ = ∫ z : S × Pos, g ((z.2 : ℝ) • (z.1 : E)) ∂(σ.prod ρ) := by
      simpa only [hInv] using (hE.symm.integral_comp' (fun x : X => g x)).symm
    _ = ∫ u : S, (∫ r : Pos, g ((r : ℝ) • (u : E)) ∂ρ) ∂σ :=
      integral_prod _ hgProd
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with u
      have hDensity : Measurable (fun r : Pos => ENNReal.ofReal ((r : ℝ)^3)) :=
        (measurable_subtype_coe.pow_const _).ennreal_ofReal
      have hFinite : ∀ᵐ r : Pos ∂((volume : Measure ℝ).comap (↑)),
          ENNReal.ofReal ((r : ℝ)^3) < ⊤ :=
        ae_of_all _ fun _ => ENNReal.ofReal_lt_top
      change (∫ r : Pos, g ((r : ℝ) • (u : E)) ∂Measure.volumeIoiPow 3) = _
      rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul hDensity hFinite]
      have hpow (r : Pos) : (ENNReal.ofReal ((r : ℝ)^3)).toReal = (r : ℝ)^3 :=
        ENNReal.toReal_ofReal (pow_nonneg r.property.le _)
      simp_rw [hpow, smul_eq_mul]
      exact integral_subtype_comap measurableSet_Ioi (fun r : ℝ => r^3 * g (r • (u : E)))

run_cmd recordBoundary "ACTUAL_SPHERE_AREA_AND_HAAR_POLAR_CHECKED"

private def kernel (s : ℝ) : ℝ := deriv Real.smoothTransition s

private def radialCutoff (ε r : ℝ) : ℝ := 1 - Real.smoothTransition ((r - 1) / ε)

private def cutoff (ε : ℝ) (x : E) : ℝ := radialCutoff ε ‖x‖

private def radialWeight (ε r : ℝ) : ℝ := kernel ((r - 1) / ε) / ε

private def divergence (V : E → E) (x : E) : ℝ :=
  ∑ i : Fin 4, inner ℝ (fderiv ℝ V x (b i)) (b i)

private def radialFlux (ε : ℝ) (V : E → E) (x : E) : ℝ :=
  radialWeight ε ‖x‖ * inner ℝ (V x) (‖x‖⁻¹ • x)

private theorem kernel_continuous : Continuous kernel :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

private theorem kernel_zero_left {s : ℝ} (hs : s < 0) : kernel s = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 :=
    (gt_mem_nhds hs).mono fun t ht => Real.smoothTransition.zero_of_nonpos ht.le
  exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h).deriv

private theorem kernel_zero_right {s : ℝ} (hs : 1 < s) : kernel s = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 :=
    (lt_mem_nhds hs).mono fun t ht => Real.smoothTransition.one_of_one_le ht.le
  exact ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq h).deriv

private theorem kernel_mass : (∫ s in (0 : ℝ)..1, kernel s) = 1 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Real.smoothTransition) (f' := kernel)
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (fun s _ => (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      s |>.hasDerivAt) (kernel_continuous.intervalIntegrable _ _)
  simpa only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero] using h

private theorem cutoff_one {ε : ℝ} (hε : 0 < ε) {x : E} (hx : ‖x‖ ≤ 1) :
    cutoff ε x = 1 := by
  rw [cutoff, radialCutoff, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) hε.le), sub_zero]

private theorem cutoff_zero {ε : ℝ} (hε : 0 < ε) {x : E} (hx : 1 + ε ≤ ‖x‖) :
    cutoff ε x = 0 := by
  rw [cutoff, radialCutoff, Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).2 (by linarith)),
    sub_self]

private theorem cutoff_abs_le_one (ε : ℝ) (x : E) : |cutoff ε x| ≤ 1 := by
  unfold cutoff radialCutoff
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
  linarith [Real.smoothTransition.nonneg ((‖x‖ - 1) / ε)]

private theorem cutoff_near_zero {ε : ℝ} (hε : 0 < ε) :
    cutoff ε =ᶠ[𝓝 (0 : E)] fun _ => 1 := by
  have h : ∀ᶠ x : E in 𝓝 (0 : E), ‖x‖ < 1 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp)
  exact h.mono fun _ hx => cutoff_one hε hx.le

private theorem cutoff_smooth {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (cutoff ε) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    exact (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : E => (1 : ℝ)) 0).congr_of_eventuallyEq
      (cutoff_near_zero hε)
  · have hn : ContDiffAt ℝ 1 (fun x : E => ‖x‖) x := contDiffAt_norm ℝ hx
    have hs : ContDiff ℝ 1 (radialCutoff ε) := by
      unfold radialCutoff
      fun_prop
    exact hs.contDiffAt.comp x hn

private theorem norm_hasFDerivAt {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun x : E => ‖x‖) (innerSL ℝ (‖x‖⁻¹ • x)) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  have hEq : ((1 / (2 * ‖x‖)) : ℝ) • (2 • innerSL ℝ x) =
      innerSL ℝ (‖x‖⁻¹ • x) := by
    ext y
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    field_simp
    simp [two_mul]
  exact hEq ▸ h

private theorem radialCutoff_hasDerivAt (ε r : ℝ) :
    HasDerivAt (radialCutoff ε) (-radialWeight ε r) r := by
  have harg : HasDerivAt (fun t : ℝ => (t - 1) / ε) (1 / ε) r :=
    ((hasDerivAt_id r).sub_const 1).div_const ε
  have hs := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      ((r - 1) / ε)).hasDerivAt.comp r harg
  have hCoeff : -(deriv Real.smoothTransition ((r - 1) / ε) * (1 / ε)) =
      -radialWeight ε r := by unfold radialWeight kernel; ring
  change HasDerivAt (fun t : ℝ => 1 - Real.smoothTransition ((t - 1) / ε)) (-radialWeight ε r) r
  rw [← hCoeff]
  exact hs.const_sub 1

private theorem cutoff_hasFDerivAt {ε : ℝ} (hε : 0 < ε) (x : E) :
    HasFDerivAt (cutoff ε) ((-radialWeight ε ‖x‖) • innerSL ℝ (‖x‖⁻¹ • x)) x := by
  by_cases hx : x = 0
  · subst x
    simpa using (hasFDerivAt_const (1 : ℝ) (0 : E)).congr_of_eventuallyEq (cutoff_near_zero hε)
  · exact (radialCutoff_hasDerivAt ε ‖x‖).comp_hasFDerivAt x (norm_hasFDerivAt hx)

private theorem basis_rebuild (v : E) :
    (∑ i : Fin 4, inner ℝ v (b i) • b i) = v := by
  simpa only [S4StereographicMetric.basis, EuclideanSpace.basisFun_apply, real_inner_comm]
    using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr' v

private theorem divergence_product {ε : ℝ} (hε : 0 < ε) {V : E → E} {x : E}
    (hV : DifferentiableAt ℝ V x) :
    divergence (fun y => cutoff ε y • V y) x =
      cutoff ε x * divergence V x - radialFlux ε V x := by
  let L : E →L[ℝ] ℝ := innerSL ℝ (‖x‖⁻¹ • x)
  have hF : fderiv ℝ (fun y => cutoff ε y • V y) x =
      cutoff ε x • fderiv ℝ V x + ((-radialWeight ε ‖x‖) • L).smulRight (V x) :=
    ((cutoff_hasFDerivAt hε x).smul hV.hasFDerivAt).fderiv
  have hSum : (∑ i : Fin 4, inner ℝ (V x) (b i) * L (b i)) = L (V x) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (fun v => L v) (basis_rebuild (V x))
  unfold divergence radialFlux
  rw [hF]
  calc
    _ = ∑ i : Fin 4, (cutoff ε x * inner ℝ (fderiv ℝ V x (b i)) (b i) +
        (-radialWeight ε ‖x‖) * (inner ℝ (V x) (b i) * L (b i))) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
        real_inner_smul_left]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hSum]
      have hL : L (V x) = inner ℝ (V x) (‖x‖⁻¹ • x) := by
        change inner ℝ (‖x‖⁻¹ • x) (V x) = _
        exact real_inner_comm _ _
      rw [hL]
      ring

private theorem divergence_continuousOn {O : Set E} {V : E → E}
    (hO : IsOpen O) (hV : ContDiffOn ℝ 1 V O) : ContinuousOn (divergence V) O := by
  unfold divergence
  apply continuousOn_finsetSum
  intro i _
  have hF := hV.continuousOn_fderiv_of_isOpen hO le_rfl
  exact (hF.clm_apply continuousOn_const).inner continuousOn_const

run_cmd recordBoundary "ACTUAL_CUTOFF_AND_DIVERGENCE_PRODUCT_CHECKED"

private abbrev enlargedBall (δ : ℝ) : Set E := Metric.closedBall 0 (1 + δ)

private theorem cutoff_boundary_integrals {δ ε : ℝ} (hε : 0 < ε) (hεLe : ε ≤ δ)
    {O : Set E} {V : E → E} (hO : IsOpen O) (hKO : enlargedBall δ ⊆ O)
    (hV : ContDiffOn ℝ 1 V O) :
    Integrable (radialFlux ε V) (volume : Measure E) ∧
      (∫ x in enlargedBall δ, cutoff ε x * divergence V x) = ∫ x, radialFlux ε V x := by
  let W : E → E := fun x => cutoff ε x • V x
  have hK : IsCompact (enlargedBall δ) := isCompact_closedBall _ _
  have hOut {x : E} (hx : x ∉ enlargedBall δ) : 1 + δ < ‖x‖ := by
    simpa only [enlargedBall, Metric.mem_closedBall, dist_zero_right, not_le] using hx
  have hZero {x : E} (hx : x ∉ enlargedBall δ) : W x = 0 := by
    change cutoff ε x • V x = 0
    rw [cutoff_zero hε (by linarith [hOut hx]), zero_smul]
  have hNearZero {x : E} (hx : x ∉ enlargedBall δ) : W =ᶠ[𝓝 x] fun _ => 0 := by
    have hOutside : ∀ᶠ y in 𝓝 x, y ∉ enlargedBall δ := hK.isClosed.isOpen_compl.mem_nhds hx
    exact hOutside.mono fun _ hy => hZero hy
  have hW : ContDiff ℝ 1 W := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ O
    · exact (cutoff_smooth hε).contDiffAt.smul ((hV x hx).contDiffAt (hO.mem_nhds hx))
    · exact (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : E => (0 : E)) x).congr_of_eventuallyEq
        (hNearZero fun hy => hx (hKO hy))
  have hWcompact : HasCompactSupport W :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx =>
      by_contra fun hout => hx (hZero hout)
  have hDivZero (x : E) (hx : x ∉ enlargedBall δ) : divergence W x = 0 := by
    have h := ((hasFDerivAt_const (𝕜 := ℝ) (0 : E) x).congr_of_eventuallyEq (hNearZero hx)).fderiv
    simp [divergence, h]
  have hFluxZero (x : E) (hx : x ∉ enlargedBall δ) : radialFlux ε V x = 0 := by
    have hArg : 1 < (‖x‖ - 1) / ε := (lt_div_iff₀ hε).2 (by linarith [hOut hx])
    rw [radialFlux, radialWeight, kernel_zero_right hArg, zero_div, zero_mul]
  have hProduct (x : E) (hx : x ∈ enlargedBall δ) :
      divergence W x = cutoff ε x * divergence V x - radialFlux ε V x :=
    divergence_product hε (((hV x (hKO hx)).differentiableWithinAt one_ne_zero).differentiableAt
      (hO.mem_nhds (hKO hx)))
  have hDivOn : ContinuousOn (divergence V) (enlargedBall δ) :=
    (divergence_continuousOn hO hV).mono hKO
  have hWeighted : ContinuousOn (fun x => cutoff ε x * divergence V x) (enlargedBall δ) :=
    (cutoff_smooth hε).continuous.continuousOn.mul hDivOn
  have hDivW : ContinuousOn (divergence W) (enlargedBall δ) :=
    (divergence_continuousOn isOpen_univ hW.contDiffOn).mono (subset_univ _)
  have hFlux : ContinuousOn (radialFlux ε V) (enlargedBall δ) :=
    (hWeighted.sub hDivW).congr (fun x hx => by
      change radialFlux ε V x = cutoff ε x * divergence V x - divergence W x
      rw [hProduct x hx]
      ring)
  have hFluxOn : IntegrableOn (radialFlux ε V) (enlargedBall δ) (volume : Measure E) :=
    hFlux.integrableOn_compact hK
  have hFluxSupport : Function.support (radialFlux ε V) ⊆ enlargedBall δ :=
    fun x hx => by_contra fun hOut => hx (hFluxZero x hOut)
  refine ⟨(integrableOn_iff_integrable_of_support_subset hFluxSupport).1 hFluxOn, ?_⟩
  have hApply : (∫ x, divergence W x ∂(volume : Measure E)) = 0 :=
    S4ChartCompactlySupportedDivergence.chart_integral_divergence_eq_zero_of_compactSupport
      W hW hWcompact
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hDivZero,
    setIntegral_congr_fun hK.isClosed.measurableSet hProduct,
    integral_sub (hWeighted.integrableOn_compact hK) hFluxOn] at hApply
  exact (sub_eq_zero.mp hApply).trans (setIntegral_eq_integral_of_forall_compl_eq_zero hFluxZero)

run_cmd recordBoundary "ACTUAL_B215_CUTOFF_BALANCE_CHECKED"

private theorem radial_substitution {ε : ℝ} (hε : 0 < ε) (φ : ℝ → ℝ) :
    (∫ r in Ioi (0 : ℝ), r^3 * (radialWeight ε r * φ r)) =
      ∫ s in (0 : ℝ)..1, kernel s * (1 + ε*s)^3 * φ (1 + ε*s) := by
  let H : ℝ → ℝ := fun r => r^3 * (radialWeight ε r * φ r)
  have hOutside (r : ℝ) (hr : r ∉ Icc (1 : ℝ) (1 + ε)) : H r = 0 := by
    have hh : r < 1 ∨ 1 + ε < r := by
      by_cases h₁ : r < 1
      · exact Or.inl h₁
      · exact Or.inr (lt_of_not_ge fun h₂ => hr ⟨le_of_not_gt h₁, h₂⟩)
    have hZero : kernel ((r - 1) / ε) = 0 := by
      rcases hh with hLow | hHigh
      · exact kernel_zero_left (div_neg_of_neg_of_pos (sub_neg.mpr hLow) hε)
      · exact kernel_zero_right ((lt_div_iff₀ hε).2 (by linarith))
    simp [H, radialWeight, hZero]
  have hOutsidePos (r : ℝ) (hr : r ∉ Ioi (0 : ℝ)) : H r = 0 :=
    hOutside r fun h => hr (lt_of_lt_of_le zero_lt_one h.1)
  change (∫ r in Ioi (0 : ℝ), H r) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hOutsidePos,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hOutside,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : (1:ℝ) ≤ 1+ε)]
  calc
    _ = ε * (∫ s in (0 : ℝ)..1, H (1+ε*s)) := by
      simpa only [mul_zero, add_zero, mul_one, smul_eq_mul] using
        (intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) H ε 1).symm
    _ = _ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      have hArg : (1 + ε * s - 1) / ε = s := by field_simp; ring
      simp only [H, radialWeight, hArg]
      field_simp

private theorem shell_integral_eq {ε : ℝ} (hε : 0 < ε) (V : E → E)
    (hInt : Integrable (radialFlux ε V) (volume : Measure E)) :
    (∫ x, radialFlux ε V x) =
      ∫ u : S, (∫ s in (0 : ℝ)..1,
        kernel s * (1 + ε*s)^3 * inner ℝ (V ((1 + ε*s) • (u : E))) (u : E)) ∂σ := by
  rw [polar_integral _ hInt]
  apply integral_congr_ae
  filter_upwards with u
  rw [← radial_substitution hε (fun r => inner ℝ (V (r • (u : E))) (u : E))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r (hr : 0 < r)
  change r^3 * radialFlux ε V (r • (u : E)) =
    r^3 * (radialWeight ε r * inner ℝ (V (r • (u : E))) (u : E))
  rw [radialFlux, norm_radius_smul u hr.le, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

run_cmd recordBoundary "ACTUAL_RADIAL_R_CUBED_SUBSTITUTION_CHECKED"

private theorem cutoff_divergence_limit {δ : ℝ} (hδ : 0 < δ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hεZero : Tendsto ε atTop (𝓝 0)) {V : E → E}
    (hDiv : ContinuousOn (divergence V) (enlargedBall δ)) :
    Tendsto (fun n => ∫ x in enlargedBall δ, cutoff (ε n) x * divergence V x)
      atTop (𝓝 (∫ x in D, divergence V x)) := by
  let μ := (volume : Measure E).restrict (enlargedBall δ)
  have hK : IsCompact (enlargedBall δ) := isCompact_closedBall _ _
  have hD : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  have hDK : D ⊆ enlargedBall δ := Metric.closedBall_subset_closedBall (by linarith)
  have hTarget : (∫ x, D.indicator (divergence V) x ∂μ) = ∫ x in D, divergence V x := by
    rw [integral_indicator hD]
    change (∫ x, divergence V x ∂(((volume : Measure E).restrict (enlargedBall δ)).restrict D)) = _
    rw [Measure.restrict_restrict hD, Set.inter_eq_left.mpr hDK]
  rw [← hTarget]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖divergence V x‖)
  · intro n
    exact (((cutoff_smooth (hε n)).continuous.continuousOn.mul hDiv).integrableOn_compact
      hK).aestronglyMeasurable
  · exact (hDiv.integrableOn_compact hK).norm
  · intro n
    exact ae_of_all _ fun x => by
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (cutoff_abs_le_one _ _)
  · apply ae_of_all
    intro x
    by_cases hx : x ∈ D
    · have hnorm : ‖x‖ ≤ 1 := by simpa [D, Metric.mem_closedBall, dist_zero_right] using hx
      simpa only [Set.indicator_of_mem hx, cutoff_one (hε _) hnorm, one_mul] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => divergence V x) atTop (𝓝 (divergence V x)))
    · have hnorm : 1 < ‖x‖ := by
        simpa [D, Metric.mem_closedBall, dist_zero_right] using hx
      have hSmall := hεZero.eventually (gt_mem_nhds (sub_pos.mpr hnorm))
      rw [Set.indicator_of_notMem hx]
      refine tendsto_const_nhds.congr' (hSmall.mono fun n hn => ?_)
      change 0 = cutoff (ε n) x * divergence V x
      rw [cutoff_zero (hε n) (by linarith), zero_mul]

run_cmd recordBoundary "EXACT_CLOSED_BALL_DOMINATED_LIMIT_CHECKED"

private theorem shell_flux_limit {δ : ℝ} (hδ : 0 < δ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεLe : ∀ n, ε n ≤ δ)
    (hεZero : Tendsto ε atTop (𝓝 0)) {V : E → E}
    (hV : ContinuousOn V (enlargedBall δ)) :
    Tendsto (fun n => ∫ u : S, (∫ s in (0 : ℝ)..1,
        kernel s * (1 + ε n*s)^3 * inner ℝ (V ((1 + ε n*s) • (u : E))) (u : E)) ∂σ)
      atTop (𝓝 (∫ u : S, inner ℝ (V (u : E)) (u : E) ∂σ)) := by
  let J : Set ℝ := Icc 0 1
  let P : Set (S × ℝ) := univ ×ˢ J
  let μ := σ.prod ((volume : Measure ℝ).restrict J)
  let R : ℝ × (S × ℝ) → ℝ := fun y => 1 + y.1 * y.2.2
  let point : ℝ × (S × ℝ) → E := fun y => R y • (y.2.1 : E)
  let F : ℝ → S × ℝ → ℝ :=
    fun t z => kernel z.2 * R (t,z)^3 * inner ℝ (V (point (t,z))) (z.1 : E)
  let Pδ : Set (ℝ × (S × ℝ)) := Icc 0 δ ×ˢ P
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hP : IsCompact P := isCompact_univ.prod isCompact_Icc
  have hPδ : IsCompact Pδ := isCompact_Icc.prod hP
  have hProd : μ = (σ.prod (volume : Measure ℝ)).restrict P := by
    change σ.prod ((volume : Measure ℝ).restrict J) = (σ.prod (volume : Measure ℝ)).restrict (univ ×ˢ J)
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hcR : Continuous R := by unfold R; fun_prop
  have hcPoint : Continuous point := by unfold point; fun_prop
  have hMaps : MapsTo point Pδ (enlargedBall δ) := by
    rintro ⟨t, u, s⟩ ⟨⟨ht₀,htδ⟩, _, ⟨hs₀,hs₁⟩⟩
    have hts₀ : 0 ≤ t*s := mul_nonneg ht₀ hs₀
    have hts : t*s ≤ δ := (mul_le_of_le_one_right ht₀ hs₁).trans htδ
    change (1 + t*s) • (u : E) ∈ Metric.closedBall 0 (1+δ)
    rw [Metric.mem_closedBall, dist_zero_right, norm_radius_smul u (by linarith)]
    linarith
  have hJoint : ContinuousOn (fun y : ℝ × (S × ℝ) => F y.1 y.2) Pδ :=
    (((kernel_continuous.comp (continuous_snd.comp continuous_snd)).mul
      (hcR.pow 3)).continuousOn).mul
      ((hV.comp hcPoint.continuousOn hMaps).inner
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).continuousOn)
  have hSlice (t : ℝ) (ht : t ∈ Icc 0 δ) : ContinuousOn (F t) P :=
    hJoint.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz => ⟨ht,hz⟩
  have hInt (t : ℝ) (ht : t ∈ Icc 0 δ) : Integrable (F t) μ := by
    rw [hProd]
    exact (hSlice t ht).integrableOn_compact hP
  have hOuter (t : ℝ) (ht : t ∈ Icc 0 δ) :
      (∫ u : S, (∫ s in (0 : ℝ)..1, F t (u,s)) ∂σ) = ∫ z, F t z ∂μ := by
    have heq := integral_prod _ (hInt t ht)
    change (∫ z, F t z ∂μ) = (∫ u : S, (∫ s in J, F t (u,s)) ∂σ) at heq
    rw [heq]
    apply integral_congr_ae
    filter_upwards with u
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_Icc_eq_integral_Ioc.symm
  have hZeroValue :
      (∫ u : S, (∫ s in (0 : ℝ)..1, F 0 (u,s)) ∂σ) =
        ∫ u : S, inner ℝ (V (u : E)) (u : E) ∂σ := by
    apply integral_congr_ae
    filter_upwards with u
    simp only [F, R, point, zero_mul, add_zero, one_pow, mul_one, one_smul,
      intervalIntegral.integral_mul_const, kernel_mass, one_mul]
  have hMem : ∀ᵐ z ∂μ, z ∈ P := by
    rw [hProd]
    exact ae_restrict_mem (MeasurableSet.prod MeasurableSet.univ measurableSet_Icc)
  obtain ⟨C, hC⟩ := hPδ.exists_bound_of_continuousOn hJoint
  have hεMem (n : ℕ) : ε n ∈ Icc 0 δ := ⟨(hε n).le, hεLe n⟩
  have h0Mem : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl,hδ.le⟩
  have hLimit : Tendsto (fun n => ∫ z, F (ε n) z ∂μ) atTop (𝓝 (∫ z, F 0 z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · exact fun n => (hInt _ (hεMem n)).aestronglyMeasurable
    · have : IsFiniteMeasure ((volume : Measure ℝ).restrict J) :=
        Real.isFiniteMeasure_restrict_Icc _ _
      have : IsFiniteMeasure μ := inferInstanceAs <| IsFiniteMeasure (σ.prod ((volume : Measure ℝ).restrict J))
      exact integrable_const _
    · exact fun n => hMem.mono fun z hz => hC (ε n,z) ⟨hεMem n,hz⟩
    · apply hMem.mono
      intro z hz
      have hPair : Tendsto (fun n => (ε n,z)) atTop (𝓝[Pδ] (0,z)) :=
        tendsto_nhdsWithin_iff.2 ⟨hεZero.prodMk_nhds tendsto_const_nhds,
          Eventually.of_forall fun n => ⟨hεMem n,hz⟩⟩
      exact (hJoint (0,z) (show (0,z) ∈ Pδ from ⟨h0Mem,hz⟩)).tendsto.comp hPair
  have hEnd : (∫ z, F 0 z ∂μ) = ∫ u : S, inner ℝ (V (u : E)) (u : E) ∂σ :=
    (hOuter 0 h0Mem).symm.trans hZeroValue
  rw [hEnd] at hLimit
  exact hLimit.congr' (Eventually.of_forall fun n => (hOuter (ε n) (hεMem n)).symm)

run_cmd recordBoundary "ACTUAL_SPHERE_PRODUCT_DOMINATED_LIMIT_CHECKED"

private theorem exists_enlargement {O : Set E} (hO : IsOpen O) (hD : D ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ enlargedBall δ ⊆ O := by
  obtain ⟨δ, hδ, hK⟩ := (isCompact_closedBall (0 : E) 1).exists_cthickening_subset_open hO hD
  refine ⟨δ, hδ, fun x hx => hK ?_⟩
  change x ∈ Metric.cthickening δ D
  by_cases hSmall : ‖x‖ ≤ 1
  · exact Metric.self_subset_cthickening _ (by simpa [D, Metric.mem_closedBall, dist_zero_right])
  · have hLarge : 1 < ‖x‖ := lt_of_not_ge hSmall
    have hNorm : 0 < ‖x‖ := zero_lt_one.trans hLarge
    let y : E := ‖x‖⁻¹ • x
    have hy : ‖y‖ = 1 := by
      change ‖‖x‖⁻¹ • x‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNorm), inv_mul_cancel₀ hNorm.ne']
    have hReconstruct : ‖x‖ • y = x := by
      change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hNorm.ne', one_smul]
    have hDiff : x - y = (‖x‖ - 1) • y := by rw [sub_smul, one_smul, hReconstruct]
    have hxBound : ‖x‖ ≤ 1 + δ := by
      simpa only [enlargedBall, Metric.mem_closedBall, dist_zero_right] using hx
    apply Metric.mem_cthickening_of_dist_le x y δ D
    · change y ∈ Metric.closedBall 0 1
      rw [Metric.mem_closedBall, dist_zero_right, hy]
    · rw [dist_eq_norm, hDiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hLarge.le),
        hy, mul_one]
      linarith

private theorem boundary_flux_eq {O : Set E} {V : E → E} (hO : IsOpen O)
    (hD : D ⊆ O) (hV : ContDiffOn ℝ 1 V O) :
      (∫ x in D, divergence V x) = ∫ u : S, inner ℝ (V (u : E)) (u : E) ∂σ := by
  obtain ⟨δ, hδ, hKO⟩ := exists_enlargement hO hD
  let ε (n : ℕ) : ℝ := δ / (Nat.succ n : ℝ)
  have hε (n : ℕ) : 0 < ε n := div_pos hδ (by exact_mod_cast Nat.succ_pos n)
  have hεLe (n : ℕ) : ε n ≤ δ :=
    div_le_self hδ.le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have hεZero : Tendsto ε atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 1)
  have hBall := cutoff_divergence_limit hδ ε hε hεZero
    ((divergence_continuousOn hO hV).mono hKO)
  have hSphere := shell_flux_limit hδ ε hε hεLe hεZero (hV.continuousOn.mono hKO)
  have hSame (n : ℕ) :
      (∫ x in enlargedBall δ, cutoff (ε n) x * divergence V x) =
        ∫ u : S, (∫ s in (0 : ℝ)..1, kernel s * (1 + ε n*s)^3 *
          inner ℝ (V ((1 + ε n*s) • (u : E))) (u : E)) ∂σ := by
    obtain ⟨hInt, hIntEq⟩ := cutoff_boundary_integrals (hε n) (hεLe n) hO hKO hV
    exact hIntEq.trans (shell_integral_eq (hε n) V hInt)
  exact tendsto_nhds_unique hBall
    (hSphere.congr' (Eventually.of_forall fun n => (hSame n).symm))

run_cmd recordBoundary "ORIGINAL_BOUNDARY_FLUX_LIMITS_IDENTIFIED"


run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_original_four_ball_divergence_is_its_positive_boundary_flux :
let E4 := S4StereographicMetric.E4;
let D := Metric.closedBall (0 : E4) 1;
let S := ↥(Metric.sphere (0 : E4) 1);
let σ := (volume : Measure E4).toSphere;
let b := S4StereographicMetric.basis;
σ.real (Set.univ : Set S) = 2 * Real.pi^2 ∧
∀ (O : Set E4) (V : E4 → E4),
  IsOpen O → D ⊆ O → ContDiffOn ℝ 1 V O →
  let div := fun x : E4 => ∑ i : Fin 4, inner ℝ (fderiv ℝ V x (b i)) (b i);
  let outward := fun u : S => inner ℝ (V (u : E4)) (u : E4);
  IntegrableOn div D (volume : Measure E4) ∧
  Integrable outward σ ∧
  (∫ x in D, div x ∂(volume : Measure E4)) = ∫ u : S, outward u ∂σ
:= by
  run_tac do liftM (recordBoundary "EXACT_PUBLIC_PROOF_ENTER")
  intro E4 unitBall sphere area basis
  refine ⟨sphere_total_area, ?_⟩
  intro O V hO hD hV div outward
  have hDiv : IntegrableOn div unitBall (volume : Measure E4) :=
    ((divergence_continuousOn hO hV).mono hD).integrableOn_compact (isCompact_closedBall _ _)
  have hSphere : Continuous (fun u : S => V (u : E)) := by
    apply hV.continuousOn.comp_continuous continuous_subtype_val
    intro u
    apply hD
    change (u : E) ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall, dist_zero_right, unit_norm u]
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hOutward : Integrable outward area :=
    (hSphere.inner continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact ⟨hDiv, hOutward, boundary_flux_eq hO hD hV⟩


run_cmd recordBoundary "ORIGINAL_POSITIVE_FLUX_THEOREM_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalFourBallBoundaryFlux
