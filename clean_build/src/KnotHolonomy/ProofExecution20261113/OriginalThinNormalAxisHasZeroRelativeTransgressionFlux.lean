import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open Set Filter Function MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BigOperators _root_.Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalThinNormalAxisHasZeroRelativeTransgressionFlux

private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev μ := (volume : Measure X)

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B841:{label}:NOT_PASS {← IO.monoMsNow}"
  let e ← IO.getStderr
  e.putStrLn message
  e.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f3c7b868c3d8_B841_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev coord (i : Fin 4) : X →L[ℝ] ℝ := EuclideanSpace.proj i
private abbrev normal (x : X) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I
private abbrev offAxis : Set X := {x : X | normal x ≠ 0}
private abbrev normalSq (x : X) : ℝ := x 2 ^ 2 + x 3 ^ 2
private abbrev ε (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
private abbrev argument (j : ℕ) (x : X) : ℝ := normalSq x / (ε j)^2 - 1
private abbrev cutoff (j : ℕ) (x : X) : ℝ := Real.smoothTransition (argument j x)

private theorem normal_re (x : X) : (normal x).re = x 2 := by simp [normal, Complex.mul_re]
private theorem normal_im (x : X) : (normal x).im = x 3 := by simp [normal, Complex.mul_im]

private theorem normal_sq (x : X) : normalSq x = ‖normal x‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, normal_re, normal_im]
  simp [normalSq, pow_two]

private theorem continuous_normal : Continuous normal := by
  have h (i : Fin 4) : Continuous (fun x : X => x i) := (coord i).continuous
  unfold normal
  fun_prop

private theorem open_offAxis : IsOpen offAxis := isOpen_ne_fun continuous_normal continuous_const

private theorem ae_offAxis : ∀ᵐ x ∂μ, x ∈ offAxis := by
  let L := (coord 3).toLinearMap
  have hNe : LinearMap.ker L ≠ ⊤ := by
    intro h
    have hmem : b 3 ∈ LinearMap.ker L := h ▸ Submodule.mem_top
    have hz : L (b 3) = 0 := LinearMap.mem_ker.mp hmem
    have hu : L (b 3) = 1 := by
      change (b 3) 3 = 1
      simp [S4StereographicMetric.basis]
    exact one_ne_zero (hu.symm.trans hz)
  have hsub : offAxisᶜ ⊆ (LinearMap.ker L : Set X) := by
    intro x hx
    have h0 : normal x = 0 := not_not.mp hx
    apply LinearMap.mem_ker.mpr
    change x 3 = 0
    simpa only [normal_im, Complex.zero_im] using congrArg Complex.im h0
  change μ offAxisᶜ = 0
  exact measure_mono_null hsub (Measure.addHaar_submodule μ _ hNe)

private theorem epsilon_sq_pos (j : ℕ) : 0 < (ε j)^2 := by
  unfold ε
  positivity

private theorem argument_smooth (j : ℕ) : ContDiff ℝ ∞ (argument j) := by
  have h (i : Fin 4) : ContDiff ℝ ∞ (fun x : X => x i) := (coord i).contDiff
  unfold argument normalSq
  fun_prop

private theorem cutoff_smooth (j : ℕ) : ContDiff ℝ ∞ (cutoff j) :=
  Real.smoothTransition.contDiff.comp (argument_smooth j)

private theorem germ_low (j : ℕ) {x : X} (h : argument j x < 0) :
    cutoff j =ᶠ[𝓝 x] (fun _ => 0) := by
  have ha : ContinuousAt (argument j) x := (argument_smooth j).continuous.continuousAt
  filter_upwards [ha.eventually (gt_mem_nhds h)] with y hy
  exact Real.smoothTransition.zero_of_nonpos hy.le

private theorem germ_high (j : ℕ) {x : X} (h : 1 < argument j x) :
    cutoff j =ᶠ[𝓝 x] (fun _ => 1) := by
  have ha : ContinuousAt (argument j) x := (argument_smooth j).continuous.continuousAt
  filter_upwards [ha.eventually (lt_mem_nhds h)] with y hy
  exact Real.smoothTransition.one_of_one_le hy.le

private theorem derivative_of_constant_germ {f : X → ℝ} {x : X} {c : ℝ}
    (h : f =ᶠ[𝓝 x] (fun _ => c)) (v : X) : fderiv ℝ f x v = 0 := by
  rw [h.fderiv_eq]
  simp

private theorem low_on_axis (j : ℕ) {x : X} (hx : x ∉ offAxis) : argument j x < 0 := by
  have h0 : normal x = 0 := not_not.mp hx
  unfold argument
  rw [normal_sq, h0]
  norm_num

private theorem eventual_high {x : X} (hx : x ∈ offAxis) :
    ∀ᶠ j : ℕ in atTop, 1 < argument j x := by
  have he : Tendsto ε atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hzero : Tendsto (fun j => 2 * (ε j)^2) atTop (𝓝 (0 : ℝ)) := by
    simpa using (he.pow 2).const_mul 2
  have hxpos : 0 < normalSq x := by
    rw [normal_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  filter_upwards [hzero.eventually (gt_mem_nhds hxpos)] with j hj
  have h := (lt_div_iff₀ (epsilon_sq_pos j)).mpr hj
  change 1 < normalSq x / (ε j)^2 - 1
  linarith

/-- A smooth scalar factor that vanishes near each point of the axis gives a
global smooth extension of a coefficient defined smoothly off the axis. -/
private theorem smooth_masked (a : X → ℂ) (ha : ContDiffOn ℝ ∞ a offAxis)
    (m : X → ℝ) (hm : ContDiff ℝ ∞ m) (hzero : ∀ x ∉ offAxis, m =ᶠ[𝓝 x] (fun _ => 0)) :
    ContDiff ℝ ∞ (fun x => m x • a x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ offAxis
  · exact hm.contDiffAt.smul ((ha x hx).contDiffAt (open_offAxis.mem_nhds hx))
  · have h : (fun y => m y • a y) =ᶠ[𝓝 x] fun _ : X => (0 : ℂ) := by
      filter_upwards [hzero x hx] with y hy
      simp [hy]
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq h

private theorem support_masked {K : Set X} (hK : IsCompact K) (a : X → ℂ)
    (ha : support a ⊆ K) (m : X → ℝ) : HasCompactSupport (fun x => m x • a x) := by
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro x hx
  apply ha
  intro hz
  exact hx (by simp [hz])

private theorem cutoff_masked (j : ℕ) (a : X → ℂ) (ha : ContDiffOn ℝ ∞ a offAxis) :
    ContDiff ℝ ∞ (fun x => cutoff j x • a x) :=
  smooth_masked a ha (cutoff j) (cutoff_smooth j) (fun _ hx => germ_low j (low_on_axis j hx))

private theorem derivative_masked (j : ℕ) (v : X) (a : X → ℂ)
    (ha : ContDiffOn ℝ ∞ a offAxis) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ (cutoff j) x v • a x) := by
  apply smooth_masked a ha (fun x => fderiv ℝ (cutoff j) x v)
  · exact ((cutoff_smooth j).fderiv_right (by simp)).clm_apply contDiff_const
  · intro x hx
    have hc : ContinuousAt (argument j) x := (argument_smooth j).continuous.continuousAt
    filter_upwards [hc.eventually (gt_mem_nhds (low_on_axis j hx))] with y hy
    exact derivative_of_constant_germ (germ_low j hy) v

run_cmd recordBoundary "FIXED_AXIS_NULL_AND_SMOOTH_COMPACT_MASKS"

private theorem zero_directional_integral (a : X → ℂ) (ha : ContDiff ℝ ∞ a)
    (hs : HasCompactSupport a) (v : X) :
    Integrable (fun x => fderiv ℝ a x v) μ ∧ (∫ x, fderiv ℝ a x v ∂μ) = 0 := by
  have hi : Integrable (fun x => fderiv ℝ a x v) μ :=
    (((ha.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ v)
  refine ⟨hi, ?_⟩
  have hp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := μ) (f := fun _ : X => (1 : ℝ)) (g := a) (v := v)
    (by simp) (by simpa using hi) (by simpa using ha.continuous.integrable_of_hasCompactSupport hs)
    (fun _ _ => differentiableAt_const _) (fun x _ => ha.differentiable (by simp) x)
  simpa using hp

private theorem masked_density_integrable (density : X → ℂ) (hd : Integrable density μ) (j : ℕ) :
    Integrable (fun x => cutoff j x • density x) μ := by
  apply hd.norm.mono' ((cutoff_smooth j).continuous.aestronglyMeasurable.smul hd.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  change ‖cutoff j x • density x‖ ≤ ‖density x‖
  rw [norm_smul_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

private abbrev errorTerm (T : Fin 4 → X → ℂ) (j : ℕ) (x : X) : ℂ :=
  ∑ i : Fin 4, fderiv ℝ (cutoff j) x (b i) • T i x

private theorem exact_integral_identity {K : Set X} (hK : IsCompact K) (T : Fin 4 → X → ℂ)
    (hT : ∀ i, ContDiffOn ℝ ∞ (T i) offAxis ∧ support (T i) ⊆ K)
    (density : X → ℂ) (hd : Integrable density μ)
    (hDensity : ∀ x ∈ offAxis, density x = ∑ i : Fin 4, fderiv ℝ (T i) x (b i)) (j : ℕ) :
    Integrable (errorTerm T j) μ ∧
      (∫ x, cutoff j x • density x ∂μ) = -(∫ x, errorTerm T j x ∂μ) := by
  let a := fun (i : Fin 4) (x : X) => cutoff j x • T i x
  have hErr : Integrable (errorTerm T j) μ := by
    exact integrable_finsetSum _ fun i _ =>
      Continuous.integrable_of_hasCompactSupport
        (derivative_masked j (b i) (T i) (hT i).1).continuous
        (support_masked hK (T i) (hT i).2 (fun x => fderiv ℝ (cutoff j) x (b i)))
  have hA (i : Fin 4) := zero_directional_integral (a i) (cutoff_masked j (T i) (hT i).1)
    (support_masked hK (T i) (hT i).2 (cutoff j)) (b i)
  have hSum0 : (∫ x, (∑ i : Fin 4, fderiv ℝ (a i) x (b i)) ∂μ) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hA i).1)]
    simp only [fun i => (hA i).2, Finset.sum_const_zero]
  have hEq : (fun x => ∑ i : Fin 4, fderiv ℝ (a i) x (b i)) =ᵐ[μ]
      fun x => cutoff j x • density x + errorTerm T j x := by
    filter_upwards [ae_offAxis] with x hx
    have hDiff (i : Fin 4) : DifferentiableAt ℝ (T i) x :=
      (((hT i).1 x hx).contDiffAt (open_offAxis.mem_nhds hx)).differentiableAt (by simp)
    have hLeibniz (i : Fin 4) : fderiv ℝ (a i) x (b i) =
        cutoff j x • fderiv ℝ (T i) x (b i) + fderiv ℝ (cutoff j) x (b i) • T i x := by
      have h := fderiv_fun_smul ((cutoff_smooth j).differentiable (by simp) x) (hDiff i)
      exact congrArg (fun L : X →L[ℝ] ℂ => L (b i)) h
    simp_rw [hLeibniz]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← hDensity x hx]
  have hI := (integral_congr_ae hEq).symm.trans hSum0
  rw [integral_add (masked_density_integrable density hd j) hErr] at hI
  exact ⟨hErr, eq_neg_of_add_eq_zero_left hI⟩

run_cmd recordBoundary "LITERAL_MASK_ERROR_IDENTITY_BY_DERIVATIVE_INTEGRALS"

private abbrev normalSlope (x v : X) : ℝ := 2 * x 2 * v 2 + 2 * x 3 * v 3

private theorem normalSq_hasFDeriv (x : X) :
    HasFDerivAt normalSq ((2 * x 2) • coord 2 + (2 * x 3) • coord 3) x := by
  have hc (i : Fin 4) : HasFDerivAt (fun y : X => y i) (coord i) x := (coord i).hasFDerivAt
  convert ((hc 2).mul (hc 2)).add ((hc 3).mul (hc 3)) using 1
  · funext y
    simp [normalSq, pow_two]
  · ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring

private theorem cutoff_fderiv_formula (j : ℕ) (x v : X) :
    fderiv ℝ (cutoff j) x v =
      deriv Real.smoothTransition (argument j x) * (normalSlope x v / (ε j)^2) := by
  let L := (2 * x 2) • coord 2 + (2 * x 3) • coord 3
  have harg : HasFDerivAt (argument j) (((ε j)^2)⁻¹ • L) x := by
    convert ((normalSq_hasFDeriv x).const_smul ((ε j)^2)⁻¹).sub_const 1 using 1
    funext y
    change normalSq y / (ε j)^2 - 1 = ((ε j)^2)⁻¹ * normalSq y - 1
    rw [div_eq_mul_inv, mul_comm]
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : DifferentiableAt ℝ Real.smoothTransition (argument j x) := hs.differentiable (by simp) _
  have hcut : HasFDerivAt (cutoff j) (deriv Real.smoothTransition (argument j x) • (((ε j)^2)⁻¹ • L)) x :=
    hd.hasDerivAt.comp_hasFDerivAt x harg
  calc
    _ = (deriv Real.smoothTransition (argument j x) • (((ε j)^2)⁻¹ • L)) v :=
      congrArg (fun A : X →L[ℝ] ℝ => A v) hcut.fderiv
    _ = _ := by
      simp only [smul_apply, smul_eq_mul, L, add_apply, div_eq_mul_inv]
      change _ * (_ * (2 * x 2 * v 2 + 2 * x 3 * v 3)) = _
      rw [normalSlope, mul_comm (((ε j)^2)⁻¹)]

private theorem slope_bound (x : X) (i : Fin 4) : ‖normalSlope x (b i)‖ ≤ 2 * ‖normal x‖ := by
  have h2 : |x 2| ≤ ‖normal x‖ := by rw [← normal_re]; exact Complex.abs_re_le_norm _
  have h3 : |x 3| ≤ ‖normal x‖ := by rw [← normal_im]; exact Complex.abs_im_le_norm _
  fin_cases i <;> simp [normalSlope, S4StereographicMetric.basis, norm_mul, Real.norm_eq_abs] <;> linarith

private theorem derivative_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv Real.smoothTransition t‖ ≤ M := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : Continuous (deriv Real.smoothTransition) := hs.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max 0 M, le_max_left _ _, fun t ht => (hM t ht).trans (le_max_right _ _)⟩

private theorem component_error_bound (T : Fin 4 → X → ℂ) (C M : ℝ) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hT : ∀ (i : Fin 4) (x : X), ‖T i x‖ ≤ C * ‖normal x‖)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv Real.smoothTransition t‖ ≤ M)
    (j : ℕ) (x : X) (i : Fin 4) :
    ‖fderiv ℝ (cutoff j) x (b i) • T i x‖ ≤ 4 * M * C := by
  by_cases ht : argument j x ∈ Set.Icc (0 : ℝ) 1
  · have ha : (0 : ℝ) ≤ argument j x ∧ argument j x ≤ 1 := ht
    have hr : normalSq x / (ε j)^2 ≤ 2 := by
      have ha' := ha.2
      change normalSq x / (ε j)^2 - 1 ≤ 1 at ha'
      linarith
    calc
      _ = ‖deriv Real.smoothTransition (argument j x)‖ *
          (‖normalSlope x (b i)‖ / (ε j)^2) * ‖T i x‖ := by
        rw [cutoff_fderiv_formula, norm_smul, norm_mul, norm_div, Real.norm_of_nonneg (epsilon_sq_pos j).le]
      _ ≤ M * (2 * ‖normal x‖ / (ε j)^2) * (C * ‖normal x‖) := by
        gcongr
        · exact hd (argument j x) ht
        · exact slope_bound x i
        · exact hT i x
      _ = (2 * M * C) * (normalSq x / (ε j)^2) := by rw [normal_sq]; ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * M * C by positivity)
        linarith
  · have h0 : fderiv ℝ (cutoff j) x (b i) = 0 := by
      rcases lt_or_ge (argument j x) 0 with hl | hl
      · exact derivative_of_constant_germ (germ_low j hl) (b i)
      · have hh : 1 < argument j x := lt_of_not_ge fun h => ht ⟨hl, h⟩
        exact derivative_of_constant_germ (germ_high j hh) (b i)
    rw [h0, zero_smul, norm_zero]
    positivity

private theorem dominated_error {K : Set X} (T : Fin 4 → X → ℂ) (C M : ℝ) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hK : ∀ i, support (T i) ⊆ K)
    (hT : ∀ (i : Fin 4) (x : X), ‖T i x‖ ≤ C * ‖normal x‖)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv Real.smoothTransition t‖ ≤ M)
    (j : ℕ) (x : X) :
    ‖errorTerm T j x‖ ≤ K.indicator (fun _ => 16 * M * C) x := by
  classical
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
    calc
      _ ≤ ∑ i : Fin 4, ‖fderiv ℝ (cutoff j) x (b i) • T i x‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 4, 4 * M * C := Finset.sum_le_sum (fun i _ => component_error_bound T C M hC hM hT hd j x i)
      _ = _ := by simp; ring
  · have h0 (i : Fin 4) : T i x = 0 := by
      by_contra hh
      exact hx (hK i hh)
    simp [errorTerm, h0, Set.indicator_of_notMem hx]

run_cmd recordBoundary "ORIGINAL_NORMAL_ANNULUS_GIVES_UNIFORM_COMPACT_DOMINATOR"

private theorem error_tends_zero {K : Set X} (hK : IsCompact K) (T : Fin 4 → X → ℂ)
    (hSupp : ∀ i, support (T i) ⊆ K) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ (i : Fin 4) (x : X), ‖T i x‖ ≤ C * ‖normal x‖)
    (hErr : ∀ j, Integrable (errorTerm T j) μ) :
    Tendsto (fun j => ∫ x, errorTerm T j x ∂μ) atTop (𝓝 0) := by
  obtain ⟨M, hM, hd⟩ := derivative_bound
  let dom : X → ℝ := K.indicator (fun _ => 16 * M * C)
  have hdom : Integrable dom μ :=
    (integrable_indicator_iff hK.isClosed.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun j => errorTerm T j x) atTop (𝓝 (0 : ℂ)) := by
    filter_upwards [ae_offAxis] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [eventual_high hx] with j hj
    have h0 (i : Fin 4) : fderiv ℝ (cutoff j) x (b i) = 0 :=
      derivative_of_constant_germ (germ_high j hj) (b i)
    simp [errorTerm, h0]
  have h := tendsto_integral_of_dominated_convergence (F := errorTerm T) (f := fun _ => (0 : ℂ))
    (μ := μ) dom (fun j => (hErr j).aestronglyMeasurable) hdom
    (fun j => Eventually.of_forall (dominated_error T C M hC hM hSupp hT hd j)) hlim
  simpa using h

private theorem masked_density_tends (density : X → ℂ) (hd : Integrable density μ) :
    Tendsto (fun j : ℕ => ∫ x, cutoff j x • density x ∂μ) atTop (𝓝 (∫ x, density x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖density x‖)
  · exact fun j => (masked_density_integrable density hd j).aestronglyMeasurable
  · exact hd.norm
  · intro j
    apply Eventually.of_forall
    intro x
    rw [norm_smul_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · filter_upwards [ae_offAxis] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [eventual_high hx] with j hj
    rw [(germ_high j hj).eq_of_nhds, one_smul]

run_cmd recordBoundary "BOTH_ORIGINAL_DOMINATED_CONVERGENCE_LIMITS"


run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.unusedTactic false in
theorem the_original_thin_normal_axis_has_zero_relative_transgression_flux :
let E4 := S4StereographicMetric.E4;
let b := S4StereographicMetric.basis;
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let O := {x : E4 | z4 x ≠ 0};
let eps := fun j : ℕ => ((j : ℝ) + 1)⁻¹;
let chi := fun (j : ℕ) (x : E4) =>
  Real.smoothTransition ((x 2 ^ 2 + x 3 ^ 2) / (eps j)^2 - 1);
∀ (K : Set E4) (T : Fin 4 → E4 → ℂ) (density : E4 → ℂ),
  IsCompact K →
  (∀ i : Fin 4, ContDiffOn ℝ ∞ (T i) O ∧ Function.support (T i) ⊆ K) →
  (∃ C ≥ (0 : ℝ), ∀ (i : Fin 4) (x : E4), ‖T i x‖ ≤ C * ‖z4 x‖) →
  Integrable density (volume : Measure E4) →
  (∀ x ∈ O, density x = ∑ i : Fin 4, fderiv ℝ (T i) x (b i)) →
  let err := fun (j : ℕ) (x : E4) => ∑ i : Fin 4, (fderiv ℝ (chi j) x (b i)) • T i x;
  (∀ j : ℕ, Integrable (err j) (volume : Measure E4) ∧
    (∫ x, chi j x • density x ∂(volume : Measure E4)) =
      -(∫ x, err j x ∂(volume : Measure E4))) ∧
  Tendsto (fun j : ℕ => ∫ x, err j x ∂(volume : Measure E4)) atTop (𝓝 0) ∧
  (∫ x, density x ∂(volume : Measure E4)) = 0
:= by
  intro E4 basis z4 O eps chi K T density hK hT hGrowth hd hDensity err
  have hI := exact_integral_identity hK T hT density hd hDensity
  obtain ⟨C, hC, hGrowth⟩ := hGrowth
  have hErr := error_tends_zero hK T (fun i => (hT i).2) C hC hGrowth (fun j => (hI j).1)
  refine ⟨hI, hErr, ?_⟩
  have hEq : (fun j : ℕ => ∫ x, cutoff j x • density x ∂μ) =
      fun j => -(∫ x, errorTerm T j x ∂μ) := funext fun j => (hI j).2
  have hZero : Tendsto (fun j : ℕ => ∫ x, cutoff j x • density x ∂μ) atTop (𝓝 0) := by
    rw [hEq]
    simpa using hErr.neg
  exact tendsto_nhds_unique (masked_density_tends density hd) hZero

run_cmd recordBoundary "ORIGINAL_AXIS_FLUX_AND_TWO_LIMITS_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalThinNormalAxisHasZeroRelativeTransgressionFlux
