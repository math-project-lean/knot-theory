import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallActualWeakJetsHaveSmoothCoreDensity

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakUnitBallDifferenceQuotientHasItsDirectionalNorm

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  let t ← IO.monoMsNow
  let err ← IO.getStderr
  err.putStrLn s!"B958_BOUNDARY {label} {t}"
  err.flush

run_cmd recordBoundary "SOURCE_BEGIN"

private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev U (r : ℝ) := Metric.ball (0 : X) r
private abbrev m : Measure X := volume
private abbrev ν (r : ℝ) : Measure X := m.restrict (U r)
private abbrev μ := ν 1
private abbrev F := Lp ℝ 2 μ
private abbrev A := PiLp 2 (fun _ : Fin 5 => F)
private abbrev d (f : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ f x (b i)
private abbrev shift (v : X) (x : X) := x + v
private abbrev quot (i : Fin 4) (h : ℝ) (f : X → ℝ) (x : X) :=
  (f (shift (h • b i) x) - f x) / h

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem shift_map (v : X) (S : Set X) :
    Measure.map (shift v) (m.restrict S) = m.restrict (shift v '' S) := by
  let e := MeasurableEquiv.addRight v
  change Measure.map e (m.restrict S) = m.restrict (e '' S)
  have he : Measure.map e m = m := map_add_right_eq_self m v
  calc
    Measure.map e (m.restrict S) = (Measure.map e m).restrict (e '' S) := by
      rw [e.restrict_map, Set.preimage_image_eq _ e.injective]
    _ = _ := by rw [he]

private theorem shift_into_unit (r : ℝ) (v : X) (hv : ‖v‖ ≤ 1 - r) :
    shift v '' U r ⊆ U 1 := by
  rintro _ ⟨x, hx, rfl⟩
  have hxNorm : ‖x‖ < r := by simpa only [U, Metric.mem_ball, dist_zero_right] using hx
  change dist (x + v) 0 < 1
  rw [dist_zero_right]
  exact (norm_add_le _ _).trans_lt (by linarith)

private theorem shift_measure_le (r : ℝ) (v : X) (hv : ‖v‖ ≤ 1 - r) :
    Measure.map (shift v) (ν r) ≤ μ := by
  rw [shift_map]
  exact Measure.restrict_mono (shift_into_unit r v hv) le_rfl

private theorem step_norm (i : Fin 4) (h : ℝ) : ‖h • b i‖ = |h| := by
  have hb : ‖b i‖ = 1 := by
    change ‖PiLp.single (β := fun _ : Fin 4 => ℝ) 2 i (1 : ℝ)‖ = 1
    rw [PiLp.norm_single, norm_one]
  rw [norm_smul, Real.norm_eq_abs, hb, mul_one]

private theorem shift_memLp {r : ℝ} {v : X} (hv : ‖v‖ ≤ 1 - r)
    {f : X → ℝ} (hf : MemLp f 2 μ) : MemLp (f ∘ shift v) 2 (ν r) :=
  (hf.mono_measure (shift_measure_le r v hv)).comp_of_map
    (MeasurableEquiv.addRight v).measurable.aemeasurable

private def shiftLp (r : ℝ) (v : X) (hv : ‖v‖ ≤ 1 - r) (f : F) : Lp ℝ 2 (ν r) :=
  (shift_memLp hv (Lp.memLp f)).toLp ((f : X → ℝ) ∘ shift v)

private theorem shiftLp_repr {r : ℝ} {v : X} (hv : ‖v‖ ≤ 1 - r) (f : F) :
    (shiftLp r v hv f : X → ℝ) =ᵐ[ν r] (f : X → ℝ) ∘ shift v :=
  MemLp.coeFn_toLp _

private theorem shiftLp_lipschitz {r : ℝ} {v : X} (hv : ‖v‖ ≤ 1 - r) :
    LipschitzWith 1 (shiftLp r v hv) := by
  intro f g
  unfold shiftLp
  rw [Lp.edist_toLp_toLp, Lp.edist_def, ENNReal.coe_one, one_mul]
  change eLpNorm ((⇑f - ⇑g) ∘ shift v) 2 (ν r) ≤ eLpNorm (⇑f - ⇑g) 2 μ
  have hMap := ((Lp.memLp f).sub (Lp.memLp g)).mono_measure (shift_measure_le r v hv)
  rw [← eLpNorm_map_measure hMap.aestronglyMeasurable
    (MeasurableEquiv.addRight v).measurable.aemeasurable]
  exact eLpNorm_mono_measure _ (shift_measure_le r v hv)

private theorem quot_memLp {r : ℝ} (hr : r < 1) (i : Fin 4) (h : ℝ)
    (hh : |h| < 1 - r) {f : X → ℝ} (hf : MemLp f 2 μ) :
    MemLp (quot i h f) 2 (ν r) := by
  have hv : ‖h • b i‖ ≤ 1 - r := (step_norm i h).trans_le hh.le
  have h₀ := hf.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hr.le) le_rfl)
  change MemLp (fun x => (f (shift (h • b i) x) - f x) / h) 2 (ν r)
  simp_rw [div_eq_inv_mul]
  exact ((shift_memLp hv hf).sub h₀).const_mul h⁻¹

private theorem test_zero_outside {φ : X → ℝ} {S : Set X} (h : tsupport φ ⊆ S)
    {x : X} (hx : x ∉ S) : φ x = 0 := by
  by_contra h'
  exact hx (h (subset_closure h'))

private theorem integral_quot_pairing {r : ℝ} (hr : r < 1) (i : Fin 4) (h : ℝ)
    (hh : |h| < 1 - r) (f : F) (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hCompact : HasCompactSupport φ) (hSupport : tsupport φ ⊆ U r) :
    (∫ x, quot i h (f : X → ℝ) x * φ x ∂ν r) =
      -(∫ x, f x * quot i (-h) φ x ∂μ) := by
  let v : X := h • b i
  let φback : X → ℝ := φ ∘ shift (-v)
  have hv : ‖v‖ ≤ 1 - r := (step_norm i h).trans_le hh.le
  have hThin : ν r ≤ μ := Measure.restrict_mono (Metric.ball_subset_ball hr.le) le_rfl
  have hφLp : MemLp φ 2 m := hφ.continuous.memLp_of_hasCompactSupport hCompact
  have hφbackLp : MemLp φback 2 m := by
    apply MemLp.comp_of_map _ (MeasurableEquiv.addRight (-v)).measurable.aemeasurable
    change MemLp φ 2 (Measure.map (shift (-v)) m)
    rw [map_add_right_eq_self]
    exact hφLp
  have hL : Integrable (fun x => f (shift v x) * φ x) (ν r) :=
    (shift_memLp hv (Lp.memLp f)).integrable_mul (hφLp.restrict (U r))
  have hL0 : Integrable (fun x => f x * φ x) (ν r) :=
    ((Lp.memLp f).mono_measure hThin).integrable_mul (hφLp.restrict (U r))
  have hR : Integrable (fun x => f x * φback x) μ :=
    (Lp.memLp f).integrable_mul (hφbackLp.restrict (U 1))
  have hR0 : Integrable (fun x => f x * φ x) μ :=
    (Lp.memLp f).integrable_mul (hφLp.restrict (U 1))
  have hChange : (∫ x, f (shift v x) * φ x ∂ν r) = ∫ x, f x * φback x ∂μ := by
    have hZeroLeft : ∀ x ∉ U r, f (shift v x) * φ x = 0 :=
      fun x hx => by rw [test_zero_outside hSupport hx, mul_zero]
    have hZeroRight : ∀ x ∉ U 1, f x * φback x = 0 := by
      intro x hx
      have hOut : shift (-v) x ∉ U r := by
        intro hIn
        apply hx
        apply shift_into_unit r v hv
        exact ⟨shift (-v) x, hIn, by simp [shift, add_assoc]⟩
      change f x * φ (shift (-v) x) = 0
      rw [test_zero_outside hSupport hOut, mul_zero]
    rw [show (∫ x, f (shift v x) * φ x ∂ν r) = ∫ x, f (shift v x) * φ x ∂m from
      setIntegral_eq_integral_of_forall_compl_eq_zero hZeroLeft,
      show (∫ x, f x * φback x ∂μ) = ∫ x, f x * φback x ∂m from
      setIntegral_eq_integral_of_forall_compl_eq_zero hZeroRight]
    simpa only [φback, Function.comp_apply, shift, add_assoc, add_neg_cancel, add_zero] using
      (integral_add_right_eq_self (μ := m) (fun x => f x * φback x) v)
  have hStay : (∫ x, f x * φ x ∂ν r) = ∫ x, f x * φ x ∂μ := by
    have hs : tsupport φ ⊆ U 1 := hSupport.trans (Metric.ball_subset_ball hr.le)
    rw [show (∫ x, f x * φ x ∂ν r) = ∫ x, f x * φ x ∂m from
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [test_zero_outside hSupport hx, mul_zero]),
      show (∫ x, f x * φ x ∂μ) = ∫ x, f x * φ x ∂m from
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [test_zero_outside hs hx, mul_zero])]
  have hLform : (fun x => quot i h (f : X → ℝ) x * φ x) =
      fun x => h⁻¹ * (f (shift v x) * φ x - f x * φ x) := by
    funext x
    dsimp only [quot, v]
    rw [div_eq_inv_mul]
    ring
  have hRform : (fun x => f x * quot i (-h) φ x) =
      fun x => (-h)⁻¹ * (f x * φback x - f x * φ x) := by
    funext x
    dsimp only [quot, φback, Function.comp_apply, v]
    rw [neg_smul, div_eq_inv_mul]
    ring
  rw [hLform, hRform, integral_const_mul, integral_const_mul, integral_sub hL hL0,
    integral_sub hR hR0, hChange, hStay, inv_neg, neg_mul, neg_neg]

run_cmd recordBoundary "HAAR_RESTRICTED_TRANSLATIONS_AND_EXACT_PAIRING_END"


private abbrev I : Set ℝ := Ioc 0 1
private abbrev τ : Measure ℝ := (volume : Measure ℝ).restrict I

private theorem interval_mass : τ univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

private theorem interval_real_mass : τ.real univ = 1 := by
  change (τ univ).toReal = 1
  rw [interval_mass, ENNReal.toReal_one]

local instance : IsFiniteMeasure τ := ⟨by rw [interval_mass]; exact ENNReal.one_lt_top⟩

private theorem square_of_mean_le_mean_square (g : ℝ → ℝ) (hg : Integrable g τ)
    (hg2 : Integrable (fun t => g t ^ 2) τ) :
    (∫ t, g t ∂τ) ^ 2 ≤ ∫ t, g t ^ 2 ∂τ := by
  let c := ∫ t, g t ∂τ
  have hC : Integrable (fun _ : ℝ => c ^ 2) τ := integrable_const _
  have hMul : Integrable (fun t => (2 * c) * g t) τ := hg.const_mul _
  have he : (fun t => (g t - c) ^ 2) = fun t => g t ^ 2 - (2 * c) * g t + c ^ 2 := by
    funext t
    ring
  have h : 0 ≤ ∫ t, (g t - c) ^ 2 ∂τ := integral_nonneg fun t => sq_nonneg _
  have hAdd : (∫ t, g t ^ 2 - (2 * c) * g t + c ^ 2 ∂τ) =
      (∫ t, g t ^ 2 - (2 * c) * g t ∂τ) + ∫ _ : ℝ, c ^ 2 ∂τ :=
    integral_add (hg2.sub hMul) hC
  rw [he, hAdd, integral_sub hg2 hMul, integral_const_mul,
    integral_const, interval_real_mass, one_smul] at h
  change 0 ≤ (∫ t, g t ^ 2 ∂τ) - (2 * c) * c + c ^ 2 at h
  change c ^ 2 ≤ ∫ t, g t ^ 2 ∂τ
  nlinarith only [h]

private theorem deriv_continuous {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    Continuous (d f i) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private def path (i : Fin 4) (h : ℝ) (x : X) (t : ℝ) : X :=
  shift (t • (h • b i)) x

private theorem quotient_is_directional_average {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin 4) (h : ℝ) (hh : h ≠ 0) (x : X) :
    quot i h f x = ∫ t, d f i (path i h x t) ∂τ := by
  have hPath (t : ℝ) : HasDerivAt (path i h x) (h • b i) t := by
    change HasDerivAt (fun s : ℝ => x + s • (h • b i)) (h • b i) t
    have hx : HasDerivAt (fun s : ℝ => x + s • (h • b i)) ((1 : ℝ) • (h • b i)) t :=
      ((hasDerivAt_id t).smul_const (h • b i)).const_add x
    rw [one_smul] at hx
    exact hx
  have hDeriv (t : ℝ) :
      HasDerivAt (fun u => f (path i h x u)) (h * d f i (path i h x t)) t := by
    have hd : HasFDerivAt f (fderiv ℝ f (path i h x t)) (path i h x t) :=
      (hf.differentiable (by simp) _).hasFDerivAt
    have hScale := hd.comp_hasDerivAt t (hPath t)
    change HasDerivAt (fun u => f (path i h x u))
      ((fderiv ℝ f (path i h x t)) (h • b i)) t at hScale
    rw [map_smul, smul_eq_mul] at hScale
    exact hScale
  have hc : Continuous (fun t => d f i (path i h x t)) :=
    (deriv_continuous hf i).comp (by unfold path; fun_prop)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => hDeriv t)
    ((continuous_const.mul hc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by norm_num)] at hFTC
  apply (div_eq_iff hh).mpr
  rw [mul_comm]
  change f (x + h • b i) - f x = h * (∫ t in I, d f i (x + t • (h • b i)))
  simp only [path, shift, one_smul, zero_smul, add_zero] at hFTC
  exact hFTC.symm

private theorem norm_sq_eq_sq_integral {η : Measure X} {f : X → ℝ} (hf : MemLp f 2 η) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂η := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [Real.inner_apply, hx, pow_two]

private theorem smooth_difference_bound {r : ℝ} (hr : r < 1) (i : Fin 4)
    (h : ℝ) (hh : h ≠ 0) (hSmall : |h| < 1 - r)
    {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (hfLp : MemLp f 2 μ) (hdLp : MemLp (d f i) 2 μ) :
    ‖(quot_memLp hr i h hSmall hfLp).toLp (quot i h f)‖ ≤ ‖hdLp.toLp (d f i)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [norm_sq_eq_sq_integral, norm_sq_eq_sq_integral]
  let qsq : X → ℝ := fun x => quot i h f x ^ 2
  let g : X → ℝ → ℝ := fun x t => d f i (path i h x t) ^ 2
  have hContinuousPath : Continuous (fun p : X × ℝ => path i h p.1 p.2) := by
    unfold path
    fun_prop
  have hg : Continuous (Function.uncurry g) := ((deriv_continuous hf i).comp hContinuousPath).pow 2
  have hi : Integrable (Function.uncurry g) ((ν r).prod τ) := by
    change Integrable (Function.uncurry g)
      ((m.restrict (U r)).prod ((volume : Measure ℝ).restrict I))
    rw [Measure.prod_restrict]
    exact (hg.continuousOn.integrableOn_compact
      ((isCompact_closedBall (0 : X) r).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Ioc_subset_Icc_self)
  have hPoint (x : X) : qsq x ≤ ∫ t, g x t ∂τ := by
    have hgc : Continuous (fun t => d f i (path i h x t)) :=
      (deriv_continuous hf i).comp (by unfold path; fun_prop)
    have hInt : Integrable (fun t => d f i (path i h x t)) τ :=
      (hgc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hSqInt : Integrable (g x) τ :=
      ((hgc.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    simpa only [qsq, quotient_is_directional_average hf i h hh x] using
      square_of_mean_le_mean_square _ hInt hSqInt
  have hOne (t : ℝ) (ht : t ∈ I) : (∫ x, g x t ∂ν r) ≤ ∫ x, d f i x ^ 2 ∂μ := by
    let v : X := t • (h • b i)
    have hV : ‖v‖ ≤ 1 - r := by
      dsimp only [v]
      rw [norm_smul, Real.norm_eq_abs, step_norm, abs_of_nonneg ht.1.le]
      exact ((mul_le_mul_of_nonneg_right ht.2 (abs_nonneg h)).trans_eq (one_mul _)).trans hSmall.le
    have hMap : (∫ x, (d f i (shift v x)) ^ 2 ∂ν r) =
        ∫ x, d f i x ^ 2 ∂(Measure.map (shift v) (ν r)) :=
      ((MeasurableEquiv.addRight v).measurableEmbedding.integral_map
        (μ := ν r) (fun x : X => d f i x ^ 2)).symm
    change (∫ x, (d f i (shift v x)) ^ 2 ∂ν r) ≤ _
    rw [hMap]
    exact integral_mono_measure (shift_measure_le r v hV)
      (Eventually.of_forall fun _ => sq_nonneg _) hdLp.integrable_sq
  calc
    (∫ x, qsq x ∂ν r) ≤ ∫ x, ∫ t, g x t ∂τ ∂ν r :=
      integral_mono (quot_memLp hr i h hSmall hfLp).integrable_sq hi.integral_prod_left hPoint
    _ = ∫ t, ∫ x, g x t ∂ν r ∂τ := integral_integral_swap hi
    _ ≤ ∫ _ : ℝ, (∫ x, d f i x ^ 2 ∂μ) ∂τ := by
      apply integral_mono_ae hi.integral_prod_right (integrable_const _)
      exact (ae_restrict_mem measurableSet_Ioc).mono hOne
    _ = ∫ x, d f i x ^ 2 ∂μ := by rw [integral_const, interval_real_mass, one_smul]

run_cmd recordBoundary "DIRECTIONAL_FTC_UNIT_MEAN_AND_FUBINI_END"

private def Difference (r : ℝ) (hr : r < 1) (i : Fin 4) (h : ℝ) (hh : |h| < 1 - r)
    (f : F) : Lp ℝ 2 (ν r) :=
  h⁻¹ • (shiftLp r (h • b i) ((step_norm i h).trans_le hh.le) f -
    shiftLp r 0 (by rw [norm_zero]; linarith) f)

private theorem difference_continuous {r : ℝ} (hr : r < 1) (i : Fin 4)
    (h : ℝ) (hh : |h| < 1 - r) : Continuous (Difference r hr i h hh) := by
  unfold Difference
  have hV : ‖h • b i‖ ≤ 1 - r := (step_norm i h).trans_le hh.le
  have hZ : ‖(0 : X)‖ ≤ 1 - r := by rw [norm_zero]; linarith
  exact ((shiftLp_lipschitz hV).continuous.sub
    (shiftLp_lipschitz hZ).continuous).const_smul (h⁻¹ : ℝ)

private theorem difference_repr {r : ℝ} (hr : r < 1) (i : Fin 4)
    (h : ℝ) (hh : |h| < 1 - r) (f : F) :
    (Difference r hr i h hh f : X → ℝ) =ᵐ[ν r] quot i h f := by
  let v := h • b i
  let l := shiftLp r v ((step_norm i h).trans_le hh.le) f
  let z := shiftLp r 0 (by rw [norm_zero]; linarith) f
  change (h⁻¹ • (l - z) : Lp ℝ 2 (ν r)) =ᵐ[ν r] quot i h f
  have hleft : (l : X → ℝ) =ᵐ[ν r] (f : X → ℝ) ∘ shift v := shiftLp_repr _ f
  have hz : (z : X → ℝ) =ᵐ[ν r] (f : X → ℝ) ∘ shift 0 := shiftLp_repr _ f
  filter_upwards [Lp.coeFn_smul h⁻¹ (l - z), Lp.coeFn_sub l z, hleft, hz]
    with x hS hSub hL hZ
  rw [hS, Pi.smul_apply, hSub, Pi.sub_apply, hL, hZ]
  simp only [Function.comp_apply, shift, add_zero, smul_eq_mul, quot, div_eq_inv_mul, v]

private def Smooth : Set A := {a | ∃ f : X → ℝ, ContDiff ℝ ∞ f ∧
  (a 0 : X → ℝ) =ᵐ[μ] f ∧ ∀ i : Fin 4, (a i.succ : X → ℝ) =ᵐ[μ] d f i}

private def Weak : Set A := {a | ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
  tsupport φ ⊆ U 1 → ∀ i : Fin 4,
  (∫ x, (a i.succ : F) x * φ x ∂μ) = -(∫ x, (a 0 : F) x * d φ i x ∂μ)}

private theorem quotient_depends_only_on_ae {r : ℝ} (hr : r < 1) (i : Fin 4)
    (h : ℝ) (hh : |h| < 1 - r) {f g : X → ℝ} (he : f =ᵐ[μ] g) :
    quot i h f =ᵐ[ν r] quot i h g := by
  have hs : Measure.QuasiMeasurePreserving (shift (h • b i)) (ν r) μ :=
    ⟨(MeasurableEquiv.addRight (h • b i)).measurable,
      (shift_measure_le r (h • b i) ((step_norm i h).trans_le hh.le)).absolutelyContinuous⟩
  have hRestrict : ν r ≤ μ := Measure.restrict_mono (Metric.ball_subset_ball hr.le) le_rfl
  filter_upwards [hs.tendsto_ae.eventually he, he.filter_mono hRestrict.absolutelyContinuous.ae_le]
    with x hShift hAt
  change f (shift (h • b i) x) = g (shift (h • b i) x) at hShift
  simp only [quot, hShift, hAt]

private theorem bound_of_in_smooth_closure {r : ℝ} (hr : r < 1) (i : Fin 4)
    (h : ℝ) (hh : h ≠ 0) (hSmall : |h| < 1 - r) (a : A) (ha : a ∈ Weak) :
    eLpNorm (quot i h ((a 0 : F) : X → ℝ)) 2 (ν r) ≤ eLpNorm ((a i.succ : F) : X → ℝ) 2 μ := by
  let D := Difference r hr i h hSmall
  let Good : Set A := {a | ‖D (a 0)‖ ≤ ‖a i.succ‖}
  have hClosed : IsClosed Good := by
    apply isClosed_le
    · exact ((difference_continuous hr i h hSmall).comp
        (PiLp.continuous_apply 2 (fun _ : Fin 5 => F) 0)).norm
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 5 => F) i.succ).norm
  have hSmooth : Smooth ⊆ Good := by
    rintro c ⟨f, hf, hValue, hGrad⟩
    have hfLp : MemLp f 2 μ := (Lp.memLp (c 0)).ae_eq hValue
    have hgLp : MemLp (d f i) 2 μ := (Lp.memLp (c i.succ)).ae_eq (hGrad i)
    have heValue : D (c 0) = (quot_memLp hr i h hSmall hfLp).toLp (quot i h f) := by
      apply Lp.ext
      exact (difference_repr hr i h hSmall (c 0)).trans
        ((quotient_depends_only_on_ae hr i h hSmall hValue).trans (MemLp.coeFn_toLp _).symm)
    have heGrad : c i.succ = hgLp.toLp (d f i) := by
      apply Lp.ext
      exact (hGrad i).trans hgLp.coeFn_toLp.symm
    change ‖D (c 0)‖ ≤ ‖c i.succ‖
    rw [heValue, heGrad]
    exact smooth_difference_bound hr i h hh hSmall hf hfLp hgLp
  have hClosure : a ∈ closure Smooth :=
    OriginalUnitBallActualWeakJetsHaveSmoothCoreDensity.the_same_unit_ball_distributional_H1_jet_is_in_its_smooth_core_closure ha
  have hNorm : ‖D (a 0)‖ ≤ ‖a i.succ‖ := closure_minimal hSmooth hClosed hClosure
  have hNorm' : ‖D (a 0)‖ₑ ≤ ‖a i.succ‖ₑ := by
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hNorm
  rw [Lp.enorm_def, Lp.enorm_def] at hNorm'
  rwa [eLpNorm_congr_ae (difference_repr hr i h hSmall (a 0))] at hNorm'

run_cmd recordBoundary "SAME_B950_SMOOTH_CORE_CLOSED_NORM_BOUND_END"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem the_same_weak_unit_ball_jet_controls_its_actual_difference_quotient :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let B := Metric.ball (0 : E4) 1;
  let m : Measure E4 := volume;
  let μ := m.restrict B;
  let F := Lp ℝ 2 μ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let q := fun (i : Fin 4) (h : ℝ) (f : E4 → ℝ) (x : E4) =>
    (f (x + h • b i) - f x) / h;
  let W := fun a : A => ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ →
    HasCompactSupport φ → tsupport φ ⊆ B → ∀ i : Fin 4,
    (∫ x : E4, (a i.succ : F) x * φ x ∂μ) =
      -(∫ x : E4, (a 0 : F) x * d φ i x ∂μ);
  ∀ r : ℝ, 0 < r → r < 1 →
    let U := Metric.ball (0 : E4) r;
    let ν := m.restrict U;
    ∀ (i : Fin 4) (h : ℝ), h ≠ 0 → |h| < 1 - r →
      (∀ f : F, MemLp (q i h (f : E4 → ℝ)) 2 ν ∧
        ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
          (∫ x : E4, q i h (f : E4 → ℝ) x * φ x ∂ν) =
            -(∫ x : E4, f x * q i (-h) φ x ∂μ)) ∧
      ∀ a : A, W a →
        eLpNorm (q i h ((a 0 : F) : E4 → ℝ)) 2 ν ≤
          eLpNorm ((a i.succ : F) : E4 → ℝ) 2 μ
:= by
  intro E4 b₀ B₀ m₀ μ₀ F₀ A₀ d₀ q₀ W₀ r _hrpos hr U₀ ν₀ i h hh hSmall
  constructor
  · intro f
    exact ⟨quot_memLp hr i h hSmall (Lp.memLp f), integral_quot_pairing hr i h hSmall f⟩
  · intro a ha
    exact bound_of_in_smooth_closure hr i h hh hSmall a ha

run_cmd recordBoundary "EXACT_ORIGINAL_DIFFERENCE_QUOTIENT_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalWeakUnitBallDifferenceQuotientHasItsDirectionalNorm
