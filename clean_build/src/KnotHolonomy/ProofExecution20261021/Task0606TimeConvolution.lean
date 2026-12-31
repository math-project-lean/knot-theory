import KnotHolonomy.ProofContracts20261013.AnalyticCylinder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.Convolution

/-!
Time convolution on the unchanged L2(time;H). The Bochner integral is taken
in L2; point evaluation is never used as a continuous linear map.
The new bridge is proved through genuine L2 inner tests and scalar Fubini,
then H-valued integrals on every finite-measure set. This is a source draft.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace Convolution

namespace KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution

section BanachOrbit
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

abbrev TimeL2 (H : Type*) [NormedAddCommGroup H] := Lp H 2 (volume : Measure ℝ)

/-- Translation is a map of classes, with its original measure-preserving action. -/
def timeTranslate (s : ℝ) (v : TimeL2 H) : TimeL2 H :=
  Lp.compMeasurePreserving (fun t : ℝ => t - s)
    (measurePreserving_sub_right volume s) v

theorem timeTranslate_ae (s : ℝ) (v : TimeL2 H) :
    timeTranslate s v =ᵐ[volume] (fun t : ℝ => v (t - s)) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_sub_right volume s)

theorem timeTranslate_norm (s : ℝ) (v : TimeL2 H) : ‖timeTranslate s v‖ = ‖v‖ :=
  Lp.norm_compMeasurePreserving v (measurePreserving_sub_right volume s)

theorem timeTranslate_zero (v : TimeL2 H) : timeTranslate 0 v = v := by
  apply Lp.ext
  simpa only [sub_zero] using timeTranslate_ae 0 v

theorem timeTranslate_continuous (v : TimeL2 H) : Continuous (fun s : ℝ => timeTranslate s v) := by
  let g : C(ℝ × ℝ, ℝ) := ⟨fun st => st.2 - st.1, continuous_snd.sub continuous_fst⟩
  have hg : Continuous (fun s : ℝ => g.curry s) := g.curry.continuous
  have hmp (s : ℝ) : MeasurePreserving (g.curry s) volume volume :=
    measurePreserving_sub_right volume s
  exact continuous_const.compMeasurePreservingLp hg hmp (by norm_num)

/-- Signed scalar kernels are averaged inside the actual Banach L2 space. -/
def orbitMean (kappa : ℝ → ℝ) (v : TimeL2 H) : TimeL2 H :=
  ∫ s : ℝ, kappa s • timeTranslate s v

theorem orbitMean_integrable (kappa : ℝ → ℝ) (hk : Continuous kappa)
    (hkc : HasCompactSupport kappa) (v : TimeL2 H) :
    Integrable (fun s : ℝ => kappa s • timeTranslate s v) :=
  (hk.smul (timeTranslate_continuous v)).integrable_of_hasCompactSupport hkc.smul_right

/-- The general absolute-L1 bound includes signed derivative kernels. -/
theorem orbitMean_norm_le (kappa : ℝ → ℝ) (v : TimeL2 H) :
    ‖orbitMean kappa v‖ ≤ (∫ s : ℝ, |kappa s|) * ‖v‖ := by
  calc
    ‖orbitMean kappa v‖ ≤ ∫ s : ℝ, ‖kappa s • timeTranslate s v‖ :=
      norm_integral_le_integral_norm _
    _ = (∫ s : ℝ, |kappa s|) * ‖v‖ := by
      simp only [norm_smul, Real.norm_eq_abs, timeTranslate_norm]
      exact integral_mul_const _ _

/-- This identity is in the Banach space of classes, not pointwise evaluation. -/
theorem orbitMean_eq_convolution (kappa : ℝ → ℝ) (v : TimeL2 H) :
    orbitMean kappa v =
      (kappa ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun s : ℝ => timeTranslate (-s) v) : ℝ → TimeL2 H) 0 := by
  simp only [convolution_lsmul, zero_sub, neg_neg, orbitMean]

/-- Strong convergence is inherited from the pinned Banach-valued approximate
identity theorem and genuine strong translation continuity. -/
theorem orbitMean_tendsto {I : Type*} {l : Filter I} (rho : I → ℝ → ℝ)
    (hn : ∀ᶠ e in l, ∀ s, 0 ≤ rho e s)
    (hi : ∀ᶠ e in l, ∫ s : ℝ, rho e s = 1)
    (hs : Tendsto (fun e => support (rho e)) l (𝓝 (0 : ℝ)).smallSets)
    (v : TimeL2 H) : Tendsto (fun e => orbitMean (rho e) v) l (𝓝 v) := by
  have hg : Continuous (fun s : ℝ => timeTranslate (-s) v) :=
    (timeTranslate_continuous v).comp continuous_neg
  have hcg : Tendsto
      (fun es : I × ℝ => timeTranslate (-es.2) v) (l ×ˢ 𝓝 (0 : ℝ)) (𝓝 v) := by
    have hz := hg.continuousAt.tendsto.comp
      (tendsto_snd : Tendsto (fun es : I × ℝ => es.2) (l ×ˢ 𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)))
    simpa only [Function.comp_def, neg_zero, timeTranslate_zero] using hz
  have hc := convolution_tendsto_right
    (g := fun (_ : I) (s : ℝ) => timeTranslate (-s) v)
    (k := fun _ : I => (0 : ℝ)) hn hi hs
    (Eventually.of_forall fun _ => hg.aestronglyMeasurable) hcg tendsto_const_nhds
  simpa only [← orbitMean_eq_convolution] using hc

/-- The original pointwise time smoothing, before its class identification. -/
def pointConvolution (kappa : ℝ → ℝ) (v : TimeL2 H) (t : ℝ) : H :=
  ∫ s : ℝ, kappa s • v (t - s)

theorem pointConvolution_eq_convolution (kappa : ℝ → ℝ) (v : TimeL2 H) (t : ℝ) :
    pointConvolution kappa v t =
      (kappa ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (v : ℝ → H) : ℝ → H) t := rfl

theorem pointConvolution_integrable_kernel (kappa : ℝ → ℝ) (hk : Continuous kappa)
    (hkc : HasCompactSupport kappa) (v : TimeL2 H) (t : ℝ) :
    Integrable (fun s : ℝ => kappa s • v (t - s)) := by
  exact hkc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk
    ((Lp.memLp v).locallyIntegrable (by norm_num)) t

theorem pointConvolution_continuous (kappa : ℝ → ℝ) (hk : Continuous kappa)
    (hkc : HasCompactSupport kappa) (v : TimeL2 H) :
    Continuous (pointConvolution kappa v) := by
  exact hkc.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hk
    ((Lp.memLp v).locallyIntegrable (by norm_num))

/-- A pointwise L2*L2 bound is used only for local finite-set integrability;
it is not asserted to be the global Young L1*L2 estimate. -/
theorem pointConvolution_uniform_bound (kappa : ℝ → ℝ) (hk : Continuous kappa)
    (hkc : HasCompactSupport kappa) (v : TimeL2 H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖pointConvolution kappa v t‖ ≤ C := by
  have hkm : MemLp kappa 2 (volume : Measure ℝ) := hk.memLp_of_hasCompactSupport hkc
  let L : ℝ →L[ℝ] H →L[ℝ] H := ContinuousLinearMap.lsmul ℝ ℝ
  let C : ℝ≥0∞ := ‖L‖ₑ * eLpNorm kappa 2 volume * eLpNorm (v : ℝ → H) 2 volume
  have hC : C ≠ ∞ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.mul_ne_top (by finiteness) hkm.eLpNorm_lt_top.ne
    · exact Lp.eLpNorm_ne_top v
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro t
  have hb := enorm_convolution_le (L := L) (p := 2) (q := 2)
    hkm.aestronglyMeasurable (Lp.aestronglyMeasurable v) t
  simpa only [pointConvolution_eq_convolution, toReal_enorm] using
    ENNReal.toReal_mono hC hb

theorem pointConvolution_integrableOn (kappa : ℝ → ℝ) (hk : Continuous kappa)
    (hkc : HasCompactSupport kappa) (v : TimeL2 H)
    (s : Set ℝ) (hs : (volume : Measure ℝ) s < ∞) :
    IntegrableOn (pointConvolution kappa v) s := by
  obtain ⟨C, hC, hb⟩ := pointConvolution_uniform_bound kappa hk hkc v
  exact IntegrableOn.of_bound hs
    (pointConvolution_continuous kappa hk hkc v).aestronglyMeasurable.restrict
    C (Eventually.of_forall hb)

end BanachOrbit

section HilbertFubini
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem timeL2_integrable_sq_norm (v : TimeL2 H) :
    Integrable (fun t : ℝ => ‖v t‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)

theorem timeL2_integral_sq_norm (v : TimeL2 H) :
    (∫ t : ℝ, ‖v t‖ ^ 2) = ‖v‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) v v).symm

/-- A coarse uniform row bound suffices for Fubini. No Young conclusion is
used as a hypothesis of its own representative bridge. -/
theorem timeL2_integral_abs_inner_le (v w : TimeL2 H) :
    (∫ t : ℝ, ‖⟪v t, w t⟫_ℝ‖) ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have hi := (L2.integrable_inner (𝕜 := ℝ) v w).norm
  have hs := (timeL2_integrable_sq_norm v).add (timeL2_integrable_sq_norm w)
  have hb : ∀ t : ℝ, ‖⟪v t, w t⟫_ℝ‖ ≤ ‖v t‖ ^ 2 + ‖w t‖ ^ 2 := by
    intro t
    have hn := norm_inner_le_norm (𝕜 := ℝ) (v t) (w t)
    have hsq := sq_nonneg (‖v t‖ - ‖w t‖)
    nlinarith [norm_nonneg (v t), norm_nonneg (w t)]
  calc
    (∫ t : ℝ, ‖⟪v t, w t⟫_ℝ‖) ≤ ∫ t : ℝ, ‖v t‖ ^ 2 + ‖w t‖ ^ 2 :=
      integral_mono hi hs hb
    _ = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
      rw [integral_add (timeL2_integrable_sq_norm v) (timeL2_integrable_sq_norm w),
        timeL2_integral_sq_norm, timeL2_integral_sq_norm]

/-- Actual product L1 for scalar inner tests: the central Fubini obligation. -/
theorem kernel_inner_integrable_prod (kappa : ℝ → ℝ) (hk : Continuous kappa)
    (hkc : HasCompactSupport kappa) (v w : TimeL2 H) :
    Integrable (fun st : ℝ × ℝ => kappa st.1 * ⟪v (st.2 - st.1), w st.2⟫_ℝ)
      ((volume : Measure ℝ).prod volume) := by
  let f : ℝ × ℝ → ℝ := fun st => kappa st.1 * ⟪v (st.2 - st.1), w st.2⟫_ℝ
  have hsm : AEStronglyMeasurable f ((volume : Measure ℝ).prod volume) := by
    exact ((hk.stronglyMeasurable.comp_measurable measurable_fst).mul
      (((Lp.stronglyMeasurable v).comp_measurable (measurable_snd.sub measurable_fst)).inner
        ((Lp.stronglyMeasurable w).comp_measurable measurable_snd))).aestronglyMeasurable
  have hraw (s : ℝ) :
      (fun t : ℝ => ⟪timeTranslate s v t, w t⟫_ℝ) =ᵐ[volume]
        (fun t : ℝ => ⟪v (t-s), w t⟫_ℝ) :=
    (timeTranslate_ae s v).mono fun t ht => by
      change timeTranslate s v t = v (t-s) at ht
      change ⟪timeTranslate s v t, w t⟫_ℝ = ⟪v (t-s), w t⟫_ℝ
      rw [ht]
  have hrow (s : ℝ) : Integrable (fun t : ℝ => ⟪v (t-s), w t⟫_ℝ) :=
    (L2.integrable_inner (𝕜 := ℝ) (timeTranslate s v) w).congr (hraw s)
  have hbound (s : ℝ) :
      (∫ t : ℝ, ‖f (s,t)‖) ≤ |kappa s| * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
    have hb := timeL2_integral_abs_inner_le (timeTranslate s v) w
    have he : (∫ t : ℝ, ‖⟪v (t-s), w t⟫_ℝ‖) =
        (∫ t : ℝ, ‖⟪timeTranslate s v t, w t⟫_ℝ‖) :=
      integral_congr_ae ((hraw s).symm.fun_comp norm)
    calc
      (∫ t : ℝ, ‖f (s,t)‖) =
          |kappa s| * (∫ t : ℝ, ‖⟪v (t-s), w t⟫_ℝ‖) := by
        simp only [f, norm_mul, Real.norm_eq_abs]
        exact integral_const_mul _ _
      _ ≤ |kappa s| * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
        rw [he]
        simpa only [timeTranslate_norm] using mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  apply (integrable_prod_iff hsm).mpr
  refine ⟨Eventually.of_forall fun s => (hrow s).const_mul (kappa s), ?_⟩
  have hdom : Integrable (fun s : ℝ => |kappa s| * (‖v‖ ^ 2 + ‖w‖ ^ 2)) :=
    (hk.integrable_of_hasCompactSupport hkc).norm.mul_const _
  apply hdom.mono' hsm.norm.integral_prod_right'
  exact Eventually.of_forall fun s => by
    have hn : 0 ≤ (∫ t : ℝ, ‖f (s,t)‖) :=
      integral_nonneg fun t : ℝ => norm_nonneg (f (s,t))
    change ‖(∫ t : ℝ, ‖f (s,t)‖)‖ ≤ |kappa s| * (‖v‖ ^ 2 + ‖w‖ ^ 2)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact hbound s

/-- Fixed L2 inner tests commute with the class-valued mean and Fubini. This
uses a genuine bounded inner functional, never L2 point evaluation. -/
theorem orbitMean_inner_pointConvolution (kappa : ℝ → ℝ) (hk : Continuous kappa)
    (hkc : HasCompactSupport kappa) (v w : TimeL2 H) :
    ⟪orbitMean kappa v, w⟫_ℝ = ∫ t : ℝ, ⟪pointConvolution kappa v t, w t⟫_ℝ := by
  have hmean := orbitMean_integrable kappa hk hkc v
  have hprod := kernel_inner_integrable_prod kappa hk hkc v w
  calc
    ⟪orbitMean kappa v, w⟫_ℝ = ∫ s : ℝ, kappa s * ⟪timeTranslate s v, w⟫_ℝ := by
      rw [real_inner_comm]
      change ⟪w, (∫ s : ℝ, kappa s • timeTranslate s v)⟫_ℝ = _
      rw [← integral_inner (𝕜 := ℝ) hmean w]
      apply integral_congr_ae
      exact Eventually.of_forall fun s => by simp only [inner_smul_right, real_inner_comm]
    _ = ∫ s : ℝ, ∫ t : ℝ, kappa s * ⟪v (t-s), w t⟫_ℝ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun s => by
        change kappa s * ⟪timeTranslate s v, w⟫_ℝ =
          ∫ t : ℝ, kappa s * ⟪v (t-s), w t⟫_ℝ
        rw [L2.inner_def (𝕜 := ℝ), ← integral_const_mul]
        apply integral_congr_ae
        exact (timeTranslate_ae s v).mono fun t ht => by
          change timeTranslate s v t = v (t-s) at ht
          change kappa s * ⟪timeTranslate s v t, w t⟫_ℝ = kappa s * ⟪v (t-s), w t⟫_ℝ
          rw [ht]
    _ = ∫ t : ℝ, ∫ s : ℝ, kappa s * ⟪v (t-s), w t⟫_ℝ := integral_integral_swap hprod
    _ = ∫ t : ℝ, ⟪pointConvolution kappa v t, w t⟫_ℝ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change (∫ s : ℝ, kappa s * ⟪v (t-s), w t⟫_ℝ) =
          ⟪pointConvolution kappa v t, w t⟫_ℝ
        have hi := integral_inner (𝕜 := ℝ)
          (pointConvolution_integrable_kernel kappa hk hkc v t) (w t)
        simpa only [pointConvolution, inner_smul_right, real_inner_comm] using hi

/-- The actual a.e. representative bridge. Hilbert inner tests are applied to
finite-set integrals before a.e. uniqueness, avoiding any separability premise. -/
theorem orbitMean_ae_pointConvolution (kappa : ℝ → ℝ) (hk : Continuous kappa)
    (hkc : HasCompactSupport kappa) (v : TimeL2 H) :
    orbitMean kappa v =ᵐ[volume] pointConvolution kappa v := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s hs hsf
    exact integrableOn_Lp_of_measure_ne_top (orbitMean kappa v) (by norm_num) hsf.ne
  · intro s hs hsf
    exact pointConvolution_integrableOn kappa hk hkc v s hsf
  · intro s hs hsf
    apply ext_inner_left ℝ
    intro c
    let w : TimeL2 H := indicatorConstLp 2 hs hsf.ne c
    have hw : (w : ℝ → H) =ᵐ[volume] s.indicator (fun _ => c) :=
      indicatorConstLp_coeFn
    calc
      ⟪c, ∫ t in s, orbitMean kappa v t⟫_ℝ = ⟪w, orbitMean kappa v⟫_ℝ := by
        exact (L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ hs hsf.ne c _).symm
      _ = ⟪orbitMean kappa v, w⟫_ℝ := real_inner_comm _ _
      _ = ∫ t : ℝ, ⟪pointConvolution kappa v t, w t⟫_ℝ :=
        orbitMean_inner_pointConvolution kappa hk hkc v w
      _ = ∫ t in s, ⟪c, pointConvolution kappa v t⟫_ℝ := by
        rw [← integral_indicator hs]
        apply integral_congr_ae
        filter_upwards [hw] with t ht
        by_cases hts : t ∈ s <;> simp [ht, hts, real_inner_comm]
      _ = ⟪c, ∫ t in s, pointConvolution kappa v t⟫_ℝ :=
        integral_inner (pointConvolution_integrableOn kappa hk hkc v s hsf) c

/-- Global L2 membership follows from the representative identity, not a
pointwise Holder estimate mislabeled as global Young. -/
theorem pointConvolution_memLp (kappa : ℝ → ℝ) (hk : Continuous kappa)
    (hkc : HasCompactSupport kappa) (v : TimeL2 H) :
    MemLp (pointConvolution kappa v) 2 (volume : Measure ℝ) :=
  (Lp.memLp (orbitMean kappa v)).ae_eq (orbitMean_ae_pointConvolution kappa hk hkc v)

/-- The class of the original pointwise smoothing. -/
def pointConvolutionClass (kappa : ℝ → ℝ) (hk : Continuous kappa)
    (hkc : HasCompactSupport kappa) (v : TimeL2 H) : TimeL2 H :=
  (pointConvolution_memLp kappa hk hkc v).toLp (pointConvolution kappa v)

theorem pointConvolutionClass_eq_orbitMean (kappa : ℝ → ℝ) (hk : Continuous kappa)
    (hkc : HasCompactSupport kappa) (v : TimeL2 H) :
    pointConvolutionClass kappa hk hkc v = orbitMean kappa v := by
  apply Lp.ext
  exact (pointConvolution_memLp kappa hk hkc v).coeFn_toLp.trans
    (orbitMean_ae_pointConvolution kappa hk hkc v).symm

theorem pointConvolutionClass_norm_le (kappa : ℝ → ℝ) (hk : Continuous kappa)
    (hkc : HasCompactSupport kappa) (v : TimeL2 H) :
    ‖pointConvolutionClass kappa hk hkc v‖ ≤ (∫ s : ℝ, |kappa s|) * ‖v‖ := by
  rw [pointConvolutionClass_eq_orbitMean]
  exact orbitMean_norm_le kappa v

/-- Strong original L2 convergence for normalized compact kernel families. -/
theorem pointConvolutionClass_tendsto {I : Type*} {l : Filter I}
    (rho : I → ℝ → ℝ) (hc : ∀ e, Continuous (rho e))
    (hsupp : ∀ e, HasCompactSupport (rho e))
    (hn : ∀ᶠ e in l, ∀ s, 0 ≤ rho e s)
    (hi : ∀ᶠ e in l, ∫ s : ℝ, rho e s = 1)
    (hs : Tendsto (fun e => support (rho e)) l (𝓝 (0 : ℝ)).smallSets)
    (v : TimeL2 H) :
    Tendsto (fun e => pointConvolutionClass (rho e) (hc e) (hsupp e) v) l (𝓝 v) := by
  simp only [pointConvolutionClass_eq_orbitMean]
  exact orbitMean_tendsto rho hn hi hs v

end HilbertFubini

section ActualTarget
open KnotHolonomy.ProofContracts20261013.AnalyticTarget
open KnotHolonomy.ProofContracts20261013.AnalyticCylinder

/-- The representative bridge specializes to the unchanged actual TargetY. -/
theorem actual_target_orbitMean_ae_pointConvolution
    (m : ℕ) (kappa : ℝ → ℝ) (hk : Continuous kappa)
    (hkc : HasCompactSupport kappa) (v : TargetY m) :
    orbitMean kappa v =ᵐ[volume] pointConvolution kappa v :=
  orbitMean_ae_pointConvolution kappa hk hkc v

end ActualTarget
end KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution
