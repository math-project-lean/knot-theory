import KnotHolonomy.ProofExecution20261113.OriginalASDEndWeakModesAreClosedInTheirActualPhysicalRead
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 400000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarWeakModeTails

universe u v

private abbrev halfLine : Set ℝ := Set.Ioi (1 : ℝ)
private abbrev μHalf : Measure ℝ := (volume : Measure ℝ).restrict halfLine
private abbrev HalfTest (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ halfLine

private def modeProfile (freqAbs κ : ℝ) (k : ℂ × ℂ) (t : ℝ) : ℂ :=
  if freqAbs = 0 then (Real.exp (-κ * (t - 1)) : ℂ) * (k.1 + k.2 * ((t - 1 : ℝ) : ℂ))
  else (Real.exp ((-κ - freqAbs) * (t - 1)) : ℂ) * k.1 +
    (Real.exp ((-κ + freqAbs) * (t - 1)) : ℂ) * k.2

private def modeAdmissible (freqAbs κ : ℝ) (k : ℂ × ℂ) : Prop :=
  (freqAbs = 0 → κ ≤ 0 → k.1 = 0 ∧ k.2 = 0) ∧
  (0 < freqAbs → 0 ≤ -κ - freqAbs → k.1 = 0) ∧
  (0 < freqAbs → 0 ≤ -κ + freqAbs → k.2 = 0)

/-! ### Part 1: Support enclosure and drift removal -/

private lemma compact_support_subset_Ioo {φ : ℝ → ℝ}
    (hC : HasCompactSupport φ) (hS : tsupport φ ⊆ halfLine) :
    ∃ a b : ℝ, 1 < a ∧ a < b ∧ tsupport φ ⊆ Set.Ioo a b := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨m, hmK, hmMin⟩ := hC.exists_isMinOn hne continuousOn_id
    obtain ⟨M, hMK, hMMax⟩ := hC.exists_isMaxOn hne continuousOn_id
    have hm1 : 1 < m := hS hmK
    have hmM : m ≤ M := hmMin hMK
    refine ⟨(1 + m) / 2, M + 1, by linarith, by linarith, fun t ht => ?_⟩
    have h1 : m ≤ t := hmMin ht
    have h2 : t ≤ M := hMMax ht
    exact ⟨by linarith, by linarith⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨2, 3, by norm_num, by norm_num, ?_⟩
    rw [hne]
    exact Set.empty_subset _

private lemma hasDerivAt_real_exp_linear (c : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (c * (s - 1))) (c * Real.exp (c * (t - 1))) t := by
  have h1 : HasDerivAt (fun s : ℝ => c * (s - 1)) c t := by
    simpa using ((hasDerivAt_id t).sub_const 1).const_mul c
  simpa [mul_comm] using h1.exp

private lemma hasDerivAt_complex_exp_linear (c : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.exp (c * (s - 1)) : ℂ))
      ((c : ℂ) * (Real.exp (c * (t - 1)) : ℂ)) t := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_real_exp_linear c t)
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul] using h

private lemma shift_weak_equation {freqAbs κ : ℝ} {u : Lp ℂ 2 μHalf}
    (hWeak : ∀ ψ : ℝ → ℝ, HalfTest ψ →
      (∫ t : ℝ, u t * (((freqAbs : ℂ) ^ 2 - (κ : ℂ) ^ 2) * (ψ t : ℂ) -
        ((deriv (deriv ψ) t : ℝ) : ℂ) + (2 * (κ : ℂ)) * ((deriv ψ t : ℝ) : ℂ)) ∂μHalf) = 0)
    {φ : ℝ → ℝ} (hφ : HalfTest φ) :
    (∫ t : ℝ, ((Real.exp (κ * (t - 1)) : ℂ) * u t) *
      ((freqAbs : ℂ) ^ 2 * (φ t : ℂ) - ((deriv (deriv φ) t : ℝ) : ℂ)) ∂μHalf) = 0 := by
  let E : ℝ → ℝ := fun t => Real.exp (κ * (t - 1))
  let ψ : ℝ → ℝ := fun t => E t * φ t
  have hE_cd : ContDiff ℝ ∞ E :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hφ_cd1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
  have hφ_at2 : ContDiff ℝ (1 + 1) φ := by convert hφ.1 using 1; norm_num
  have hdφ_cd1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ_at2).2.2
  have hψ_test : HalfTest ψ :=
    ⟨(hE_cd.of_le (by simp)).mul hφ.1, hφ.2.1.mul_left,
      (tsupport_mul_subset_right (f := E) (g := φ)).trans hφ.2.2⟩
  have hdψ : ∀ t : ℝ, HasDerivAt ψ (E t * (deriv φ t + κ * φ t)) t := by
    intro t
    have h1 := hasDerivAt_real_exp_linear κ t
    have h2 : HasDerivAt φ (deriv φ t) t := (hφ_cd1.differentiable one_ne_zero t).hasDerivAt
    convert h1.mul h2 using 1
    ring
  have hdψ_eq : deriv ψ = fun t => E t * (deriv φ t + κ * φ t) :=
    funext fun t => (hdψ t).deriv
  have hddψ : ∀ t : ℝ,
      HasDerivAt (deriv ψ) (E t * (deriv (deriv φ) t + 2 * κ * deriv φ t + κ ^ 2 * φ t)) t := by
    intro t
    rw [hdψ_eq]
    have h1 := hasDerivAt_real_exp_linear κ t
    have h2 : HasDerivAt (deriv φ) (deriv (deriv φ) t) t :=
      (hdφ_cd1.differentiable one_ne_zero t).hasDerivAt
    have h3 : HasDerivAt φ (deriv φ t) t := (hφ_cd1.differentiable one_ne_zero t).hasDerivAt
    have hsum : HasDerivAt (fun s => deriv φ s + κ * φ s) (deriv (deriv φ) t + κ * deriv φ t) t :=
      h2.add (h3.const_mul κ)
    convert h1.mul hsum using 1
    ring
  have hSpec := hWeak ψ hψ_test
  refine Eq.trans ?_ hSpec
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [(hdψ t).deriv, (hddψ t).deriv]
  simp only [ψ, E, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

/-! ### Part 2: Local integrability and double antiderivative IBP -/

private lemma locallyIntegrableOn_shifted (κ : ℝ) (u : Lp ℂ 2 μHalf) :
    LocallyIntegrableOn (fun t : ℝ => (Real.exp (κ * (t - 1)) : ℂ) * u t) halfLine volume := by
  have hu_loc : LocallyIntegrableOn (fun t : ℝ => u t) halfLine volume := by
    intro x hx
    refine ⟨Set.Icc ((1 + x) / 2) (x + 1),
      nhdsWithin_le_nhds (Icc_mem_nhds (by linarith [mem_Ioi.mp hx]) (by linarith)), ?_⟩
    have hSub : Set.Icc ((1 + x) / 2) (x + 1) ⊆ halfLine := fun t ht => by
      simp only [halfLine, Set.mem_Ioi]; linarith [ht.1, mem_Ioi.mp hx]
    have hMem : MemLp (fun t : ℝ => u t) 2 (volume.restrict (Set.Icc ((1 + x) / 2) (x + 1))) :=
      (Lp.memLp u).mono_measure (Measure.restrict_mono hSub le_rfl)
    have : IsFiniteMeasure (volume.restrict (Set.Icc ((1 + x) / 2) (x + 1))) :=
      ⟨by simp [Real.volume_Icc]⟩
    exact hMem.integrable one_le_two
  have hExp_cont : Continuous (fun t : ℝ => (Real.exp (κ * (t - 1)) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  exact hu_loc.continuousOn_mul hExp_cont.continuousOn isOpen_Ioi.isLocallyClosed

private lemma intervalIntegrable_of_locallyIntegrableOn_halfLine {g : ℝ → ℂ}
    (hg : LocallyIntegrableOn g halfLine volume) {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable g volume a b := by
  have hSub : Set.uIcc a b ⊆ halfLine := by
    intro t ht
    simp only [halfLine, Set.mem_Ioi]
    have hmin : 1 < min a b := lt_min ha hb
    linarith [ht.1]
  exact (hg.integrableOn_compact_subset hSub isCompact_uIcc).intervalIntegrable

private lemma double_antideriv_ibp {g : ℝ → ℂ} (hg : LocallyIntegrableOn g halfLine volume)
    (freqAbs : ℝ) :
    let G1 : ℝ → ℂ := fun t => ∫ s in (2 : ℝ)..t, (freqAbs : ℂ) ^ 2 * g s
    let G2 : ℝ → ℂ := fun t => ∫ s in (2 : ℝ)..t, G1 s
    ContinuousOn G1 halfLine ∧
    (∀ t ∈ halfLine, HasDerivAt G2 (G1 t) t) ∧
    ContinuousOn G2 halfLine ∧
    (∀ φ : ℝ → ℝ, HalfTest φ →
      (∫ t : ℝ, G2 t * ((deriv (deriv φ) t : ℝ) : ℂ) ∂μHalf) =
        ∫ t : ℝ, g t * ((freqAbs : ℂ) ^ 2 * (φ t : ℂ)) ∂μHalf) := by
  intro G1 G2
  have hg_int : ∀ a b : ℝ, 1 < a → 1 < b →
      IntervalIntegrable (fun s => (freqAbs : ℂ) ^ 2 * g s) volume a b := fun a b ha hb =>
    (intervalIntegrable_of_locallyIntegrableOn_halfLine hg ha hb).const_mul _
  have hG1_cont : ContinuousOn G1 halfLine := by
    intro t ht
    have ht1 : 1 < t := ht
    have hle : (1 + t) / 2 ≤ t + 1 := by linarith
    have hSub : Set.uIcc ((1 + t) / 2) (t + 1) ⊆ halfLine := fun s hs => by
      rw [Set.uIcc_of_le hle] at hs
      simp only [halfLine, Set.mem_Ioi]
      linarith [hs.1]
    have hIntOn : IntegrableOn (fun s => (freqAbs : ℂ) ^ 2 * g s)
        (Set.uIcc ((1 + t) / 2) (t + 1)) volume :=
      (hg.integrableOn_compact_subset hSub isCompact_uIcc).const_mul _
    have hEq : G1 =ᶠ[𝓝 t] fun u => G1 ((1 + t) / 2) +
        ∫ s in ((1 + t) / 2)..u, (freqAbs : ℂ) ^ 2 * g s := by
      filter_upwards [Ioo_mem_nhds (by linarith : (1 + t) / 2 < t) (by linarith : t < t + 1)] with u hu
      dsimp only [G1]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hg_int 2 ((1 + t) / 2) (by norm_num) (by linarith))
        (hg_int ((1 + t) / 2) u (by linarith) (by linarith [hu.1]))).symm
    have hMemN : Set.uIcc ((1 + t) / 2) (t + 1) ∈ 𝓝 t := by
      rw [Set.uIcc_of_le hle]
      exact Icc_mem_nhds (by linarith) (by linarith)
    have hPrim : ContinuousAt (fun u => ∫ s in ((1 + t) / 2)..u, (freqAbs : ℂ) ^ 2 * g s) t :=
      (intervalIntegral.continuousOn_primitive_interval hIntOn).continuousAt hMemN
    exact ((continuousAt_const.add hPrim).congr hEq.symm).continuousWithinAt
  have hG1_int : ∀ a b : ℝ, 1 < a → 1 < b → IntervalIntegrable G1 volume a b := by
    intro a b ha hb
    have hSub : Set.uIcc a b ⊆ halfLine := fun s hs => by
      simp only [halfLine, Set.mem_Ioi]; linarith [lt_min ha hb, hs.1]
    exact (hG1_cont.mono hSub).intervalIntegrable
  have hG2_deriv : ∀ t ∈ halfLine, HasDerivAt G2 (G1 t) t := by
    intro t ht
    have hInt := hG1_int 2 t (by norm_num) ht
    have hContAt : ContinuousAt G1 t := hG1_cont.continuousAt (isOpen_Ioi.mem_nhds ht)
    have hMeas : StronglyMeasurableAtFilter G1 (𝓝 t) volume := by
      have h := hG1_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) isOpen_Ioi.measurableSet t
      rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds ht)] at h
    exact intervalIntegral.integral_hasDerivAt_right hInt hMeas hContAt
  have hG2_cont : ContinuousOn G2 halfLine :=
    fun t ht => (hG2_deriv t ht).continuousAt.continuousWithinAt
  refine ⟨hG1_cont, hG2_deriv, hG2_cont, fun φ hφ => ?_⟩
  obtain ⟨a, b, ha1, hab, hSupp⟩ := compact_support_subset_Ioo hφ.2.1 hφ.2.2
  have hb1 : 1 < b := lt_trans ha1 hab
  have hφ_at2 : ContDiff ℝ (1 + 1) φ := by convert hφ.1 using 1; norm_num
  have hdφ_cd1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ_at2).2.2
  have hddφ_cont : Continuous (deriv (deriv φ)) := hdφ_cd1.continuous_deriv le_rfl
  have hφ_zero_out : ∀ t ∉ Set.Ioo a b, φ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport (fun h => ht (hSupp h))
  have hdφ_zero_out : ∀ t ∉ Set.Ioo a b, deriv φ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport (fun h => ht ((tsupport_deriv_subset (f := φ)).trans hSupp h))
  have hddφ_zero_out : ∀ t ∉ Set.Ioo a b, deriv (deriv φ) t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport (fun h => ht
      (((tsupport_deriv_subset (f := deriv φ)).trans (tsupport_deriv_subset (f := φ))).trans hSupp h))
  have hφa : φ a = 0 := hφ_zero_out a (fun h => lt_irrefl a h.1)
  have hφb : φ b = 0 := hφ_zero_out b (fun h => lt_irrefl b h.2)
  have hdφa : deriv φ a = 0 := hdφ_zero_out a (fun h => lt_irrefl a h.1)
  have hdφb : deriv φ b = 0 := hdφ_zero_out b (fun h => lt_irrefl b h.2)
  -- Convert μHalf integrals to interval integrals over a..b
  have hLHS_eq :
      (∫ t : ℝ, G2 t * ((deriv (deriv φ) t : ℝ) : ℂ) ∂μHalf) =
        ∫ t in a..b, G2 t * ((deriv (deriv φ) t : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hab.le]
    have hSub : Set.Ioc a b ⊆ halfLine := fun t ht => lt_trans ha1 ht.1
    rw [← Measure.restrict_restrict_of_subset hSub]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have hnot : t ∉ Set.Ioo a b := fun h => ht ⟨h.1, h.2.le⟩
    simp [hddφ_zero_out t hnot]
  have hRHS_eq :
      (∫ t : ℝ, g t * ((freqAbs : ℂ) ^ 2 * (φ t : ℂ)) ∂μHalf) =
        ∫ t in a..b, g t * ((freqAbs : ℂ) ^ 2 * (φ t : ℂ)) := by
    rw [intervalIntegral.integral_of_le hab.le]
    have hSub : Set.Ioc a b ⊆ halfLine := fun t ht => lt_trans ha1 ht.1
    rw [← Measure.restrict_restrict_of_subset hSub]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have hnot : t ∉ Set.Ioo a b := fun h => ht ⟨h.1, h.2.le⟩
    simp [hφ_zero_out t hnot]
  rw [hLHS_eq, hRHS_eq]
  -- First IBP: ∫_a^b G2 * φ'' = - ∫_a^b G1 * φ'
  have hIBP1 :
      (∫ t in a..b, G2 t * ((deriv (deriv φ) t : ℝ) : ℂ)) =
        -(∫ t in a..b, G1 t * ((deriv φ t : ℝ) : ℂ)) := by
    have hG2_d : ∀ t ∈ Set.uIcc a b, HasDerivAt G2 (G1 t) t := fun t ht => by
      have ht1 : t ∈ halfLine := by
        simp only [halfLine, Set.mem_Ioi]
        rw [Set.uIcc_of_le hab.le] at ht
        linarith [ht.1]
      exact hG2_deriv t ht1
    have hdφ_d : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s => ((deriv φ s : ℝ) : ℂ)) ((deriv (deriv φ) t : ℝ) : ℂ) t := fun t _ =>
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        ((hdφ_cd1.differentiable one_ne_zero t).hasDerivAt)
    have hInt1 : IntervalIntegrable G1 volume a b := hG1_int a b ha1 hb1
    have hInt2 : IntervalIntegrable (fun t => ((deriv (deriv φ) t : ℝ) : ℂ)) volume a b :=
      (Complex.continuous_ofReal.comp hddφ_cont).intervalIntegrable a b
    have hP := intervalIntegral.integral_mul_deriv_eq_deriv_mul hG2_d hdφ_d hInt1 hInt2
    simp only [hdφa, hdφb, Complex.ofReal_zero, mul_zero, sub_zero, zero_sub] at hP
    exact hP
  rw [hIBP1]
  -- Decompose G1 t = G1 a + ∫_a^t (freqAbs^2 * g) on [a, b]
  have hG1_split : ∀ t ∈ Set.Ioc a b,
      G1 t * ((deriv φ t : ℝ) : ℂ) =
        G1 a * ((deriv φ t : ℝ) : ℂ) +
        (∫ s in a..t, (freqAbs : ℂ) ^ 2 * g s) * ((deriv φ t : ℝ) : ℂ) := by
    intro t ht
    have hadd : G1 t = G1 a + ∫ s in a..t, (freqAbs : ℂ) ^ 2 * g s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_int 2 a (by norm_num) ha1) (hg_int a t ha1 (lt_trans ha1 ht.1))).symm
    rw [hadd, add_mul]
  have hConstZero : (∫ t in a..b, G1 a * ((deriv φ t : ℝ) : ℂ)) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    have hftc : (∫ t in a..b, ((deriv φ t : ℝ) : ℂ)) = ((φ b : ℂ) - (φ a : ℂ)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          ((hφ.1.differentiable (by norm_num) t).hasDerivAt))
        ((Complex.continuous_ofReal.comp hdφ_cd1.continuous).intervalIntegrable a b)
    rw [hftc, hφa, hφb]
    simp
  -- Fubini on Ioc a b × Ioc a b
  let ν := (volume : Measure ℝ).restrict (Set.Ioc a b)
  let F : ℝ → ℝ → ℂ := fun t s =>
    if s ≤ t then ((freqAbs : ℂ) ^ 2 * g s) * ((deriv φ t : ℝ) : ℂ) else 0
  have hIoc_sub : Set.Ioc a b ⊆ halfLine := fun s hs => lt_trans ha1 hs.1
  have hg_Ioc : Integrable (fun s => (freqAbs : ℂ) ^ 2 * g s) ν :=
    ((hg.integrableOn_compact_subset
      (fun s hs => lt_of_lt_of_le ha1 hs.1) isCompact_Icc).mono_set Set.Ioc_subset_Icc_self).const_mul _
  have hdφ_Ioc : Integrable (fun t => ((deriv φ t : ℝ) : ℂ)) ν :=
    (Complex.continuous_ofReal.comp hdφ_cd1.continuous).integrableOn_Ioc
  have hProdInt : Integrable (Function.uncurry F) (ν.prod ν) := by
    have hBase : Integrable (fun p : ℝ × ℝ => ((freqAbs : ℂ) ^ 2 * g p.2) * ((deriv φ p.1 : ℝ) : ℂ))
        (ν.prod ν) := by
      have h1 := hdφ_Ioc.mul_prod hg_Ioc
      simpa [mul_comm] using h1
    have hMeasSet : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      isClosed_le continuous_snd continuous_fst |>.measurableSet
    have hEq : Function.uncurry F =
        Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
          (fun p : ℝ × ℝ => ((freqAbs : ℂ) ^ 2 * g p.2) * ((deriv φ p.1 : ℝ) : ℂ)) := by
      ext ⟨t, s⟩
      simp [F, Set.indicator]
    rw [hEq]
    exact hBase.indicator hMeasSet
  have hFub : (∫ t, ∫ s, F t s ∂ν ∂ν) = ∫ s, ∫ t, F t s ∂ν ∂ν :=
    integral_integral_swap hProdInt
  have hLeftFub :
      (∫ t, ∫ s, F t s ∂ν ∂ν) =
        ∫ t in a..b, (∫ s in a..t, (freqAbs : ℂ) ^ 2 * g s) * ((deriv φ t : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hab.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hInner : (∫ s, F t s ∂ν) =
        (∫ s in Set.Ioc a t, ((freqAbs : ℂ) ^ 2 * g s) * ((deriv φ t : ℝ) : ℂ)) := by
      have hSub : Set.Ioc a t ⊆ Set.Ioc a b := Set.Ioc_subset_Ioc_right ht.2
      rw [← Measure.restrict_restrict_of_subset hSub]
      have hInd : (fun s => F t s) =ᵐ[ν]
          Set.indicator (Set.Ioc a t) (fun s => ((freqAbs : ℂ) ^ 2 * g s) * ((deriv φ t : ℝ) : ℂ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        by_cases hst : s ≤ t
        · have hmem : s ∈ Set.Ioc a t := ⟨hs.1, hst⟩
          rw [Set.indicator_of_mem hmem]
          simp [F, hst]
        · have hnmem : s ∉ Set.Ioc a t := fun h => hst h.2
          rw [Set.indicator_of_notMem hnmem]
          simp [F, hst]
      rw [integral_congr_ae hInd, integral_indicator measurableSet_Ioc]
    rw [hInner, integral_mul_const, ← intervalIntegral.integral_of_le ht.1.le]
  have hRightFub :
      (∫ s, ∫ t, F t s ∂ν ∂ν) =
        -(∫ s in a..b, g s * ((freqAbs : ℂ) ^ 2 * (φ s : ℂ))) := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hInner : (∫ t, F t s ∂ν) =
        ((freqAbs : ℂ) ^ 2 * g s) * (∫ t in Set.Ioc s b, ((deriv φ t : ℝ) : ℂ)) := by
      have hSub : Set.Ioc s b ⊆ Set.Ioc a b := Set.Ioc_subset_Ioc_left hs.1.le
      rw [← Measure.restrict_restrict_of_subset hSub, ← integral_const_mul]
      have hInd : (fun t => F t s) =ᵐ[ν]
          Set.indicator (Set.Ioc s b) (fun t => ((freqAbs : ℂ) ^ 2 * g s) * ((deriv φ t : ℝ) : ℂ)) := by
        have hNe : ∀ᵐ t ∂ν, t ≠ s := by
          rw [ae_iff]
          change ν {t : ℝ | ¬ t ≠ s} = 0
          simp only [not_not]
          rw [show {t : ℝ | t = s} = {s} from rfl]
          simp [ν]
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hNe] with t ht hts
        by_cases hst : s ≤ t
        · have hmem : t ∈ Set.Ioc s b := ⟨lt_of_le_of_ne hst hts.symm, ht.2⟩
          rw [Set.indicator_of_mem hmem]
          simp [F, hst]
        · have hnmem : t ∉ Set.Ioc s b := fun h => hst h.1.le
          rw [Set.indicator_of_notMem hnmem]
          simp [F, hst]
      rw [integral_congr_ae hInd, integral_indicator measurableSet_Ioc]
    rw [hInner, ← intervalIntegral.integral_of_le hs.2]
    have hftc : (∫ t in s..b, ((deriv φ t : ℝ) : ℂ)) = ((φ b : ℂ) - (φ s : ℂ)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          ((hφ.1.differentiable (by norm_num) t).hasDerivAt))
        ((Complex.continuous_ofReal.comp hdφ_cd1.continuous).intervalIntegrable s b)
    rw [hftc, hφb]
    simp only [Complex.ofReal_zero, zero_sub]
    ring
  have hG1_int_eq :
      (∫ t in a..b, G1 t * ((deriv φ t : ℝ) : ℂ)) =
        (∫ t in a..b, G1 a * ((deriv φ t : ℝ) : ℂ)) +
        ∫ t in a..b, (∫ s in a..t, (freqAbs : ℂ) ^ 2 * g s) * ((deriv φ t : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_of_le hab.le]
    have hI1 : Integrable (fun t => G1 a * ((deriv φ t : ℝ) : ℂ)) ν := hdφ_Ioc.const_mul _
    have hI2 : Integrable (fun t => G1 t * ((deriv φ t : ℝ) : ℂ)) ν :=
      ((hG1_cont.mono (fun s hs => lt_of_lt_of_le ha1 hs.1)).mul
        (Complex.continuous_ofReal.comp hdφ_cd1.continuous).continuousOn).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hI3 : Integrable
        (fun t => (∫ s in a..t, (freqAbs : ℂ) ^ 2 * g s) * ((deriv φ t : ℝ) : ℂ)) ν := by
      refine (hI2.sub hI1).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      change G1 t * ((deriv φ t : ℝ) : ℂ) - G1 a * ((deriv φ t : ℝ) : ℂ) = _
      rw [hG1_split t ht]
      ring
    rw [← integral_add hI1 hI3]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => hG1_split t ht
  rw [hG1_int_eq, hConstZero, zero_add, ← hLeftFub, hFub, hRightFub, neg_neg]

/-! ### Part 3: Two-moment lemma (h '' = 0 in distributions ⇒ h is affine) -/

private def bumpA : ContDiffBump (5 / 2 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def bumpB : ContDiffBump (9 / 2 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma two_moment_affine {h : ℝ → ℂ} (hh : LocallyIntegrableOn h halfLine volume)
    (hZero : ∀ φ : ℝ → ℝ, HalfTest φ →
      (∫ t : ℝ, h t * ((deriv (deriv φ) t : ℝ) : ℂ) ∂μHalf) = 0) :
    ∃ c₀ c₁ : ℂ, ∀ᵐ t ∂μHalf, h t = c₀ + c₁ * (t : ℂ) := by
  let α : ℝ → ℝ := bumpA.normed volume
  let β : ℝ → ℝ := bumpB.normed volume
  have hα_tsupp : tsupport α ⊆ Set.Icc (2 : ℝ) 3 := by
    rw [bumpA.tsupport_normed_eq]
    intro t ht
    simp only [bumpA, Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    exact ⟨by linarith, by linarith⟩
  have hβ_tsupp : tsupport β ⊆ Set.Icc (4 : ℝ) 5 := by
    rw [bumpB.tsupport_normed_eq]
    intro t ht
    simp only [bumpB, Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    exact ⟨by linarith, by linarith⟩
  have hα_subI : tsupport α ⊆ halfLine := fun t ht => by
    have := hα_tsupp ht; simp only [halfLine, Set.mem_Ioi]; linarith [this.1]
  have hβ_subI : tsupport β ⊆ halfLine := fun t ht => by
    have := hβ_tsupp ht; simp only [halfLine, Set.mem_Ioi]; linarith [this.1]
  have hα_int_x : Integrable (fun t : ℝ => t * α t) volume :=
    (continuous_id.mul bumpA.continuous_normed).integrable_of_hasCompactSupport
      bumpA.hasCompactSupport_normed.mul_left
  have hβ_int_x : Integrable (fun t : ℝ => t * β t) volume :=
    (continuous_id.mul bumpB.continuous_normed).integrable_of_hasCompactSupport
      bumpB.hasCompactSupport_normed.mul_left
  let mα : ℝ := ∫ t : ℝ, t * α t ∂volume
  let mβ : ℝ := ∫ t : ℝ, t * β t ∂volume
  have hmα_le : mα ≤ 3 := by
    calc
      mα = ∫ t : ℝ, t * α t ∂volume := rfl
      _ ≤ ∫ t : ℝ, 3 * α t ∂volume := by
        refine integral_mono hα_int_x (bumpA.integrable_normed.const_mul 3) fun t => ?_
        by_cases ht : t ∈ tsupport α
        · exact mul_le_mul_of_nonneg_right (hα_tsupp ht).2 (bumpA.nonneg_normed t)
        · rw [image_eq_zero_of_notMem_tsupport ht, mul_zero, mul_zero]
      _ = 3 := by rw [integral_const_mul, bumpA.integral_normed, mul_one]
  have hmβ_ge : 4 ≤ mβ := by
    calc
      (4 : ℝ) = ∫ t : ℝ, 4 * β t ∂volume := by
        rw [integral_const_mul, bumpB.integral_normed, mul_one]
      _ ≤ ∫ t : ℝ, t * β t ∂volume := by
        refine integral_mono (bumpB.integrable_normed.const_mul 4) hβ_int_x fun t => ?_
        by_cases ht : t ∈ tsupport β
        · exact mul_le_mul_of_nonneg_right (hβ_tsupp ht).1 (bumpB.nonneg_normed t)
        · rw [image_eq_zero_of_notMem_tsupport ht, mul_zero, mul_zero]
      _ = mβ := rfl
  let D : ℝ := mβ - mα
  have hD_ne : D ≠ 0 := by dsimp [D]; linarith
  let η₀ : ℝ → ℝ := fun t => D⁻¹ * (mβ * α t - mα * β t)
  let η₁ : ℝ → ℝ := fun t => D⁻¹ * (β t - α t)
  have hη₀_cd : ContDiff ℝ ∞ η₀ :=
    contDiff_const.mul ((contDiff_const.mul bumpA.contDiff_normed).sub
      (contDiff_const.mul bumpB.contDiff_normed))
  have hη₁_cd : ContDiff ℝ ∞ η₁ :=
    contDiff_const.mul (bumpB.contDiff_normed.sub bumpA.contDiff_normed)
  have hη₀_supp : HasCompactSupport η₀ :=
    ((bumpA.hasCompactSupport_normed.mul_left).sub
      (bumpB.hasCompactSupport_normed.mul_left)).mul_left
  have hη₁_supp : HasCompactSupport η₁ :=
    (bumpB.hasCompactSupport_normed.sub bumpA.hasCompactSupport_normed).mul_left
  have hη₀_subI : tsupport η₀ ⊆ halfLine := by
    refine (tsupport_mul_subset_right).trans ?_
    refine (tsupport_sub _ _).trans (Set.union_subset ?_ ?_)
    · exact (tsupport_mul_subset_right).trans hα_subI
    · exact (tsupport_mul_subset_right).trans hβ_subI
  have hη₁_subI : tsupport η₁ ⊆ halfLine :=
    (tsupport_mul_subset_right).trans ((tsupport_sub _ _).trans (Set.union_subset hβ_subI hα_subI))
  have hη₀_m0 : ∫ t : ℝ, η₀ t ∂volume = 1 := by
    simp only [η₀, integral_const_mul]
    rw [integral_sub (bumpA.integrable_normed.const_mul mβ) (bumpB.integrable_normed.const_mul mα),
      integral_const_mul, integral_const_mul, bumpA.integral_normed, bumpB.integral_normed]
    simp only [mul_one]
    exact inv_mul_cancel₀ hD_ne
  have hη₀_m1 : ∫ t : ℝ, t * η₀ t ∂volume = 0 := by
    have heq : (fun t : ℝ => t * η₀ t) = fun t => D⁻¹ * (mβ * (t * α t) - mα * (t * β t)) := by
      ext t; dsimp [η₀]; ring
    rw [heq, integral_const_mul, integral_sub (hα_int_x.const_mul mβ) (hβ_int_x.const_mul mα),
      integral_const_mul, integral_const_mul]
    change D⁻¹ * (mβ * mα - mα * mβ) = 0
    ring
  have hη₁_m0 : ∫ t : ℝ, η₁ t ∂volume = 0 := by
    simp only [η₁, integral_const_mul]
    rw [integral_sub bumpB.integrable_normed bumpA.integrable_normed,
      bumpB.integral_normed, bumpA.integral_normed, sub_self, mul_zero]
  have hη₁_m1 : ∫ t : ℝ, t * η₁ t ∂volume = 1 := by
    have heq : (fun t : ℝ => t * η₁ t) = fun t => D⁻¹ * (t * β t - t * α t) := by
      ext t; dsimp [η₁]; ring
    rw [heq, integral_const_mul, integral_sub hβ_int_x hα_int_x]
    change D⁻¹ * (mβ - mα) = 1
    exact inv_mul_cancel₀ hD_ne
  let c₀ : ℂ := ∫ t : ℝ, (η₀ t : ℂ) * h t ∂μHalf
  let c₁ : ℂ := ∫ t : ℝ, (η₁ t : ℂ) * h t ∂μHalf
  refine ⟨c₀, c₁, ?_⟩
  have hTestZero : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ halfLine →
      (∫ t : ℝ, χ t • (h t - (c₀ + c₁ * (t : ℂ))) ∂volume) = 0 := by
    intro χ hχ_cd hχ_supp hχ_subI
    have hχ_int : Integrable χ volume := hχ_cd.continuous.integrable_of_hasCompactSupport hχ_supp
    have hχ_int_x : Integrable (fun t : ℝ => t * χ t) volume :=
      (continuous_id.mul hχ_cd.continuous).integrable_of_hasCompactSupport hχ_supp.mul_left
    let A0 : ℝ := ∫ t : ℝ, χ t ∂volume
    let B0 : ℝ := ∫ t : ℝ, t * χ t ∂volume
    let χt : ℝ → ℝ := fun t => χ t - A0 * η₀ t - B0 * η₁ t
    have hχt_cd : ContDiff ℝ ∞ χt :=
      (hχ_cd.sub (contDiff_const.mul hη₀_cd)).sub (contDiff_const.mul hη₁_cd)
    have hχt_supp : HasCompactSupport χt :=
      (hχ_supp.sub hη₀_supp.mul_left).sub hη₁_supp.mul_left
    have hχt_subI : tsupport χt ⊆ halfLine := by
      refine (tsupport_sub _ _).trans (Set.union_subset ?_ ((tsupport_mul_subset_right).trans hη₁_subI))
      exact (tsupport_sub _ _).trans (Set.union_subset hχ_subI ((tsupport_mul_subset_right).trans hη₀_subI))
    have hη₀_int : Integrable η₀ volume := hη₀_cd.continuous.integrable_of_hasCompactSupport hη₀_supp
    have hη₁_int : Integrable η₁ volume := hη₁_cd.continuous.integrable_of_hasCompactSupport hη₁_supp
    have hη₀_int_x : Integrable (fun t : ℝ => t * η₀ t) volume :=
      (continuous_id.mul hη₀_cd.continuous).integrable_of_hasCompactSupport hη₀_supp.mul_left
    have hη₁_int_x : Integrable (fun t : ℝ => t * η₁ t) volume :=
      (continuous_id.mul hη₁_cd.continuous).integrable_of_hasCompactSupport hη₁_supp.mul_left
    have hχt_m0 : ∫ t : ℝ, χt t ∂volume = 0 := by
      dsimp only [χt]
      have hsub1 : Integrable (fun t => χ t - A0 * η₀ t) volume :=
        hχ_int.sub (hη₀_int.const_mul A0)
      rw [integral_sub hsub1 (hη₁_int.const_mul B0),
        integral_sub hχ_int (hη₀_int.const_mul A0),
        integral_const_mul A0, integral_const_mul B0, hη₀_m0, hη₁_m0]
      dsimp only [A0]; ring
    have hχt_m1 : ∫ t : ℝ, t * χt t ∂volume = 0 := by
      have heq : (fun t : ℝ => t * χt t) = fun t => (t * χ t - A0 * (t * η₀ t)) - B0 * (t * η₁ t) := by
        ext t; dsimp [χt]; ring
      have hsub1 : Integrable (fun t => t * χ t - A0 * (t * η₀ t)) volume :=
        hχ_int_x.sub (hη₀_int_x.const_mul A0)
      rw [heq, integral_sub hsub1 (hη₁_int_x.const_mul B0),
        integral_sub hχ_int_x (hη₀_int_x.const_mul A0),
        integral_const_mul, integral_const_mul, hη₀_m1, hη₁_m1]
      dsimp only [B0]; ring
    obtain ⟨a, b, ha1, hab, hSubIoo⟩ := compact_support_subset_Ioo hχt_supp hχt_subI
    have hχt_out : ∀ t ∉ Set.Ioo a b, χt t = 0 := fun t ht =>
      image_eq_zero_of_notMem_tsupport (fun h => ht (hSubIoo h))
    let Φ₁ : ℝ → ℝ := fun t => ∫ s in a..t, χt s
    let Φ₂ : ℝ → ℝ := fun t => ∫ s in a..t, Φ₁ s
    have hΦ₁_d : ∀ t : ℝ, HasDerivAt Φ₁ (χt t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hχt_cd.continuous.intervalIntegrable a t)
        (hχt_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) hχt_cd.continuous.continuousAt
    have hΦ₁_cont : Continuous Φ₁ := continuous_iff_continuousAt.mpr fun t => (hΦ₁_d t).continuousAt
    have hΦ₂_d : ∀ t : ℝ, HasDerivAt Φ₂ (Φ₁ t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hΦ₁_cont.intervalIntegrable a t)
        (hΦ₁_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hΦ₁_cont.continuousAt
    have hΦ₂_cd2 : ContDiff ℝ 2 Φ₂ := by
      have h1 : ContDiff ℝ (1 + 1) Φ₂ := by
        rw [contDiff_succ_iff_deriv]
        refine ⟨fun t => (hΦ₂_d t).differentiableAt, by simp, ?_⟩
        have hdeq : deriv Φ₂ = Φ₁ := funext fun t => (hΦ₂_d t).deriv
        rw [hdeq, contDiff_one_iff_deriv]
        refine ⟨fun t => (hΦ₁_d t).differentiableAt, ?_⟩
        have hdeq2 : deriv Φ₁ = χt := funext fun t => (hΦ₁_d t).deriv
        rw [hdeq2]
        exact hχt_cd.continuous
      convert h1 using 1; norm_num
    have hΦ₁_le_a : ∀ t ≤ a, Φ₁ t = 0 := by
      intro t ht
      dsimp only [Φ₁]
      rw [intervalIntegral.integral_of_ge ht, neg_eq_zero]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => hχt_out s (fun h => by linarith [h.1, hs.2])
    have hΦ₁_ge_b : ∀ t ≥ b, Φ₁ t = 0 := by
      intro t ht
      dsimp only [Φ₁]
      rw [intervalIntegral.integral_of_le (hab.le.trans ht)]
      have hEq : (∫ s in Set.Ioc a t, χt s) = ∫ s : ℝ, χt s ∂volume := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => hχt_out s ?_
        intro h
        exact hs ⟨h.1, h.2.le.trans ht⟩
      rw [hEq, hχt_m0]
    have hΦ₂_le_a : ∀ t ≤ a, Φ₂ t = 0 := by
      intro t ht
      dsimp only [Φ₂]
      rw [intervalIntegral.integral_of_ge ht, neg_eq_zero]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => hΦ₁_le_a s hs.2
    have hΦ₂_ge_b : ∀ t ≥ b, Φ₂ t = 0 := by
      intro t ht
      have hsplit : Φ₂ t = (∫ s in a..b, Φ₁ s) + ∫ s in b..t, Φ₁ s :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hΦ₁_cont.intervalIntegrable a b) (hΦ₁_cont.intervalIntegrable b t)).symm
      rw [hsplit]
      have hTail : (∫ s in b..t, Φ₁ s) = 0 := by
        rw [intervalIntegral.integral_of_le ht]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => hΦ₁_ge_b s hs.1.le
      have hMain : (∫ s in a..b, Φ₁ s) = 0 := by
        have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (u := fun s : ℝ => s) (u' := fun _ => (1 : ℝ)) (v := Φ₁) (v' := χt)
          (fun s _ => hasDerivAt_id s) (fun s _ => hΦ₁_d s)
          (continuous_const.intervalIntegrable a b) (hχt_cd.continuous.intervalIntegrable a b)
        simp only [one_mul, hΦ₁_le_a a le_rfl, hΦ₁_ge_b b le_rfl, mul_zero, sub_zero, zero_sub] at hIBP
        have hEqM1 : (∫ s in a..b, s * χt s) = ∫ s : ℝ, s * χt s ∂volume := by
          rw [intervalIntegral.integral_of_le hab.le]
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
          have hnot : s ∉ Set.Ioo a b := fun h => hs ⟨h.1, h.2.le⟩
          simp [hχt_out s hnot]
        rw [hEqM1, hχt_m1] at hIBP
        linarith
      rw [hMain, hTail, add_zero]
    have hΦ₂_supp_sub : Function.support Φ₂ ⊆ Set.Icc a b := by
      intro t ht
      by_contra hnot
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with hlt | hgt
      · exact ht (hΦ₂_le_a t hlt.le)
      · exact ht (hΦ₂_ge_b t hgt.le)
    have hΦ₂_tsupp : tsupport Φ₂ ⊆ halfLine := by
      refine (closure_minimal hΦ₂_supp_sub isClosed_Icc).trans ?_
      intro t ht
      simp only [halfLine, Set.mem_Ioi]
      linarith [ht.1]
    have hΦ₂_compact : HasCompactSupport Φ₂ :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hΦ₂_supp_sub
    have hddΦ₂ : deriv (deriv Φ₂) = χt := by
      have h1 : deriv Φ₂ = Φ₁ := funext fun t => (hΦ₂_d t).deriv
      rw [h1]
      exact funext fun t => (hΦ₁_d t).deriv
    have hZeroΦ := hZero Φ₂ ⟨hΦ₂_cd2, hΦ₂_compact, hΦ₂_tsupp⟩
    rw [hddΦ₂] at hZeroΦ
    -- Integrability of (φ : ℂ) * h on μHalf for any smooth compactly supported φ in I
    have hIntMul : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ halfLine →
        Integrable (fun t : ℝ => (φ t : ℂ) * h t) μHalf := by
      intro φ hcd hcs hts
      have h1 : IntegrableOn (fun t : ℝ => (φ t : ℂ) * h t) (tsupport φ) volume :=
        (hh.integrableOn_compact_subset hts hcs).continuousOn_mul
          (Complex.continuous_ofReal.comp hcd.continuous).continuousOn hcs
      have h2 : Integrable (fun t : ℝ => (φ t : ℂ) * h t) (μHalf.restrict (tsupport φ)) := by
        rw [μHalf, Measure.restrict_restrict_of_subset hts]
        exact h1
      refine ((integrable_indicator_iff hcs.measurableSet).mpr h2).congr ?_
      filter_upwards with t
      by_cases ht : t ∈ tsupport φ
      · simp [Set.indicator_of_mem ht]
      · simp [Set.indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport ht]
    have hIntχ := hIntMul χ hχ_cd hχ_supp hχ_subI
    have hIntη₀ := hIntMul η₀ hη₀_cd hη₀_supp hη₀_subI
    have hIntη₁ := hIntMul η₁ hη₁_cd hη₁_supp hη₁_subI
    have hSplitχt :
        (∫ t : ℝ, h t * (χt t : ℂ) ∂μHalf) =
          (∫ t : ℝ, (χ t : ℂ) * h t ∂μHalf) - (A0 : ℂ) * c₀ - (B0 : ℂ) * c₁ := by
      have heq : (fun t : ℝ => h t * (χt t : ℂ)) =
          fun t => ((χ t : ℂ) * h t - (A0 : ℂ) * ((η₀ t : ℂ) * h t)) -
            (B0 : ℂ) * ((η₁ t : ℂ) * h t) := by
        ext t; simp only [χt, Complex.ofReal_sub, Complex.ofReal_mul]; ring
      have hsub1 : Integrable (fun t => (χ t : ℂ) * h t - (A0 : ℂ) * ((η₀ t : ℂ) * h t)) μHalf :=
        hIntχ.sub (hIntη₀.const_mul _)
      rw [heq, integral_sub hsub1 (hIntη₁.const_mul _),
        integral_sub hIntχ (hIntη₀.const_mul _), integral_const_mul, integral_const_mul]
    rw [hSplitχt] at hZeroΦ
    -- Relate volume integral of χ • (h - c₀ - c₁*t) to μHalf
    have hVolToHalf :
        (∫ t : ℝ, χ t • (h t - (c₀ + c₁ * (t : ℂ))) ∂volume) =
          ∫ t : ℝ, χ t • (h t - (c₀ + c₁ * (t : ℂ))) ∂μHalf := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
      rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hχ_subI h)), zero_smul]
    rw [hVolToHalf]
    have hCompχC : HasCompactSupport (fun t : ℝ => (χ t : ℂ)) := by
      change IsCompact (tsupport (fun t : ℝ => (χ t : ℂ)))
      have hs : Function.support (fun t : ℝ => (χ t : ℂ)) = Function.support χ := by
        ext t; simp [Function.mem_support]
      rw [tsupport, hs]; exact hχ_supp
    have hCompXχC : HasCompactSupport (fun t : ℝ => ((t * χ t : ℝ) : ℂ)) := by
      change IsCompact (tsupport (fun t : ℝ => ((t * χ t : ℝ) : ℂ)))
      have hs : Function.support (fun t : ℝ => ((t * χ t : ℝ) : ℂ)) =
          Function.support (fun t => t * χ t) := by
        ext t; simp [Function.mem_support]
      rw [tsupport, hs]; exact hχ_supp.mul_left
    have hIntC0 : Integrable (fun t : ℝ => (χ t : ℂ) * c₀) μHalf :=
      ((Complex.continuous_ofReal.comp hχ_cd.continuous).integrable_of_hasCompactSupport
        hCompχC).mul_const c₀ |>.integrableOn
    have hIntC1 : Integrable (fun t : ℝ => ((t * χ t : ℝ) : ℂ) * c₁) μHalf :=
      ((Complex.continuous_ofReal.comp (continuous_id.mul hχ_cd.continuous)).integrable_of_hasCompactSupport
        hCompXχC).mul_const c₁ |>.integrableOn
    have hRew : (fun t : ℝ => χ t • (h t - (c₀ + c₁ * (t : ℂ)))) =
        fun t => ((χ t : ℂ) * h t - (χ t : ℂ) * c₀) - ((t * χ t : ℝ) : ℂ) * c₁ := by
      ext t
      simp only [Complex.real_smul, Complex.ofReal_mul]
      ring
    have hsubC : Integrable (fun t => (χ t : ℂ) * h t - (χ t : ℂ) * c₀) μHalf :=
      hIntχ.sub hIntC0
    rw [hRew, integral_sub hsubC hIntC1, integral_sub hIntχ hIntC0,
      integral_mul_const, integral_mul_const]
    have hA0_eq : (∫ t : ℝ, (χ t : ℂ) ∂μHalf) = (A0 : ℂ) := by
      rw [show (∫ t : ℝ, (χ t : ℂ) ∂μHalf) = ∫ t : ℝ, (χ t : ℂ) ∂volume from
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
          simp [image_eq_zero_of_notMem_tsupport (fun h => ht (hχ_subI h))]]
      exact Complex.ofRealCLM.integral_comp_comm hχ_int
    have hB0_eq : (∫ t : ℝ, ((t * χ t : ℝ) : ℂ) ∂μHalf) = (B0 : ℂ) := by
      rw [show (∫ t : ℝ, ((t * χ t : ℝ) : ℂ) ∂μHalf) = ∫ t : ℝ, ((t * χ t : ℝ) : ℂ) ∂volume from
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
          simp [image_eq_zero_of_notMem_tsupport (fun h => ht (hχ_subI h))]]
      exact Complex.ofRealCLM.integral_comp_comm hχ_int_x
    rw [hA0_eq, hB0_eq]
    exact hZeroΦ
  have hDiffLoc : LocallyIntegrableOn (fun t : ℝ => h t - (c₀ + c₁ * (t : ℂ))) halfLine volume :=
    hh.sub ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn.locallyIntegrableOn
      isOpen_Ioi.measurableSet)
  have hAe := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hDiffLoc hTestZero
  rw [ae_restrict_iff' isOpen_Ioi.measurableSet]
  filter_upwards [hAe] with t ht htI
  exact sub_eq_zero.mp (ht htI)

/-! ### Part 4: Classical ODE solution, uniqueness, admissibility, and tail integral -/

private lemma classical_ode_solution {y y' : ℝ → ℂ} {freqAbs : ℝ} (hFreq : 0 ≤ freqAbs)
    (hy : ∀ t ∈ halfLine, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ halfLine, HasDerivAt y' ((freqAbs : ℂ) ^ 2 * y t) t) :
    ∃ k : ℂ × ℂ, ∀ t ∈ halfLine,
      y t = if freqAbs = 0 then k.1 + k.2 * ((t - 1 : ℝ) : ℂ)
        else (Real.exp (-freqAbs * (t - 1)) : ℂ) * k.1 +
          (Real.exp (freqAbs * (t - 1)) : ℂ) * k.2 := by
  rcases hFreq.eq_or_lt with rfl | hpos
  · have hy'_zero : ∀ t ∈ halfLine, deriv y' t = 0 := fun t ht => by
      simpa using (hy' t ht).deriv
    obtain ⟨k₂, hk₂⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (hy' t ht).differentiableAt.differentiableWithinAt) hy'_zero
    let w : ℝ → ℂ := fun t => y t - k₂ * ((t - 1 : ℝ) : ℂ)
    have hw_d : ∀ t ∈ halfLine, HasDerivAt w 0 t := by
      intro t ht
      have hlin : HasDerivAt (fun s : ℝ => k₂ * ((s - 1 : ℝ) : ℂ)) k₂ t := by
        have h1 : HasDerivAt (fun s : ℝ => ((s - 1 : ℝ) : ℂ)) 1 t := by
          have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).sub_const 1)
          simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, id_eq] using h
        simpa only [mul_one] using h1.const_mul k₂
      have hw := (hy t ht).sub hlin
      rw [hk₂ t ht, sub_self] at hw
      exact hw
    obtain ⟨k₁, hk₁⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (hw_d t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hw_d t ht).deriv)
    refine ⟨(k₁, k₂), fun t ht => ?_⟩
    simp only [↓reduceIte]
    have h := hk₁ t ht
    dsimp only [w] at h
    linear_combination h
  · let zP : ℝ → ℂ := fun t =>
      (Real.exp (-freqAbs * (t - 1)) : ℂ) * ((freqAbs : ℂ) * y t + y' t)
    let zM : ℝ → ℂ := fun t =>
      (Real.exp (freqAbs * (t - 1)) : ℂ) * ((freqAbs : ℂ) * y t - y' t)
    have hzP_d : ∀ t ∈ halfLine, HasDerivAt zP 0 t := by
      intro t ht
      have h1 := hasDerivAt_complex_exp_linear (-freqAbs) t
      have h2 := ((hy t ht).const_mul (freqAbs : ℂ)).add (hy' t ht)
      have hmul : HasDerivAt zP
          (((-freqAbs : ℝ) : ℂ) * (Real.exp (-freqAbs * (t - 1)) : ℂ) * ((freqAbs : ℂ) * y t + y' t) +
            (Real.exp (-freqAbs * (t - 1)) : ℂ) * ((freqAbs : ℂ) * y' t + (freqAbs : ℂ) ^ 2 * y t)) t :=
        h1.mul h2
      have hzero :
          ((-freqAbs : ℝ) : ℂ) * (Real.exp (-freqAbs * (t - 1)) : ℂ) * ((freqAbs : ℂ) * y t + y' t) +
            (Real.exp (-freqAbs * (t - 1)) : ℂ) * ((freqAbs : ℂ) * y' t + (freqAbs : ℂ) ^ 2 * y t) = 0 := by
        simp only [Complex.ofReal_neg]
        ring
      rwa [hzero] at hmul
    have hzM_d : ∀ t ∈ halfLine, HasDerivAt zM 0 t := by
      intro t ht
      have h1 := hasDerivAt_complex_exp_linear freqAbs t
      have h2 := ((hy t ht).const_mul (freqAbs : ℂ)).sub (hy' t ht)
      have hmul : HasDerivAt zM
          ((freqAbs : ℂ) * (Real.exp (freqAbs * (t - 1)) : ℂ) * ((freqAbs : ℂ) * y t - y' t) +
            (Real.exp (freqAbs * (t - 1)) : ℂ) * ((freqAbs : ℂ) * y' t - (freqAbs : ℂ) ^ 2 * y t)) t :=
        h1.mul h2
      have hzero :
          (freqAbs : ℂ) * (Real.exp (freqAbs * (t - 1)) : ℂ) * ((freqAbs : ℂ) * y t - y' t) +
            (Real.exp (freqAbs * (t - 1)) : ℂ) * ((freqAbs : ℂ) * y' t - (freqAbs : ℂ) ^ 2 * y t) = 0 := by
        ring
      rwa [hzero] at hmul
    obtain ⟨cP, hcP⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (hzP_d t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hzP_d t ht).deriv)
    obtain ⟨cM, hcM⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (hzM_d t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hzM_d t ht).deriv)
    let denom : ℂ := 2 * (freqAbs : ℂ)
    have hdenom : denom ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')
    refine ⟨(cM / denom, cP / denom), fun t ht => ?_⟩
    simp only [hpos.ne', ↓reduceIte]
    have hP := hcP t ht
    have hM := hcM t ht
    dsimp only [zP, zM] at hP hM
    have he1 : (Real.exp (-freqAbs * (t - 1)) : ℂ) * (Real.exp (freqAbs * (t - 1)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      have : -freqAbs * (t - 1) + freqAbs * (t - 1) = 0 := by ring
      rw [this, Real.exp_zero, Complex.ofReal_one]
    have hcomb :
        (Real.exp (-freqAbs * (t - 1)) : ℂ) * cM + (Real.exp (freqAbs * (t - 1)) : ℂ) * cP =
          denom * y t := by
      rw [← hM, ← hP]
      calc
        (Real.exp (-freqAbs * (t - 1)) : ℂ) *
              ((Real.exp (freqAbs * (t - 1)) : ℂ) * ((freqAbs : ℂ) * y t - y' t)) +
            (Real.exp (freqAbs * (t - 1)) : ℂ) *
              ((Real.exp (-freqAbs * (t - 1)) : ℂ) * ((freqAbs : ℂ) * y t + y' t))
            = ((Real.exp (-freqAbs * (t - 1)) : ℂ) * (Real.exp (freqAbs * (t - 1)) : ℂ)) *
                ((freqAbs : ℂ) * y t - y' t) +
              ((Real.exp (-freqAbs * (t - 1)) : ℂ) * (Real.exp (freqAbs * (t - 1)) : ℂ)) *
                ((freqAbs : ℂ) * y t + y' t) := by ring
        _ = denom * y t := by rw [he1]; dsimp [denom]; ring
    apply mul_left_cancel₀ hdenom
    calc
      denom * y t
          = (Real.exp (-freqAbs * (t - 1)) : ℂ) * cM + (Real.exp (freqAbs * (t - 1)) : ℂ) * cP :=
            hcomb.symm
      _ = denom * ((Real.exp (-freqAbs * (t - 1)) : ℂ) * (cM / denom) +
            (Real.exp (freqAbs * (t - 1)) : ℂ) * (cP / denom)) := by
            field_simp [hdenom]

private lemma modeProfile_contDiff (freqAbs κ : ℝ) (k : ℂ × ℂ) :
    ContDiff ℝ ∞ (modeProfile freqAbs κ k) := by
  have hExp : ∀ c : ℝ, ContDiff ℝ ∞ (fun t : ℝ => (Real.exp (c * (t - 1)) : ℂ)) := fun c =>
    Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  unfold modeProfile
  by_cases h0 : freqAbs = 0
  · simp only [h0, ↓reduceIte]
    exact (hExp (-κ)).mul
      (contDiff_const.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_id.sub contDiff_const))))
  · simp only [h0, ↓reduceIte]
    exact ((hExp (-κ - freqAbs)).mul contDiff_const).add ((hExp (-κ + freqAbs)).mul contDiff_const)

private lemma continuous_eqOn_Ioi_of_ae_eq {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hae : f =ᵐ[μHalf] g) : ∀ t ∈ halfLine, f t = g t := by
  intro t ht
  by_contra hne
  have hOpen : IsOpen {s : ℝ | s ∈ halfLine ∧ f s ≠ g s} :=
    isOpen_Ioi.inter (isOpen_ne_fun hf hg)
  have hMem : t ∈ {s : ℝ | s ∈ halfLine ∧ f s ≠ g s} := ⟨ht, hne⟩
  have hPos : 0 < volume {s : ℝ | s ∈ halfLine ∧ f s ≠ g s} := hOpen.measure_pos volume ⟨t, hMem⟩
  have hSub : {s : ℝ | s ∈ halfLine ∧ f s ≠ g s} ⊆ halfLine := fun _ h => h.1
  have hZero : μHalf {s : ℝ | s ∈ halfLine ∧ f s ≠ g s} = 0 := by
    have hle : μHalf {s : ℝ | s ∈ halfLine ∧ f s ≠ g s} ≤ μHalf {s : ℝ | f s ≠ g s} :=
      measure_mono fun _ h => h.2
    exact le_antisymm (hle.trans (ae_iff.mp hae).le) bot_le
  rw [Measure.restrict_apply hOpen.measurableSet, Set.inter_eq_left.mpr hSub] at hZero
  exact hPos.ne' hZero

private lemma modeProfile_unique {freqAbs κ : ℝ} {k₁ k₂ : ℂ × ℂ}
    (hEq : modeProfile freqAbs κ k₁ =ᵐ[μHalf] modeProfile freqAbs κ k₂) : k₁ = k₂ := by
  have hAll := continuous_eqOn_Ioi_of_ae_eq
    (modeProfile_contDiff freqAbs κ k₁).continuous
    (modeProfile_contDiff freqAbs κ k₂).continuous hEq
  have h2 := hAll 2 (by norm_num)
  have h3 := hAll 3 (by norm_num)
  by_cases h0 : freqAbs = 0
  · simp only [modeProfile, h0, ↓reduceIte] at h2 h3
    have he2 : (Real.exp (-κ * (2 - 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    have he3 : (Real.exp (-κ * (3 - 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    have h2' := mul_left_cancel₀ he2 h2
    have h3' := mul_left_cancel₀ he3 h3
    norm_num at h2' h3'
    ext
    · linear_combination 2 * h2' - h3'
    · linear_combination h3' - h2'
  · simp only [modeProfile, h0, ↓reduceIte] at h2 h3
    have hRew : ∀ (t : ℝ) (k : ℂ × ℂ),
        (Real.exp ((-κ - freqAbs) * (t - 1)) : ℂ) * k.1 +
          (Real.exp ((-κ + freqAbs) * (t - 1)) : ℂ) * k.2 =
        (Real.exp (-κ * (t - 1)) : ℂ) *
          ((Real.exp (-freqAbs * (t - 1)) : ℂ) * k.1 +
            (Real.exp (freqAbs * (t - 1)) : ℂ) * k.2) := by
      intro t k
      have h1 : (-κ - freqAbs) * (t - 1) = -κ * (t - 1) + -freqAbs * (t - 1) := by ring
      have h2 : (-κ + freqAbs) * (t - 1) = -κ * (t - 1) + freqAbs * (t - 1) := by ring
      rw [h1, h2, Real.exp_add, Real.exp_add, Complex.ofReal_mul, Complex.ofReal_mul]
      ring
    rw [hRew 2 k₁, hRew 2 k₂] at h2
    rw [hRew 3 k₁, hRew 3 k₂] at h3
    have h2' := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) h2
    have h3' := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) h3
    let e := (Real.exp freqAbs : ℂ)
    let ei := (Real.exp (-freqAbs) : ℂ)
    have hei : e * ei = 1 := by
      dsimp [e, ei]
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    have he_ne : e ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    have hdiff_ne : e - ei ≠ 0 := by
      intro heq
      dsimp [e, ei] at heq
      rw [← Complex.ofReal_sub, Complex.ofReal_eq_zero, sub_eq_zero] at heq
      have := Real.exp_injective heq
      apply h0
      linarith
    have h2s : ei * k₁.1 + e * k₁.2 = ei * k₂.1 + e * k₂.2 := by
      simpa only [e, ei, show (2 : ℝ) - 1 = 1 by norm_num, mul_one] using h2'
    have h3s : ei ^ 2 * k₁.1 + e ^ 2 * k₁.2 = ei ^ 2 * k₂.1 + e ^ 2 * k₂.2 := by
      have ha : Real.exp (-freqAbs * (3 - 1)) = Real.exp (-freqAbs) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hb : Real.exp (freqAbs * (3 - 1)) = Real.exp freqAbs ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      simpa only [e, ei, ha, hb, Complex.ofReal_pow] using h3'
    have hk2 : k₁.2 = k₂.2 := by
      have hlin : (e - ei) * (e * (k₁.2 - k₂.2)) = 0 := by
        calc
          (e - ei) * (e * (k₁.2 - k₂.2))
              = (ei ^ 2 * k₁.1 + e ^ 2 * k₁.2 - (ei ^ 2 * k₂.1 + e ^ 2 * k₂.2)) -
                ei * (ei * k₁.1 + e * k₁.2 - (ei * k₂.1 + e * k₂.2)) := by ring
          _ = 0 := by rw [h3s, h2s]; ring
      have h0' := (mul_eq_zero.mp hlin).resolve_left hdiff_ne
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0').resolve_left he_ne)
    have hk1 : k₁.1 = k₂.1 := by
      rw [hk2] at h2s
      have h0' : ei * (k₁.1 - k₂.1) = 0 := by linear_combination h2s
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0').resolve_left
        (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)))
    exact Prod.ext hk1 hk2

private lemma not_memLp_of_eventually_ge_pos {f : ℝ → ℂ} {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T)
    (hBound : ∀ t > T, c ≤ ‖f t‖) (hMem : MemLp f 2 μHalf) : False := by
  have hSub : Set.Ioi T ⊆ halfLine := fun t ht => lt_of_le_of_lt hT ht
  have hInt0 : IntegrableOn (fun t => ‖f t‖ ^ 2) halfLine volume :=
    (memLp_two_iff_integrable_sq_norm hMem.aestronglyMeasurable).mp hMem
  have hInt : IntegrableOn (fun t => ‖f t‖ ^ 2) (Set.Ioi T) volume := hInt0.mono_set hSub
  have hLintFin : ∫⁻ t in Set.Ioi T, ENNReal.ofReal (‖f t‖ ^ 2) ∂volume < (∞ : ℝ≥0∞) := by
    have h := hInt.2
    refine lt_of_le_of_lt ?_ h
    refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t _ => ?_)
    rw [Real.enorm_eq_ofReal (sq_nonneg _)]
  have hGe : ENNReal.ofReal (c ^ 2) * volume (Set.Ioi T) ≤
      ∫⁻ t in Set.Ioi T, ENNReal.ofReal (‖f t‖ ^ 2) ∂volume := by
    calc
      ENNReal.ofReal (c ^ 2) * volume (Set.Ioi T)
          = ∫⁻ _ in Set.Ioi T, ENNReal.ofReal (c ^ 2) ∂volume := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ t in Set.Ioi T, ENNReal.ofReal (‖f t‖ ^ 2) ∂volume := by
            refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t ht => ?_)
            exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith [hBound t ht]) (hBound t ht))
  rw [Real.volume_Ioi, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc)).ne'] at hGe
  exact not_lt_of_ge hGe hLintFin

private lemma modeProfile_admissible {freqAbs κ : ℝ} {k : ℂ × ℂ}
    (hMem : MemLp (modeProfile freqAbs κ k) 2 μHalf) : modeAdmissible freqAbs κ k := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0 hκ
    have hExpGe : ∀ t > (1 : ℝ), 1 ≤ Real.exp (-κ * (t - 1)) := fun t ht =>
      Real.one_le_exp (mul_nonneg (by linarith) (by linarith))
    have hk2 : k.2 = 0 := by
      by_contra hne
      have hpos : 0 < ‖k.2‖ := norm_pos_iff.mpr hne
      let T : ℝ := max 2 (1 + (‖k.1‖ + 1) / ‖k.2‖)
      refine not_memLp_of_eventually_ge_pos (T := T) zero_lt_one
        (le_trans (by norm_num) (le_max_left _ _)) (fun t ht => ?_) hMem
      have ht1 : 1 < t := by linarith [le_max_left (2 : ℝ) (1 + (‖k.1‖ + 1) / ‖k.2‖)]
      have ht2 : (‖k.1‖ + 1) / ‖k.2‖ < t - 1 := by
        linarith [le_max_right (2 : ℝ) (1 + (‖k.1‖ + 1) / ‖k.2‖)]
      have hmul : ‖k.1‖ + 1 < ‖k.2‖ * (t - 1) := by
        rw [mul_comm]
        exact (div_lt_iff₀ hpos).mp ht2
      simp only [modeProfile, h0, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hlin : 1 ≤ ‖k.1 + k.2 * ((t - 1 : ℝ) : ℂ)‖ := by
        have htri : ‖k.2 * ((t - 1 : ℝ) : ℂ)‖ - ‖k.1‖ ≤ ‖k.1 + k.2 * ((t - 1 : ℝ) : ℂ)‖ := by
          have := norm_sub_norm_le (k.2 * ((t - 1 : ℝ) : ℂ)) (-k.1)
          simpa [sub_neg_eq_add, add_comm] using this
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at htri
        linarith
      nlinarith [hExpGe t ht1]
    have hk1 : k.1 = 0 := by
      by_contra hne
      have hpos : 0 < ‖k.1‖ := norm_pos_iff.mpr hne
      refine not_memLp_of_eventually_ge_pos hpos le_rfl (fun t ht => ?_) hMem
      simp only [modeProfile, h0, hk2, ↓reduceIte, zero_mul, add_zero, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      nlinarith [hExpGe t ht]
    exact ⟨hk1, hk2⟩
  · -- 0 < freqAbs → 0 ≤ -κ - freqAbs → k.1 = 0
    intro hpos hle
    have hle2 : 0 ≤ -κ + freqAbs := by linarith
    -- First show k.2 = 0
    have hk2 : k.2 = 0 := by
      by_contra hne
      have h2pos : 0 < ‖k.2‖ := norm_pos_iff.mpr hne
      have hlim : Tendsto (fun t : ℝ => Real.exp (-2 * freqAbs * (t - 1)) * ‖k.1‖) atTop (𝓝 0) := by
        have hlin : Tendsto (fun t : ℝ => -2 * freqAbs * (t - 1)) atTop atBot := by
          have hneg : -2 * freqAbs < 0 := by linarith
          have hsub : Tendsto (fun t : ℝ => t - 1) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
          exact Tendsto.const_mul_atTop_of_neg hneg hsub
        simpa using (Real.tendsto_exp_atBot.comp hlin).mul_const ‖k.1‖
      obtain ⟨T₀, hT₀⟩ := (Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds (half_pos h2pos))))
      let T : ℝ := max 1 T₀
      refine not_memLp_of_eventually_ge_pos (T := T) (half_pos h2pos) (le_max_left _ _)
        (fun t ht => ?_) hMem
      have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
      have htT0 : T₀ ≤ t := le_trans (le_max_right _ _) ht.le
      have hsmall := hT₀ t htT0
      simp only [modeProfile, hpos.ne', ↓reduceIte]
      have hfact :
          (Real.exp ((-κ - freqAbs) * (t - 1)) : ℂ) * k.1 +
            (Real.exp ((-κ + freqAbs) * (t - 1)) : ℂ) * k.2 =
          (Real.exp ((-κ + freqAbs) * (t - 1)) : ℂ) *
            ((Real.exp (-2 * freqAbs * (t - 1)) : ℂ) * k.1 + k.2) := by
        have h1 : (-κ - freqAbs) * (t - 1) = (-κ + freqAbs) * (t - 1) + -2 * freqAbs * (t - 1) := by ring
        rw [h1, Real.exp_add, Complex.ofReal_mul]
        ring
      rw [hfact, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hExpGe : 1 ≤ Real.exp ((-κ + freqAbs) * (t - 1)) :=
        Real.one_le_exp (mul_nonneg hle2 (by linarith))
      have hTri : ‖k.2‖ / 2 ≤ ‖(Real.exp (-2 * freqAbs * (t - 1)) : ℂ) * k.1 + k.2‖ := by
        have hsub := norm_sub_norm_le k.2 (-((Real.exp (-2 * freqAbs * (t - 1)) : ℂ) * k.1))
        simp only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_nonneg _)] at hsub
        rw [add_comm] at hsub
        linarith
      nlinarith
    by_contra hne
    have h1pos : 0 < ‖k.1‖ := norm_pos_iff.mpr hne
    refine not_memLp_of_eventually_ge_pos h1pos le_rfl (fun t ht => ?_) hMem
    simp only [modeProfile, hpos.ne', hk2, ↓reduceIte, mul_zero, add_zero, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hExpGe : 1 ≤ Real.exp ((-κ - freqAbs) * (t - 1)) :=
      Real.one_le_exp (mul_nonneg hle (by linarith))
    nlinarith
  · -- 0 < freqAbs → 0 ≤ -κ + freqAbs → k.2 = 0
    intro hpos hle2
    by_contra hne
    have h2pos : 0 < ‖k.2‖ := norm_pos_iff.mpr hne
    have hlim : Tendsto (fun t : ℝ => Real.exp (-2 * freqAbs * (t - 1)) * ‖k.1‖) atTop (𝓝 0) := by
      have hneg : -2 * freqAbs < 0 := by linarith
      have hsub : Tendsto (fun t : ℝ => t - 1) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
      simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hneg hsub)).mul_const ‖k.1‖
    obtain ⟨T₀, hT₀⟩ := (Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds (half_pos h2pos))))
    let T : ℝ := max 1 T₀
    refine not_memLp_of_eventually_ge_pos (T := T) (half_pos h2pos) (le_max_left _ _)
      (fun t ht => ?_) hMem
    have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have htT0 : T₀ ≤ t := le_trans (le_max_right _ _) ht.le
    have hsmall := hT₀ t htT0
    simp only [modeProfile, hpos.ne', ↓reduceIte]
    have hfact :
        (Real.exp ((-κ - freqAbs) * (t - 1)) : ℂ) * k.1 +
          (Real.exp ((-κ + freqAbs) * (t - 1)) : ℂ) * k.2 =
        (Real.exp ((-κ + freqAbs) * (t - 1)) : ℂ) *
          ((Real.exp (-2 * freqAbs * (t - 1)) : ℂ) * k.1 + k.2) := by
      have h1 : (-κ - freqAbs) * (t - 1) = (-κ + freqAbs) * (t - 1) + -2 * freqAbs * (t - 1) := by ring
      rw [h1, Real.exp_add, Complex.ofReal_mul]
      ring
    rw [hfact, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hExpGe : 1 ≤ Real.exp ((-κ + freqAbs) * (t - 1)) :=
      Real.one_le_exp (mul_nonneg hle2 (by linarith))
    have hTri : ‖k.2‖ / 2 ≤ ‖(Real.exp (-2 * freqAbs * (t - 1)) : ℂ) * k.1 + k.2‖ := by
      have hsub := norm_sub_norm_le k.2 (-((Real.exp (-2 * freqAbs * (t - 1)) : ℂ) * k.1))
      simp only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)] at hsub
      rw [add_comm] at hsub
      linarith
    nlinarith

private lemma tail_exp_sq_integral {α : ℝ} (hα : 0 < α) (T : ℝ) (c : ℝ) :
    (∫ t : ℝ, c * Real.exp (-2 * α * (t - 1)) ∂((volume : Measure ℝ).restrict (Set.Ioi T))) =
      c * Real.exp (-2 * α * (T - 1)) / (2 * α) := by
  let F : ℝ → ℝ := fun t => -(c * Real.exp (-2 * α * (t - 1)) / (2 * α))
  have hDeriv : ∀ t ∈ Set.Ici T, HasDerivAt F (c * Real.exp (-2 * α * (t - 1))) t := by
    intro t _
    have h1 := hasDerivAt_real_exp_linear (-2 * α) t
    have h2 : HasDerivAt F (-((c * ((-2 * α) * Real.exp (-2 * α * (t - 1)))) / (2 * α))) t :=
      ((h1.const_mul c).div_const (2 * α)).neg
    convert h2 using 1
    field_simp [hα.ne']
  have hTend : Tendsto F atTop (𝓝 0) := by
    have hneg : -2 * α < 0 := by linarith
    have hsub : Tendsto (fun t : ℝ => t - 1) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
    have hexp : Tendsto (fun t : ℝ => Real.exp (-2 * α * (t - 1))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hneg hsub)
    simpa [F] using ((hexp.const_mul c).div_const (2 * α)).neg
  have hInt : IntegrableOn (fun t => c * Real.exp (-2 * α * (t - 1))) (Set.Ioi T) volume := by
    have hnn : IntegrableOn (fun t => Real.exp (-2 * α * (t - 1))) (Set.Ioi T) volume := by
      have hEq : (fun t : ℝ => Real.exp (-2 * α * (t - 1))) =
          fun t => Real.exp (2 * α) * Real.exp (-(2 * α) * t) := by
        ext t; rw [← Real.exp_add]; congr 1; ring
      rw [hEq]
      exact (integrableOn_exp_mul_Ioi (by linarith : -(2 * α) < 0) T).const_mul _
    exact hnn.const_mul c
  have hRes := integral_Ioi_of_hasDerivAt_of_tendsto' hDeriv hInt hTend
  simpa [F] using hRes

/-! ### Part 5: Public theorems -/

theorem weak_weighted_scalar_half_line_modes_have_the_exact_L2_branches :
let I := Set.Ioi (1 : ℝ);
  let μ := (volume : Measure ℝ).restrict I;
  let Test := fun ψ : ℝ → ℝ => ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ I;
  let profile := fun (freqAbs κ : ℝ) (k : ℂ × ℂ) (t : ℝ) =>
    if freqAbs = 0 then (Real.exp (-κ * (t - 1)) : ℂ) * (k.1 + k.2 * ((t - 1 : ℝ) : ℂ))
    else (Real.exp ((-κ - freqAbs) * (t - 1)) : ℂ) * k.1 +
      (Real.exp ((-κ + freqAbs) * (t - 1)) : ℂ) * k.2;
  let admissible := fun (freqAbs κ : ℝ) (k : ℂ × ℂ) =>
    (freqAbs = 0 → κ ≤ 0 → k.1 = 0 ∧ k.2 = 0) ∧
    (0 < freqAbs → 0 ≤ -κ - freqAbs → k.1 = 0) ∧
    (0 < freqAbs → 0 ≤ -κ + freqAbs → k.2 = 0);
  ∀ (freqAbs κ : ℝ), 0 ≤ freqAbs → ∀ u : Lp ℂ 2 μ,
    (∀ ψ : ℝ → ℝ, Test ψ →
      (∫ t : ℝ, u t * (((freqAbs : ℂ)^2 - (κ : ℂ)^2) * (ψ t : ℂ) -
        ((deriv (deriv ψ) t : ℝ) : ℂ) + (2*(κ : ℂ))*((deriv ψ t : ℝ) : ℂ)) ∂μ) = 0) →
    ∃ k : ℂ × ℂ,
      (fun t : ℝ => u t) =ᵐ[μ] profile freqAbs κ k ∧
      (∀ k₂ : ℂ × ℂ, (fun t : ℝ => u t) =ᵐ[μ] profile freqAbs κ k₂ → k₂ = k) ∧
      ContDiff ℝ ∞ (profile freqAbs κ k) ∧ admissible freqAbs κ k ∧
      (freqAbs = 0 → ∀ t : ℝ, HasDerivAt
        (fun s : ℝ => (Real.exp (κ * (s - 1)) : ℂ) * profile freqAbs κ k s) k.2 t) ∧
      (0 < freqAbs → |κ| < freqAbs → ∀ T : ℝ, 1 < T →
        (∫ t : ℝ, ‖u t‖ ^ 2 ∂((volume : Measure ℝ).restrict (Set.Ioi T))) =
          ‖k.1‖ ^ 2 * Real.exp (-2 * (κ + freqAbs) * (T - 1)) / (2 * (κ + freqAbs))) := by
  intro I' μ' Test' profile' admissible' freqAbs κ hFreq u hWeak
  let g : ℝ → ℂ := fun t => (Real.exp (κ * (t - 1)) : ℂ) * u t
  have hg_loc : LocallyIntegrableOn g halfLine volume := locallyIntegrableOn_shifted κ u
  obtain ⟨hG1_cont, hG2_deriv, hG2_cont, hIBP⟩ := double_antideriv_ibp hg_loc freqAbs
  let G1 : ℝ → ℂ := fun t => ∫ s in (2 : ℝ)..t, (freqAbs : ℂ) ^ 2 * g s
  let G2 : ℝ → ℂ := fun t => ∫ s in (2 : ℝ)..t, G1 s
  have hh_loc : LocallyIntegrableOn (fun t => g t - G2 t) halfLine volume :=
    hg_loc.sub (hG2_cont.locallyIntegrableOn isOpen_Ioi.measurableSet)
  have hh_zero : ∀ φ : ℝ → ℝ, HalfTest φ →
      (∫ t : ℝ, (g t - G2 t) * ((deriv (deriv φ) t : ℝ) : ℂ) ∂μHalf) = 0 := by
    intro φ hφ
    have hShift := shift_weak_equation hWeak hφ
    have hIbp := hIBP φ hφ
    have hφ_at2 : ContDiff ℝ (1 + 1) φ := by convert hφ.1 using 1; norm_num
    have hdφ_cd1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ_at2).2.2
    have hddφ_cont : Continuous (deriv (deriv φ)) := hdφ_cd1.continuous_deriv le_rfl
    have hddφ_supp : HasCompactSupport (deriv (deriv φ)) := hφ.2.1.deriv.deriv
    have hddφ_subI : tsupport (deriv (deriv φ)) ⊆ halfLine :=
      ((tsupport_deriv_subset (f := deriv φ)).trans (tsupport_deriv_subset (f := φ))).trans hφ.2.2
    have hIntTerm : ∀ {f : ℝ → ℂ}, LocallyIntegrableOn f halfLine volume →
        ∀ {χ : ℝ → ℝ}, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ halfLine →
        Integrable (fun t : ℝ => f t * (χ t : ℂ)) μHalf := by
      intro f hf χ hχc hχs hχI
      have h1 : IntegrableOn (fun t : ℝ => (χ t : ℂ) * f t) (tsupport χ) volume :=
        (hf.integrableOn_compact_subset hχI hχs).continuousOn_mul
          (Complex.continuous_ofReal.comp hχc).continuousOn hχs
      have h2 : Integrable (fun t : ℝ => f t * (χ t : ℂ)) (μHalf.restrict (tsupport χ)) := by
        have h1' : Integrable (fun t : ℝ => (χ t : ℂ) * f t) (μHalf.restrict (tsupport χ)) := by
          rw [μHalf, Measure.restrict_restrict_of_subset hχI]
          exact h1
        exact h1'.congr (Eventually.of_forall fun t => mul_comm _ _)
      refine ((integrable_indicator_iff hχs.measurableSet).mpr h2).congr ?_
      filter_upwards with t
      by_cases ht : t ∈ tsupport χ
      · simp [Set.indicator_of_mem ht]
      · simp [Set.indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport ht]
    have hInt1 : Integrable (fun t : ℝ => g t * ((freqAbs : ℂ) ^ 2 * (φ t : ℂ))) μHalf := by
      have h := (hIntTerm hg_loc hφ.1.continuous hφ.2.1 hφ.2.2).const_mul ((freqAbs : ℂ) ^ 2)
      refine h.congr (Eventually.of_forall fun t => by ring)
    have hInt2 : Integrable (fun t : ℝ => g t * ((deriv (deriv φ) t : ℝ) : ℂ)) μHalf :=
      hIntTerm hg_loc hddφ_cont hddφ_supp hddφ_subI
    have hInt3 : Integrable (fun t : ℝ => G2 t * ((deriv (deriv φ) t : ℝ) : ℂ)) μHalf :=
      hIntTerm (hG2_cont.locallyIntegrableOn isOpen_Ioi.measurableSet) hddφ_cont hddφ_supp hddφ_subI
    have hShift' :
        (∫ t : ℝ, g t * ((freqAbs : ℂ) ^ 2 * (φ t : ℂ)) ∂μHalf) -
          (∫ t : ℝ, g t * ((deriv (deriv φ) t : ℝ) : ℂ) ∂μHalf) = 0 := by
      rw [← integral_sub hInt1 hInt2]
      refine Eq.trans ?_ hShift
      refine integral_congr_ae (Eventually.of_forall fun t => by ring)
    have hSub :
        (∫ t : ℝ, (g t - G2 t) * ((deriv (deriv φ) t : ℝ) : ℂ) ∂μHalf) =
          (∫ t : ℝ, g t * ((deriv (deriv φ) t : ℝ) : ℂ) ∂μHalf) -
            (∫ t : ℝ, G2 t * ((deriv (deriv φ) t : ℝ) : ℂ) ∂μHalf) := by
      rw [← integral_sub hInt2 hInt3]
      refine integral_congr_ae (Eventually.of_forall fun t => by ring)
    rw [hSub, hIbp]
    linear_combination -hShift'
  obtain ⟨c₀, c₁, hAff⟩ := two_moment_affine hh_loc hh_zero
  let y : ℝ → ℂ := fun t => G2 t + c₀ + c₁ * (t : ℂ)
  let y' : ℝ → ℂ := fun t => G1 t + c₁
  have hgy : g =ᵐ[μHalf] y := by
    filter_upwards [hAff] with t ht
    dsimp only [y]
    linear_combination ht
  have hy_cont : ContinuousOn y halfLine :=
    (hG2_cont.add continuousOn_const).add (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
  have hG1_eq_y : ∀ t ∈ halfLine, G1 t = ∫ s in (2 : ℝ)..t, (freqAbs : ℂ) ^ 2 * y s := by
    intro t ht
    have hSub : Set.uIoc 2 t ⊆ halfLine := by
      intro s hs
      simp only [halfLine, Set.mem_Ioi]
      exact lt_trans (lt_min (by norm_num : (1 : ℝ) < 2) ht) hs.1
    have hAeIoc : (fun s => (freqAbs : ℂ) ^ 2 * g s) =ᵐ[volume.restrict (Set.uIoc 2 t)]
        (fun s => (freqAbs : ℂ) ^ 2 * y s) := by
      have h := ae_restrict_of_ae_restrict_of_subset hSub hgy
      filter_upwards [h] with s hs
      rw [hs]
    exact intervalIntegral.integral_congr_ae_restrict hAeIoc
  have hG1_deriv : ∀ t ∈ halfLine, HasDerivAt G1 ((freqAbs : ℂ) ^ 2 * y t) t := by
    intro t ht
    have hEv : G1 =ᶠ[𝓝 t] fun u => ∫ s in (2 : ℝ)..u, (freqAbs : ℂ) ^ 2 * y s := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
      exact hG1_eq_y u hu
    have hInt : IntervalIntegrable (fun s => (freqAbs : ℂ) ^ 2 * y s) volume 2 t := by
      have hSub : Set.uIcc 2 t ⊆ halfLine := fun s hs =>
        lt_of_lt_of_le (lt_min (by norm_num : (1 : ℝ) < 2) ht) hs.1
      exact ((hy_cont.mono hSub).const_mul _).intervalIntegrable
    have hContAt : ContinuousAt (fun s => (freqAbs : ℂ) ^ 2 * y s) t :=
      (hy_cont.continuousAt (isOpen_Ioi.mem_nhds ht)).const_mul _
    have hMeas : StronglyMeasurableAtFilter (fun s => (freqAbs : ℂ) ^ 2 * y s) (𝓝 t) volume := by
      have h := (hy_cont.const_mul ((freqAbs : ℂ) ^ 2)).stronglyMeasurableAtFilter_nhdsWithin
        (μ := volume) isOpen_Ioi.measurableSet t
      rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds ht)] at h
    exact (intervalIntegral.integral_hasDerivAt_right hInt hMeas hContAt).congr_of_eventuallyEq hEv
  have hy_deriv : ∀ t ∈ halfLine, HasDerivAt y (y' t) t := by
    intro t ht
    have h1 := hG2_deriv t ht
    have h2 : HasDerivAt (fun s : ℝ => c₁ * (s : ℂ)) c₁ t := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
      have h' : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
        simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, id_eq] using h
      simpa only [mul_one] using h'.const_mul c₁
    exact (h1.add_const c₀).add h2
  have hy'_deriv : ∀ t ∈ halfLine, HasDerivAt y' ((freqAbs : ℂ) ^ 2 * y t) t := fun t ht => by
    simpa [y'] using (hG1_deriv t ht).add_const c₁
  obtain ⟨k, hk_y⟩ := classical_ode_solution hFreq hy_deriv hy'_deriv
  have hu_ae : (fun t : ℝ => u t) =ᵐ[μHalf] modeProfile freqAbs κ k := by
    filter_upwards [hgy, ae_restrict_mem isOpen_Ioi.measurableSet] with t hgt htI
    have hyt := hk_y t htI
    have hExpMul : (Real.exp (-κ * (t - 1)) : ℂ) * (Real.exp (κ * (t - 1)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      have : -κ * (t - 1) + κ * (t - 1) = 0 := by ring
      rw [this, Real.exp_zero, Complex.ofReal_one]
    have hu_eq : u t = (Real.exp (-κ * (t - 1)) : ℂ) * y t := by
      calc
        u t = ((Real.exp (-κ * (t - 1)) : ℂ) * (Real.exp (κ * (t - 1)) : ℂ)) * u t := by
              rw [hExpMul, one_mul]
        _ = (Real.exp (-κ * (t - 1)) : ℂ) * g t := by dsimp [g]; ring
        _ = (Real.exp (-κ * (t - 1)) : ℂ) * y t := by rw [hgt]
    rw [hu_eq, hyt]
    unfold modeProfile
    by_cases h0 : freqAbs = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
      have h1 : (-κ - freqAbs) * (t - 1) = -κ * (t - 1) + -freqAbs * (t - 1) := by ring
      have h2 : (-κ + freqAbs) * (t - 1) = -κ * (t - 1) + freqAbs * (t - 1) := by ring
      rw [h1, h2, Real.exp_add, Real.exp_add, Complex.ofReal_mul, Complex.ofReal_mul]
      ring
  have hMemProf : MemLp (modeProfile freqAbs κ k) 2 μHalf := (Lp.memLp u).ae_eq hu_ae
  have hAdm : modeAdmissible freqAbs κ k := modeProfile_admissible hMemProf
  refine ⟨k, hu_ae, ?_, modeProfile_contDiff freqAbs κ k, hAdm, ?_, ?_⟩
  · intro k₂ hk₂
    exact modeProfile_unique (hk₂.symm.trans hu_ae)
  · intro h0 t
    have hEq : (fun s : ℝ => (Real.exp (κ * (s - 1)) : ℂ) * modeProfile freqAbs κ k s) =
        fun s => k.1 + k.2 * ((s - 1 : ℝ) : ℂ) := by
      ext s
      simp only [modeProfile, h0, ↓reduceIte, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      have : κ * (s - 1) + -κ * (s - 1) = 0 := by ring
      rw [this, Real.exp_zero, Complex.ofReal_one, one_mul]
    change HasDerivAt (fun s : ℝ => (Real.exp (κ * (s - 1)) : ℂ) * modeProfile freqAbs κ k s) k.2 t
    rw [hEq]
    have h1 : HasDerivAt (fun s : ℝ => ((s - 1 : ℝ) : ℂ)) 1 t := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).sub_const 1)
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, id_eq] using h
    simpa only [mul_one] using (h1.const_mul k.2).const_add k.1
  · intro hpos hAbs T hT
    have hκ_bounds := abs_lt.mp hAbs
    have hk2_zero : k.2 = 0 := hAdm.2.2 hpos (by linarith [hκ_bounds.2])
    have hα_pos : 0 < κ + freqAbs := by linarith [hκ_bounds.1]
    have hSub : Set.Ioi T ⊆ halfLine := fun t ht => lt_trans hT ht
    have hAeT : (fun t : ℝ => ‖u t‖ ^ 2) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioi T)]
        (fun t : ℝ => ‖k.1‖ ^ 2 * Real.exp (-2 * (κ + freqAbs) * (t - 1))) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub hu_ae] with t ht
      rw [ht]
      simp only [modeProfile, hpos.ne', hk2_zero, ↓reduceIte, mul_zero, add_zero, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, ← Real.exp_nat_mul]
      rw [mul_comm]
      congr 2
      ring
    rw [integral_congr_ae hAeT]
    exact tail_exp_sq_integral hα_pos T (‖k.1‖ ^ 2)

theorem same_actual_homogeneous_end_graph_has_exact_scalar_mode_branches :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let E := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => E e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let EndR := fun e : Bool => Lp Color 2 (baseVol e);
  let dt := (volume : Measure ℝ);
  let dtTail := dt.restrict timeSet;
  S.GeometryConditions →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let physVol := fun e : Bool => Measure.comap
        (fun q : ↥(region e) => (q.val : P)) (S.measure : Measure P);
      let Input := fun e : Bool => WithLp 2 (Lp Color 2 (physVol e) × Lp Color 2 (physVol e));
      ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
      ∀ (readScalar : ∀ e : Bool, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e)),
        (∀ e u, let xy := WithLp.ofLp (readScalar e u);
          readScalar e ((Complex.I : ℂ) • u) = WithLp.toLp 2 (-xy.2,xy.1)) →
      ∀ (eb : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ),
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        ∃ (U : ∀ e, Input e ≃ₗᵢ[ℝ] Lp V 2 dtTail)
          (zeroExtend : Lp V 2 dtTail →ₗᵢ[ℂ] Lp V 2 dt),
          (∀ e (a : Input e),
            U e (WithLp.toLp 2 (-a.snd,a.fst)) = (Complex.I : ℂ) • U e a) ∧
          (∀ e (a : Input e), ∀ᵐ (t : Time) ∂timeVol, ∀ᵐ (y : E e) ∂baseVol e,
             let xy := WithLp.ofLp (readScalar e ((U e a) t.val));
             xy.1 y = a.fst (cyl e (y,t)) ∧ xy.2 y = a.snd (cyl e (y,t))) ∧
          (∀ (g : Lp V 2 dtTail), (fun t => zeroExtend g t) =ᵐ[dt]
            timeSet.indicator (fun t => g t)) ∧
          let mode := fun (e : Bool) (j : ℕ) (a : Input e) (t : ℝ) =>
            (eb.repr (zeroExtend (U e a) t)) j;
          ∃ pair : ∀ (e : Bool), ℕ → (ℝ → ℂ) → Input e →L[ℝ] ℂ,
            (∀ (e : Bool) (j : ℕ) (η : ℝ → ℂ), MemLp η 2 dt →
              ‖pair e j η‖ ≤ (eLpNorm η 2 dt).toReal ∧
              ∀ a : Input e, Integrable (fun t => mode e j a t * η t) dt ∧
                pair e j η a = ∫ t : ℝ, mode e j a t * η t ∂dt) ∧
            ∀ (e weighted : Bool),
              let κ : ℝ := if weighted && !e then -S.delta false else 0;
              let Test := fun ψ : ℝ → ℝ =>
                ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ timeSet;
              let asC := fun (ψ : ℝ → ℝ) (t : ℝ) => (ψ t : ℂ);
              let rhs := fun (j : ℕ) (ψ : ℝ → ℝ) (t : ℝ) =>
                ((freq e j : ℂ)^2 - (κ : ℂ)^2) * asC ψ t -
                  ((deriv (deriv ψ) t : ℝ) : ℂ) + (2 * (κ : ℂ)) * ((deriv ψ t : ℝ) : ℂ);
              ∃ W : Submodule ℝ (Input e × Input e),
                (W : Set (Input e × Input e)) =
                  {a | ∀ (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
                    (∫ t : ℝ, mode e j a.2 t * asC ψ t ∂dt) =
                      (∫ t : ℝ, mode e j a.1 t * rhs j ψ t ∂dt)} ∧
                IsClosed (W : Set (Input e × Input e)) ∧ CompleteSpace W ∧
                (∀ (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
                  MemLp (asC ψ) 2 dt ∧ MemLp (rhs j ψ) 2 dt ∧
                  ∀ a : Input e × Input e,
                    Integrable (fun t => mode e j a.2 t * asC ψ t) dt ∧
                    Integrable (fun t => mode e j a.1 t * rhs j ψ t) dt) ∧
                (∀ (aN : ℕ → Input e × Input e) (a : Input e × Input e),
                  Tendsto aN atTop (𝓝 a) → (∀ n, aN n ∈ W) → a ∈ W) ∧
                let profile := fun (freqAbs κ : ℝ) (k : ℂ × ℂ) (t : ℝ) =>
    if freqAbs = 0 then (Real.exp (-κ * (t - 1)) : ℂ) * (k.1 + k.2 * ((t - 1 : ℝ) : ℂ))
    else (Real.exp ((-κ - freqAbs) * (t - 1)) : ℂ) * k.1 +
      (Real.exp ((-κ + freqAbs) * (t - 1)) : ℂ) * k.2;
                let admissible := fun (freqAbs κ : ℝ) (k : ℂ × ℂ) =>
    (freqAbs = 0 → κ ≤ 0 → k.1 = 0 ∧ k.2 = 0) ∧
    (0 < freqAbs → 0 ≤ -κ - freqAbs → k.1 = 0) ∧
    (0 < freqAbs → 0 ≤ -κ + freqAbs → k.2 = 0);
                ∀ (a : Input e), (a, 0) ∈ W → ∀ j : ℕ, 0 ≤ freq e j →
                  ∃ k : ℂ × ℂ,
                    mode e j a =ᵐ[dtTail] profile (freq e j) κ k ∧
                    (∀ k₂ : ℂ × ℂ, mode e j a =ᵐ[dtTail] profile (freq e j) κ k₂ → k₂ = k) ∧
                    admissible (freq e j) κ k := by
  intro K disk ν omega S G P timeSet Time E Cyl baseVol timeVol cylVol endMap Color EndR
    dt dtTail hS region readTime hOpen hRegion hTime physVol Input V vNorm vInner vComplete
    readScalar hI eb freq
  let : MeasurableSpace P := borel P
  obtain ⟨cyl, hPoint, hRead, hMeasure, U, zeroExtend, hComplex, hReadValue, hZero,
    pair, hPair, hRest⟩ :=
    OriginalASDEndWeakModesAreClosedInTheirActualPhysicalRead.same_original_physical_end_modes_define_a_closed_weak_normal_graph
      S hS region readTime hOpen hRegion hTime V readScalar hI eb freq
  refine ⟨cyl, hPoint, hRead, hMeasure, U, zeroExtend, hComplex, hReadValue, hZero, pair, hPair, ?_⟩
  intro e weighted κ Test asC rhs
  obtain ⟨W, hWset, hWclosed, hWcomp, hWint, hWlim⟩ := hRest e weighted
  refine ⟨W, hWset, hWclosed, hWcomp, hWint, hWlim, ?_⟩
  intro profile admissible a haW j hfreqj
  let modeVec : V →L[ℝ] ℂ :=
    ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j).comp
      eb.repr.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
  let uFull : Lp ℂ 2 dt := modeVec.compLp (zeroExtend (U e a))
  have hFullAe : (fun t : ℝ => uFull t) =ᵐ[dt] (fun t => (eb.repr (zeroExtend (U e a) t)) j) :=
    modeVec.coeFn_compLp (zeroExtend (U e a))
  have hModeMem : MemLp (fun t : ℝ => (eb.repr (zeroExtend (U e a) t)) j) 2 dtTail :=
    ((Lp.memLp uFull).ae_eq hFullAe).mono_measure Measure.restrict_le_self
  let uLp : Lp ℂ 2 dtTail := hModeMem.toLp _
  have hu_ae : (fun t : ℝ => uLp t) =ᵐ[dtTail] (fun t => (eb.repr (zeroExtend (U e a) t)) j) :=
    hModeMem.coeFn_toLp
  have hModeZero : (fun t : ℝ => (eb.repr (zeroExtend (U e 0) t)) j) =ᵐ[dt] 0 := by
    have h0 : zeroExtend (U e 0) = 0 := by simp [map_zero]
    rw [h0]
    filter_upwards [Lp.coeFn_zero V 2 dt] with t ht
    rw [show (0 : Lp V 2 dt) t = 0 from ht]
    simp
  have hWeakHalf : ∀ ψ : ℝ → ℝ, Test ψ →
      (∫ t : ℝ, uLp t * (((freq e j : ℂ) ^ 2 - (κ : ℂ) ^ 2) * (ψ t : ℂ) -
        ((deriv (deriv ψ) t : ℝ) : ℂ) + (2 * (κ : ℂ)) * ((deriv ψ t : ℝ) : ℂ)) ∂dtTail) = 0 := by
    intro ψ hψ
    have hMemW : (a, (0 : Input e)) ∈ (W : Set (Input e × Input e)) := haW
    rw [hWset] at hMemW
    have hEqW := hMemW j ψ hψ
    have hLHS0 : (∫ t : ℝ, (eb.repr (zeroExtend (U e 0) t)) j * asC ψ t ∂dt) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hModeZero] with t ht
      rw [show (eb.repr (zeroExtend (U e 0) t)) j = 0 from ht]
      simp
    rw [hLHS0] at hEqW
    have hSupportOut : ∀ t ∉ timeSet, rhs j ψ t = 0 := by
      intro t ht
      have h0 : ψ t = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht (hψ.2.2 h))
      have h1 : deriv ψ t = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => ht ((tsupport_deriv_subset (f := ψ)).trans hψ.2.2 h))
      have h2 : deriv (deriv ψ) t = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => ht (((tsupport_deriv_subset (f := deriv ψ)).trans
          (tsupport_deriv_subset (f := ψ))).trans hψ.2.2 h))
      simp [rhs, asC, h0, h1, h2]
    have hRestrict :
        (∫ t : ℝ, (eb.repr (zeroExtend (U e a) t)) j * rhs j ψ t ∂dtTail) =
          ∫ t : ℝ, (eb.repr (zeroExtend (U e a) t)) j * rhs j ψ t ∂dt :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
        rw [hSupportOut t ht, mul_zero]
    have hCongr :
        (∫ t : ℝ, uLp t * rhs j ψ t ∂dtTail) =
          ∫ t : ℝ, (eb.repr (zeroExtend (U e a) t)) j * rhs j ψ t ∂dtTail :=
      integral_congr_ae (hu_ae.mono fun t ht => congrArg (· * rhs j ψ t) ht)
    exact hCongr.trans (hRestrict.trans hEqW.symm)
  obtain ⟨k, hk_ae, hk_uniq, _, hk_adm, _, _⟩ :=
    weak_weighted_scalar_half_line_modes_have_the_exact_L2_branches
      (freq e j) κ hfreqj uLp hWeakHalf
  refine ⟨k, hu_ae.symm.trans hk_ae, fun k₂ hk₂ => hk_uniq k₂ (hu_ae.trans hk₂), hk_adm⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarWeakModeTails
