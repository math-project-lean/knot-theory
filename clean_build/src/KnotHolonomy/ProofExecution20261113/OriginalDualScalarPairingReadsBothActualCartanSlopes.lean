import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetReadsAndExtendsItsActualEndColors
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquarePartitionActsOnTheSameNativeSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarWeakModeTails
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open private constant_open_scalar_jets from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquarePartitionActsOnTheSameNativeSobolevJets

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 560000

/- The codomain of the measure map also reduces to the exact underlying
   open subtype. Keep its measurable structure literally borel P there. -/
local instance (priority := high) originalComplementOpenBorel31
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalDualScalarPairingReadsBothActualCartanSlopes
universe u

private abbrev halfLine : Set ℝ := Ioi 1
private def stepJ (t : ℝ) := Real.smoothTransition (t - 2)
private lemma stepJ_smooth : ContDiff ℝ ∞ stepJ :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

/- The compact enclosure and the primitive construction use the original
   scalar weak-mode argument (37–52 and 524–588). Here only the mass vanishes.
   Keep its actual first moment and subtract a plateau, at smooth order. -/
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

private theorem testWithPlateau (χt : ℝ → ℝ) (hχt_cd : ContDiff ℝ ∞ χt)
    (hχt_supp : HasCompactSupport χt) (hχt_subI : tsupport χt ⊆ halfLine)
    (hχt_m0 : ∫ t, χt t = 0) :
    let c : ℝ := ∫ t : ℝ, t * χt t
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ halfLine ∧
      ∀ t, -deriv (deriv η) t + c * (-deriv (deriv stepJ) t) = χt t := by
  intro c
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
  have hD₂ : deriv Φ₂ = Φ₁ := funext fun t => (hΦ₂_d t).deriv
  have hD₁ : deriv Φ₁ = χt := funext fun t => (hΦ₁_d t).deriv
  have hΦ₂_cd : ContDiff ℝ ∞ Φ₂ := by
    have hΦ₁_cd : ContDiff ℝ ((∞ : ℕ∞ω) + 1) Φ₁ := by
      rw [contDiff_succ_iff_deriv, hD₁]
      exact ⟨fun t => (hΦ₁_d t).differentiableAt, by simp, hχt_cd⟩
    have h : ContDiff ℝ ((∞ : ℕ∞ω) + 1) Φ₂ := by
      rw [contDiff_succ_iff_deriv, hD₂]
      exact ⟨fun t => (hΦ₂_d t).differentiableAt, by simp, by simpa using hΦ₁_cd⟩
    simpa using h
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
  have hΦ₂_ge_b : ∀ t ≥ b, Φ₂ t = -c := by
    intro t ht
    have hsplit : Φ₂ t = (∫ s in a..b, Φ₁ s) + ∫ s in b..t, Φ₁ s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hΦ₁_cont.intervalIntegrable a b) (hΦ₁_cont.intervalIntegrable b t)).symm
    rw [hsplit]
    have hTail : (∫ s in b..t, Φ₁ s) = 0 := by
      rw [intervalIntegral.integral_of_le ht]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => hΦ₁_ge_b s hs.1.le
    have hMain : (∫ s in a..b, Φ₁ s) = -c := by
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
      rw [hEqM1] at hIBP
      dsimp [c]
      linarith
    rw [hMain, hTail, add_zero]

  let η : ℝ → ℝ := fun t => -Φ₂ t - c * stepJ t
  have hη : ContDiff ℝ ∞ η := hΦ₂_cd.neg.sub (contDiff_const.mul stepJ_smooth)
  have hsub : Function.support η ⊆ Icc (min a 2) (max b 3) := by
    intro t ht
    by_contra hn
    apply ht
    simp only [mem_Icc, not_and_or, not_le, lt_min_iff, max_lt_iff] at hn
    rcases hn with h|h
    · simp [η, hΦ₂_le_a t h.1.le, stepJ, Real.smoothTransition.zero_of_nonpos (by linarith [h.2] : t - 2 ≤ 0)]
    · simp [η, hΦ₂_ge_b t h.1.le, stepJ, Real.smoothTransition.one_of_one_le (by linarith [h.2] : 1 ≤ t - 2)]
  refine ⟨η,hη,HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub,
    (closure_minimal hsub isClosed_Icc).trans (fun t ht =>
      lt_of_lt_of_le (lt_min ha1 (by norm_num)) ht.1), ?_⟩
  have hd := stepJ_smooth.differentiable (by simp)
  have hd' := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ ((∞ : ℕ∞ω) + 1) stepJ by simpa using stepJ_smooth)).2.2.differentiable (by simp)
  have hder : deriv η = fun t => -Φ₁ t - c * deriv stepJ t :=
    funext fun t => ((hΦ₂_d t).neg.sub ((hd t).hasDerivAt.const_mul c)).deriv
  intro t
  have ht : deriv (fun t => -Φ₁ t - c * deriv stepJ t) t =
      -χt t - c * deriv (deriv stepJ) t := ((hΦ₁_d t).neg.sub ((hd' t).hasDerivAt.const_mul c)).deriv
  rw [hder, ht]
  ring


private abbrev pairing (m η : ℝ → ℝ) (s : ℝ) : Prop :=
  IntegrableOn (fun t => -deriv (deriv η) t * m t) halfLine volume ∧
    (∫ t in halfLine, -deriv (deriv η) t * m t) = s

private theorem recoverOnSmoothTests (m : ℝ → ℝ) (s : ℝ)
    (hTest : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ halfLine →
      pairing m η 0)
    (hStep : pairing m stepJ s) :
    ∃ a : ℝ, ∀ᵐ t ∂(volume.restrict halfLine), m t = a + s * (t - 1) := by
  have hloc : LocallyIntegrableOn m halfLine volume := by
    intro x hx
    change 1 < x at hx
    let β : ContDiffBump x := ⟨(x - 1)/4, (x - 1)/2, by linarith, by linarith⟩
    let f : ℝ → ℝ := fun t => -t * t / 2
    let η : ℝ → ℝ := fun t => f t * β t
    have hi : tsupport η ⊆ halfLine := by
      refine tsupport_mul_subset_right.trans ?_
      rw [β.tsupport_eq]
      intro t ht
      simp only [Metric.mem_closedBall, Real.dist_eq, abs_le, β] at ht
      change 1 < t
      linarith [ht.1]
    have hη : ContDiff ℝ ∞ η := by
      have hb : ContDiff ℝ ∞ β := β.contDiff
      exact (((contDiff_id.neg.mul contDiff_id).div_const 2).mul hb)
    have he : η =ᶠ[𝓝 x] f := by
      filter_upwards [β.eventuallyEq_one] with t ht
      change f t * β t = f t
      rw [show β t = 1 from ht, mul_one]
    have he2 := he.deriv.deriv
    have d : deriv f = fun t => -t := by
      funext t
      exact (((hasDerivAt_id' t).neg.mul (hasDerivAt_id' t)).div_const 2).deriv.trans (by simp only [Pi.neg_apply]; ring)
    have de : deriv (deriv f) = fun _ => -1 := by
      rw [d]
      exact funext fun t => (hasDerivAt_id' t).neg.deriv
    rw [de] at he2
    obtain ⟨U,hU,ho,hxU⟩ := mem_nhds_iff.mp he2
    refine ⟨halfLine ∩ U, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxU)), ?_⟩
    refine (((hTest η hη β.hasCompactSupport.mul_left hi).1).mono_set inter_subset_left).congr_fun
      ?_ (measurableSet_Ioi.inter ho.measurableSet)
    intro t ht
    have ht' : deriv (deriv η) t = -1 := hU ht.2
    simp [ht']
  let F := fun t => m t - t*s
  have hF : LocallyIntegrableOn F halfLine volume :=
    hloc.sub ((continuous_id.mul continuous_const).continuousOn.locallyIntegrableOn measurableSet_Ioi)
  have hzero (g : ℝ → ℝ) (hd : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
      (hs : tsupport g ⊆ halfLine) (hm : ∫ t, g t = 0) :
      (∫ t, g t * F t) = 0 := by
    let c : ℝ := ∫ t, t * g t
    obtain ⟨η,dη,cη,sη,hη⟩ := testWithPlateau g hd hc hs hm
    obtain ⟨hi,he⟩ := hTest η dη cη sη
    have e : (fun t => g t * m t) =
        fun t => -deriv (deriv η) t * m t + c * (-deriv (deriv stepJ) t * m t) := by
      funext t
      rw [← hη t]
      dsimp only [c]
      ring
    have hi' : IntegrableOn (fun t => g t * m t) halfLine volume := by
      rw [e]
      exact hi.add (hStep.1.const_mul c)
    have hg : (∫ t in halfLine, g t * m t) = c*s := by
      rw [e, integral_add hi (hStep.1.const_mul c), he, integral_const_mul, hStep.2,zero_add]
    have ht : Integrable (fun t => t * g t) volume :=
      (continuous_id.mul hd.continuous).integrable_of_hasCompactSupport hc.mul_left
    have ht' : (∫ t in halfLine, t * g t) = c :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t h =>
        mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun ht => h (hs ht))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := halfLine) (f := fun t => g t * F t)
      (fun t h => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun ht => h (hs ht)) _)]
    have ee : (fun t => g t * F t) = fun t => g t * m t - (t*g t)*s := by
      ext t; dsimp only [F]; ring
    rw [ee, integral_sub hi' (ht.integrableOn.mul_const s), integral_mul_const, ht', hg, sub_self]
  let β : ContDiffBump (5/2 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let ψ := β.normed volume
  have hψ : tsupport ψ ⊆ halfLine := by
    rw [β.tsupport_normed_eq]
    intro t ht
    simp only [Metric.mem_closedBall,Real.dist_eq,abs_le,β] at ht
    change 1 < t
    linarith [ht.1]
  have hint (g : ℝ → ℝ) (hd : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
      (hs : tsupport g ⊆ halfLine) : Integrable (fun t => g t * F t) volume := by
    have ht : IntegrableOn (fun t => g t * F t) (tsupport g) volume :=
      (hF.integrableOn_compact_subset hs hc).continuousOn_mul hd.continuous.continuousOn hc
    refine ((integrable_indicator_iff hc.measurableSet).mpr ht).congr ?_
    filter_upwards with t
    by_cases ht : t ∈ tsupport g
    · simp [Set.indicator_of_mem ht]
    · simp [Set.indicator_of_notMem ht,image_eq_zero_of_notMem_tsupport ht]
  let b := ∫ t, ψ t * F t
  have hfund : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ halfLine →
      (∫ t, g t • (F t - b)) = 0 := by
    intro g hd hc hs
    let r := ∫ t, g t
    have gi := hd.continuous.integrable_of_hasCompactSupport (μ := volume) hc
    have gi' := hint g hd hc hs
    have pi := hint ψ β.contDiff_normed β.hasCompactSupport_normed hψ
    have h := hzero (fun t => g t - r * ψ t) (hd.sub (contDiff_const.mul β.contDiff_normed))
      (hc.sub β.hasCompactSupport_normed.mul_left)
      ((tsupport_sub _ _).trans (union_subset hs (tsupport_mul_subset_right.trans hψ))) (by
        rw [integral_sub gi (β.integrable_normed.const_mul _),integral_const_mul,β.integral_normed]
        simp [r])
    simp only [sub_mul,mul_assoc] at h
    rw [integral_sub gi' (pi.const_mul _), integral_const_mul] at h
    simp only [smul_eq_mul,mul_sub]
    rw [integral_sub gi' (gi.mul_const b),integral_mul_const]
    exact h
  have hh : LocallyIntegrableOn (fun t => F t - b) halfLine volume :=
    hF.sub (continuous_const.continuousOn.locallyIntegrableOn measurableSet_Ioi)
  have ae := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hh hfund
  refine ⟨b+s, (ae_restrict_iff' measurableSet_Ioi).2 ?_⟩
  filter_upwards [ae] with t ht h
  have hz : m t - t * s - b = 0 := ht h
  linarith


private abbrev TimeJ := ↥halfLine
private abbrev tmJ : Measure TimeJ := (volume : Measure ℝ).comap Subtype.val
private def liftJ (w : TimeJ → ℝ) (t : ℝ) : ℝ := if ht : t ∈ halfLine then w ⟨t,ht⟩ else 0

private theorem slicePair {Q B Z Y : Type*}
    [MeasurableSpace Q] [MeasurableSpace B] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (μ : Measure Q) (ν : Measure B) [IsFiniteMeasure ν] (R : Set Q)
    (c : B × TimeJ → Q) (hc : Measurable c) (hin : ∀ z, c z ∈ R)
    (hm : Measure.map c (ν.prod tmJ) = μ.restrict R)
    (r : Q → ℝ) (hr : ∀ z, r (c z) = z.2.val)
    (E0 : Y ≃ₗᵢ[ℝ] Lp Z 2 μ) (j : Q → Z) (φ : Q → ℝ)
    (η : ℝ → ℝ) (y v : Y)
    (hs : ∀ᵐ q ∂μ, (q ∉ R → E0 v q = 0) ∧
        (q ∈ R → E0 v q = (φ q)⁻¹ • (-deriv (deriv η) (r q) • j q))) :
    pairing (liftJ (fun t => ∫ x, inner ℝ ((φ (c (x,t)))⁻¹ • E0 y (c (x,t))) (j (c (x,t))) ∂ν))
      η (inner ℝ y v) := by
  classical
  have hTimeMap : Measure.map (Subtype.val : TimeJ → ℝ) tmJ = volume.restrict halfLine :=
    map_comap_subtype_coe measurableSet_Ioi volume
  letI : SigmaFinite tmJ :=
    SigmaFinite.of_map tmJ measurable_subtype_coe.aemeasurable (by rw [hTimeMap]; infer_instance)
  let f := fun q => inner ℝ (E0 y q) (E0 v q)
  have hi : Integrable f μ := L2.integrable_inner (𝕜 := ℝ) _ _
  have hz : ∀ᵐ q ∂μ, q ∉ R → f q = 0 := by
    filter_upwards [hs] with q h hq
    simp [f,h.1 hq]
  have hi' : Integrable f (Measure.map c (ν.prod tmJ)) := hm.symm ▸
    (show Integrable f (μ.restrict R) from hi.integrableOn)
  have hi'' := (integrable_map_measure hi'.aestronglyMeasurable hc.aemeasurable).mp hi'
  let k := fun z : B × TimeJ => inner ℝ ((φ (c z))⁻¹ • E0 y (c z)) (j (c z))
  let a := fun z : B × TimeJ => -deriv (deriv η) z.2.val * k z
  have he : f ∘ c =ᵐ[ν.prod tmJ] a := by
    have he' : ∀ᵐ q ∂(Measure.map c (ν.prod tmJ)), q ∈ R →
        E0 v q = (φ q)⁻¹ • (-deriv (deriv η) (r q) • j q) := by
      rw [hm]
      exact ae_restrict_of_ae (hs.mono fun _ h => h.2)
    filter_upwards [ae_of_ae_map hc.aemeasurable he'] with z h
    simp only [comp_apply,f,a,k,h (hin z),hr,real_inner_smul_right,real_inner_smul_left]
    ring
  have hiA : Integrable a (ν.prod tmJ) := hi''.congr he
  let m := liftJ (fun t => ∫ x, k (x,t) ∂ν)
  let F := fun t => -deriv (deriv η) t * m t
  have hTime : F ∘ (Subtype.val : TimeJ → ℝ) = fun t => ∫ x, a (x,t) ∂ν := by
    funext t
    simp only [comp_apply,F,m,liftJ,dif_pos t.property,Subtype.coe_eta,a,integral_const_mul]
  refine ⟨(integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr ?_, ?_⟩
  · change Integrable (F ∘ (Subtype.val : TimeJ → ℝ)) tmJ
    rw [hTime]
    exact hiA.integral_prod_right
  · change (∫ t in halfLine, F t) = _
    rw [← integral_subtype_comap measurableSet_Ioi]
    change (∫ t, (F ∘ (Subtype.val : TimeJ → ℝ)) t ∂tmJ) = _
    rw [hTime, ← integral_prod_symm a hiA, ← integral_congr_ae he]
    calc
      _ = ∫ q, f q ∂Measure.map c (ν.prod tmJ) := (integral_map hc.aemeasurable hi'.aestronglyMeasurable).symm
      _ = ∫ q, f q ∂μ := by rw [hm, setIntegral_eq_integral_of_ae_compl_eq_zero hz]
      _ = inner ℝ (E0 y) (E0 v) := (L2.inner_def _ _).symm
      _ = inner ℝ y v := E0.inner_map_map y v

private theorem recoverSlice (w : TimeJ → ℝ) (s : ℝ)
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ halfLine →
      pairing (liftJ w) η 0)
    (hs : pairing (liftJ w) stepJ s) :
    ∃ a : ℝ, ∀ᵐ t ∂tmJ, w t = a + s * (t.val - 1) := by
  obtain ⟨a,ha⟩ := recoverOnSmoothTests (liftJ w) s h hs
  refine ⟨a, ?_⟩
  filter_upwards [(ae_restrict_iff_subtype measurableSet_Ioi).mp ha] with t ht
  simpa only [liftJ, dif_pos t.property, Subtype.coe_eta] using ht


/- Native first and second covariant Leibniz rules, at the given A, not Dref. -/
private theorem parallelTrace :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  ∀ (A : E.NativeConnection) (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (j : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad j →
    (∀ q : P, DA.val (fun p => j p 0) q = 0) →
    ∀ (f : P → ℝ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f) (q : P),
      scalarNativeDeltaCore E J g A DA (fun p => f p • j p) q =
        originalRealScalarLaplacian g f hf q • j q := by
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref b ad A DA j hj hpar f hf q
  let T : ASDAdjoint.CovariantTensor E 0 := fun p => f p • j p
  have hT : CovariantSobolev.SmoothTensor ad T := by
    apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J _).mpr
    intro U hU Y hY p hp
    have hl := ((AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J j).mp hj)
      U hU Y hY p hp
    exact ((hf p).smul_section (hl.contMDiffAt (hU.mem_nhds hp))).contMDiffWithinAt
  let α : ASDAdjoint.Section E := fun p => j p 0
  have ha : ASDAdjoint.SmoothSection E J α :=
    original_smooth_scalar_tensor_has_smooth_native_section E J j hj
  let V := TangentSpace (𝓡 4) (M := P)
  have rule (w : P → ℝ) (hw : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ w)
      (p : P) (v : V p) : DA.val (fun z => w z • α z) p v =
      mvfderiv (𝓡 4) w p v • α p := by
    have leib := DA.val.isCovariantDerivativeOnUniv.leibniz
      ((ha p).mdifferentiableAt (by simp)) ((hw p).mdifferentiableAt (by simp))
    have leib' := congrArg (fun L : V p →L[ℝ] ASDAdjoint.Fiber E p => L v) leib
    change DA.val (fun z => w z • α z) p v =
      (w p • DA.val α p + (mvfderiv (𝓡 4) w p).smulRight (α p)) v at leib'
    rw [show DA.val α p = 0 from hpar p, smul_zero,zero_add] at leib'
    exact leib'
  let R := AdjointHigherCovariantJets.smoothJetTensor E J g A DA T hT 1
  have hR := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A DA T hT 1
  have first (p : P) (v : V p) : R p (fun _ => v) = mvfderiv (𝓡 4) f p v • α p := by
    have hp := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A DA T hT 1 p)
      (fun _ => v)
    refine hp.trans ?_
    exact (actual_scalar_first_jet_is_native_derivative E J g A DA T p (fun _ => v)).trans
      (rule f hf p v)
  have second (x y : V q) :
      CovariantSobolev.jetAt ad g DA.val T 2 q ![x,y] =
        originalRealScalarJet g f hf 2 q ![x,y] • α q := by
    obtain ⟨X,hX,hx⟩ := original_global_smooth_vector_field_with_value q x
    obtain ⟨Y,hY,hy⟩ := original_global_smooth_vector_field_with_value q y
    let w := fun z => mvfderiv (𝓡 4) f z (Y z)
    have hw : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ w :=
      (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ)).comp
        ((hf.contMDiff_tangentMap (m := ∞) (by simp)).comp hY)
    have hwY : (fun z => R z (fun _ => Y z)) = fun z => w z • α z :=
      funext fun z => first z (Y z)
    have hEval := original_native_one_form_derivative_evaluation E J g DA.val
      R hR q X Y (hX.contMDiffAt.mdifferentiableAt (by simp))
      (hY.contMDiffAt.mdifferentiableAt (by simp))
    rw [← hx,← hy, original_real_second_scalar_jet_eq_native_hessian g f hf X Y hX hY]
    have hstep := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value
      E J g A DA T hT (1+1) q) (![X q,Y q] : Fin 2 → V q)
    rw [← hstep, AdjointHigherCovariantJets.smoothJetTensor_succ]
    refine hEval.trans ?_
    change DA.val (fun z => R z (fun _ => Y z)) q (X q) -
      R q (fun _ => CovariantSobolev.leviCivitaFormula g Y X q) = _
    rw [hwY, rule w hw, first, ← sub_smul]
    try rfl
  apply ContinuousMultilinearMap.ext
  intro a
  rw [show a = 0 from Subsingleton.elim _ _]
  let e := CovariantSobolev.tangentFrame (n := 4) q
  let W := (CovariantSobolev.metricGram g q)⁻¹
  change -(∑ i : Fin 4, ∑ k : Fin 4, W i k •
    CovariantSobolev.jetAt ad g DA.val T 2 q ![e i,e k]) =
      originalRealScalarLaplacian g f hf q • α q
  simp only [second,smul_smul,← Finset.sum_smul,← neg_smul]
  let T₂ := originalRealScalarJet g f hf 2 q
  let d := CovariantSobolev.metricFrame g q
  have htr := actual_metric_frame_trace g q T₂.toMultilinearMap
  change (∑ i : Fin 4, T₂ ![d i,d i]) =
    ∑ i : Fin 4, ∑ k : Fin 4, W i k * T₂ ![e i,e k] at htr
  exact congrArg (fun a : ℝ => (-a) • α q) htr.symm


theorem the_original_dual_scalar_reads_both_actual_cartan_slopes :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let Base := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => Base e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
    (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (A : E.NativeConnection) (DA : ASDAdjoint.NativeAdjointConnection E J A) (j : T),
    CovariantSobolev.SmoothTensor ad j → (∀ q : P, ‖coef j q‖ = 1) →
    (∀ q : P, DA.val (fun z => j z 0) q = 0) →
    (∀ (e : Bool) (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ timeSet →
      ∃ f : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f ∧ tsupport f ⊆ R e ∧
        (∀ q ∈ R e, f q = η (height q.val)) ∧
        let v : T := fun p => (φ p)⁻¹ • (f p • j p);
        (∃ Kc : Set (Completion.Ambient disk), IsCompact Kc ∧ ∀ q : P, q.val ∉ Kc → v q = 0) ∧
        CovariantSobolev.SmoothTensor ad v ∧ ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 v) →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ (L : X →L[ℝ] Y) (col : Bool → ℝ →L[ℝ] Y),
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
    (∀ e, ∀ᵐ q : P ∂μ, zeroY (col e 1) q =
      (φ q)⁻¹ • coef (Δ (fun p => χ e p • j p)) q) →
  let dual := fun (y : Y) (p : P) => (φ p)⁻¹ • zeroY y p;
  ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (R e : Set P),
    (∀ e (p : Cyl e), ((cyl e p).val : P).val =
      endMap e (p.1.val,⟨p.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
    (∀ e (p : Cyl e), height (cyl e p).val.val = p.2.val) ∧
    (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) = μ.restrict (R e)) ∧
    let raw := fun (y : Y) (e : Bool) (t : Time) =>
      ∫ x : Base e, inner ℝ (dual y (cyl e (x,t)).val) (coef j (cyl e (x,t)).val) ∂baseVol e;
    ∀ y : Y, y ∈ L.rangeᗮ →
      ∃ a : Bool → ℝ,
        (∀ e, ∀ᵐ t ∂timeVol, raw y e t = a e + inner ℝ y (col e 1) * (t.val - 1)) ∧
        ((∀ e, inner ℝ y (col e 1) = 0) → ∀ e, ∀ᵐ t ∂timeVol, raw y e t = a e) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref b ad hG Adj Tan AdjMap TanMap hAdj hTan μ Z
  intro timeSet Time Base Cyl baseVol timeVol cylVol endMap height domain R χ T coef φ Core coreJet Native Jet
  intro hWeight X Y hX hY zeroY A DA j hj hj1 hpar htest Δ L col hL hcol dual
  letI : BorelSpace P := ⟨rfl⟩

  obtain ⟨U,r,p₀,hU,hd,ho,hreg,ht,hm,hr,hp,cyl,hc,htc,hvol,hbox,Kb,hKb,hband⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hG
  have hUR : U = R := funext hU
  subst U
  refine ⟨cyl,hc, fun e z => (ht e _).symm.trans (htc e z), hvol, ?_⟩
  intro raw y hy
  have hfinite (e : Bool) : IsFiniteMeasure (baseVol e) := by
    have hb := hband e 0
    have eq := hbox e 3 4 (by norm_num) (by norm_num)
    norm_num [Real.volume_Icc] at hb eq
    exact ⟨lt_of_le_of_lt (eq ▸ hb) hKb⟩
  obtain ⟨Λ,_,hΛ,hcut,_⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column S hG R r ho hd hreg hr
  have hχ (e : Bool) : χ e = fun p => Λ e 2 p.val := by
    funext p
    by_cases h : p ∈ R e
    · obtain ⟨z,hz,ha,rfl⟩ := (hreg e p).1 h
      have ez := (ht e _).symm.trans (hr e z hz ha)
      simp only [χ,if_pos h]
      rw [show height (ASDGeometry.endPoint G e z hz).val = z.2.val from ez]
      exact ((hΛ e 2 (by norm_num)).2.1 z).symm
    · simp only [χ, if_neg h]
      exact (image_eq_zero_of_notMem_tsupport (fun ht' => h ((hcut e 2 (by norm_num)).2.1 ht'))).symm
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hE⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetReadsAndExtendsItsActualEndColors.the_same_original_order_zero_target_has_exact_physical_end_color_restriction_and_return S hG hAdj hTan R ho hreg
  obtain ⟨E0,hE0,_⟩ := hE Y hY
  have hCore :=
    KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value S hG hAdj hTan
  have pos :=
    (KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets S hG (fun _ => True) hWeight).2.2.1
  have hmeasure (e : Bool) : Measurable (fun z : Cyl e => (cyl e z).val) :=
    continuous_subtype_val.measurable.comp (cyl e).continuous.measurable
  have hpairs (e : Bool) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (f : P → ℝ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f)
      (hs : tsupport f ⊆ R e)
      (hv : ∀ q ∈ R e, f q = η (height q.val))
      (v : Y) (he : ∀ᵐ q : P ∂μ,
        zeroY v q = (φ q)⁻¹ • coef (Δ (fun p => f p • j p)) q) :
      pairing (liftJ (raw y e)) η (inner ℝ y v) := by
    letI : IsFiniteMeasure (baseVol e) := hfinite e
    have hed (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ range (Completion.surfaceMap disk)) (ha : 1 < z.2.val) :
        f (ASDGeometry.endPoint G e z hz) = η z.2.val := by
      exact (hv _ ((hreg e _).2 ⟨z,hz,ha,rfl⟩)).trans
        (congrArg η ((ht e _).symm.trans (hr e z hz ha)))
    have off (q : P) (h : q ∉ R e) : originalRealScalarLaplacian g f hf q = 0 := by
      let V := (tsupport f)ᶜ
      have hV : IsOpen V := (isClosed_tsupport f).isOpen_compl
      have hoV : EqOn f (fun _ => 0) V := fun _ hm => image_eq_zero_of_notMem_tsupport hm
      have hq : q ∈ V := fun hk => h (hs hk)
      have h0 := fun x z => (constant_open_scalar_jets g f hf V hV 0 hoV q hq x z).2
      simp [originalRealScalarLaplacian, h0]
    have onR (q : P) (h : q ∈ R e) :
        originalRealScalarLaplacian g f hf q = -deriv (deriv η) (r e q) := by
      obtain ⟨z,hz,ha,rfl⟩ := (hreg e q).1 h
      rw [hr e z hz ha]
      exact (KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian.actual_end_time_profile_has_its_native_product_hessian_and_negative_trace
        S hG e (R e) (ho e) (hreg e) f hf η hη hed z hz ha).2
    have hread : ∀ᵐ q : P ∂μ, (q ∉ R e → E0 v q = 0) ∧
        (q ∈ R e → E0 v q = (φ q)⁻¹ • (-deriv (deriv η) (r e q) • coef j q)) := by
      filter_upwards [he] with q hq
      have hm : coef (Δ (fun p => f p • j p)) q =
          originalRealScalarLaplacian g f hf q • coef j q := by
        let B := CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b
        change B (scalarNativeDeltaCore E J g A DA (fun p => f p • j p) q) = _ • B (j q)
        rw [parallelTrace S A DA j hj hpar f hf q, map_smul]
      rw [hE0 v]
      change (q ∉ R e → zeroY v q = 0) ∧ (q ∈ R e → zeroY v q = _)
      rw [hq, hm]
      exact ⟨fun h => by rw [off q h, zero_smul, smul_zero], fun h => by rw [onR q h]⟩
    have hh := slicePair μ (baseVol e) (R e) (fun z : Cyl e => (cyl e z).val)
      (hmeasure e) (fun z => (cyl e z).property) (hvol e) (r e) (htc e)
      E0 (coef j) φ η y v hread
    rw [hE0 y] at hh
    exact hh
  have hcPair (e : Bool) : pairing (liftJ (raw y e)) stepJ (inner ℝ y (col e 1)) := by
    refine hpairs e stepJ stepJ_smooth (χ e) ?_ ?_ ?_ (col e 1) (hcol e)
    · rw [hχ e]; exact (hcut e 2 (by norm_num)).1
    · rw [hχ e]; exact (hcut e 2 (by norm_num)).2.1
    · intro q hq
      simp [χ, hq, stepJ]
  have htPair (e : Bool) (η : ℝ → ℝ) (hdη : ContDiff ℝ ∞ η)
      (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ halfLine) :
      pairing (liftJ (raw y e)) η 0 := by
    obtain ⟨f,hf,hs,hv,⟨Kc,hK,hm⟩,hS,hO⟩ := htest e η hdη hcη hsη
    let w : T := fun p => (φ p)⁻¹ • (f p • j p)
    obtain ⟨a,ha⟩ := hCore w Kc hK hm hS hO
    have hmem : coreJet a ∈ (X : Set (Jet 2)) := by
      rw [hX]
      exact subset_closure (mem_range_self a)
    let x : X := ⟨coreJet a,hmem⟩
    have hw : (fun p => φ p • a.val.val p) = (fun p => f p • j p) := by
      funext p
      rw [ha]
      exact smul_inv_smul₀ (pos p).1.ne' (f p • j p)
    have hl := hL a x rfl
    rw [hw] at hl
    have ho' : inner ℝ y (L x) = 0 := (L.range.mem_orthogonal' y).mp hy _ ⟨x,rfl⟩
    exact ho' ▸ hpairs e η hdη f hf hs hv (L x) hl
  choose a ha using fun e => recoverSlice (raw y e) (inner ℝ y (col e 1)) (htPair e) (hcPair e)
  refine ⟨a,ha,?_⟩
  intro h e
  simpa only [h e,zero_mul,add_zero] using ha e

end KnotHolonomy.ProofExecution20261113.OriginalDualScalarPairingReadsBothActualCartanSlopes
