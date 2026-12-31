import KnotHolonomy.ProofExecution20261113.OriginalCoulombForcingAtomsCarryTheirActualL2Jets
import KnotHolonomy.ProofExecution20261113.OriginalCoulombForcingHasItsActualTwoWeakDerivatives

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators Pointwise

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets

open OriginalCoulombForcingHasItsActualTwoWeakDerivatives
  (E4 C4 Op firstDuhamel secondDuhamel firstWeakJet weakFirstOrder actualFirstOrder)
open OriginalCoulombForcingAtomsCarryTheirActualL2Jets
  (Generator Propagator basis gen1 gen2 hol1 hol2 loopRows unitaryRows atom cut1 cut2 atom1 atom2)

abbrev L := Lp C4 2 (volume : Measure E4)
abbrev D1 := Fin 4 → ℝ → E4 → Op
abbrev D2 := Fin 4 → Fin 4 → ℝ → E4 → Op

def timeVolume : Measure ℝ := (volume : Measure ℝ).restrict (Icc 0 1)

def jointVolume (K : Set E4) : Measure (ℝ × E4) :=
  timeVolume.prod ((volume : Measure E4).restrict K)

def cutNorm (K : Set E4) {F : Type} [NormedAddCommGroup F] (p : ℝ≥0∞) (f : E4 → F) :
    ℝ≥0∞ := eLpNorm f p ((volume : Measure E4).restrict K)

def jointNorm (K : Set E4) {F : Type} [NormedAddCommGroup F] (p : ℝ≥0∞)
    (f : ℝ → E4 → F) : ℝ≥0∞ :=
  eLpNorm (fun q : ℝ × E4 => f q.1 q.2) p (jointVolume K)

def forwardRows (K : Set E4) (A : Generator) (U : Propagator) : Prop :=
  (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, U s s x = ContinuousLinearMap.id ℂ C4) ∧
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc s 1, ∀ x ∈ K,
    HasDerivAt (fun r => U r s x) ((A t x).comp (U t s x)) t

def backwardRows (K : Set E4) (A : Generator) (U : Propagator) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, U t t x = ContinuousLinearMap.id ℂ C4) ∧
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 t, ∀ x ∈ K,
    HasDerivAt (fun r => U t r x) (-((U t s x).comp (A s x))) s

def flowBound (K : Set E4) (U V : Propagator) (a : NNReal) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 t, ∀ x ∈ K, ‖U t s x - V t s x‖ ≤ a

def continuousFlow (K : Set E4) (U : Propagator) : Prop :=
  ContinuousOn (fun q : (ℝ × ℝ) × E4 => U q.1.1 q.1.2 q.2)
    {q | q.1.1 ∈ Icc 0 1 ∧ q.1.2 ∈ Icc 0 q.1.1 ∧ q.2 ∈ K}

def unitaryOn (K : Set E4) (U : Propagator) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 t, ∀ x ∈ K,
    ‖U t s x‖ ≤ 1 ∧ ‖U s 0 x‖ ≤ 1

def compactCutRows (K : Set E4) (χ : E4 → ℝ) (m : NNReal) : Prop :=
  ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ K ∧
  ∀ x ∈ K, |χ x| ≤ m ∧ (∀ i, |cut1 χ i x| ≤ m) ∧
    ∀ i j, |cut2 χ i j x| ≤ m

def cutFirstRow (χ : E4 → ℝ) (U : Propagator) (D : D1) (a : C4) (i : Fin 4) (x : E4) :
    C4 := cut1 χ i x • U 1 0 x a + χ x • firstDuhamel U D i 1 x a

def cutSecondRow (χ : E4 → ℝ) (U : Propagator) (D : D1) (H : D2) (a : C4)
    (i j : Fin 4) (x : E4) : C4 :=
  cut2 χ i j x • U 1 0 x a + cut1 χ i x • firstDuhamel U D j 1 x a +
    cut1 χ j x • firstDuhamel U D i 1 x a + χ x • secondDuhamel U D H i j 1 x a

def sameCutApproximation (K : Set E4) (A : ℕ → Generator) (U : ℕ → Propagator)
    (V : Propagator) (D : D1) (H : D2) (δ : ℕ → NNReal) : Prop :=
  continuousFlow K V ∧ unitaryOn K V ∧
  (∀ n, continuousFlow K (U n) ∧ loopRows (A n) (U n) ∧ unitaryRows (U n) ∧
    flowBound K (U n) V (δ n)) ∧
  Tendsto δ atTop (nhds 0) ∧
  (∀ i, MemLp (fun q : ℝ × E4 => D i q.1 q.2) 4 (jointVolume K) ∧
    Tendsto (fun n => jointNorm K 4 (fun t x => gen1 (A n) i t x - D i t x)) atTop (nhds 0)) ∧
  ∀ i j, MemLp (fun q : ℝ × E4 => H i j q.1 q.2) 2 (jointVolume K) ∧
    Tendsto (fun n => jointNorm K 2 (fun t x => gen2 (A n) i j t x - H i j t x)) atTop (nhds 0)

def sameAtomJets (K : Set E4) (χ : E4 → ℝ) (V : Propagator) (D : D1) (H : D2) (a : C4)
    (v : L) (G : Fin 4 → L) (Q : Fin 4 → Fin 4 → L) : Prop :=
  (fun x : E4 => v x) =ᵐ[volume] atom χ V a ∧
  (∀ i, (fun x : E4 => G i x) =ᵐ[volume] cutFirstRow χ V D a i ∧
    firstWeakJet v (G i) i ∧ ∀ᵐ x ∂volume, x ∉ K → G i x = 0) ∧
  ∀ i j, (fun x : E4 => Q i j x) =ᵐ[volume] cutSecondRow χ V D H a i j ∧
    firstWeakJet (G i) (Q i j) j ∧ ∀ᵐ x ∂volume, x ∉ K → Q i j x = 0

def sameAtomBound (K : Set E4) (a : C4) (m d h : NNReal) : ℝ :=
  let s := ((volume : Measure E4) K).toReal
  ‖a‖ * m * (Real.sqrt s + 2 * Real.sqrt (Real.sqrt s) * d + h + 2 * d ^ 2)

/-! Real-bilinear operator composition and basic measure infrastructure. -/

private theorem comp_isBoundedBilinearMap :
    IsBoundedBilinearMap ℝ (fun p : Op × Op => p.1.comp p.2) :=
  { add_left := fun A₁ A₂ B => ContinuousLinearMap.add_comp A₁ A₂ B
    smul_left := fun r A B => by ext v; simp [ContinuousLinearMap.comp_apply]
    add_right := fun A B₁ B₂ => ContinuousLinearMap.comp_add A B₁ B₂
    smul_right := fun r A B => by ext v; simp [ContinuousLinearMap.comp_apply]
    bound := ⟨1, zero_lt_one, fun A B => by
      simpa only [one_mul] using ContinuousLinearMap.opNorm_comp_le A B⟩ }

private theorem compRL_hasDerivAt {f g : ℝ → Op} {f' g' : Op} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun r => (f r).comp (g r)) ((f s).comp g' + f'.comp (g s)) s := by
  have h := (comp_isBoundedBilinearMap.hasFDerivAt (f s, g s)).comp_hasDerivAt s
    (hf.prodMk hg)
  simpa only [Function.comp_def, IsBoundedBilinearMap.deriv_apply] using h

private theorem comp_aesm {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f g : α → Op} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x => (f x).comp (g x)) μ :=
  comp_isBoundedBilinearMap.continuous.comp_aestronglyMeasurable (hf.prodMk hg)

private instance timeVolume_isProb : IsProbabilityMeasure timeVolume :=
  ⟨by simp [timeVolume, Real.volume_Icc]⟩

private theorem restrict_isFinite {K : Set E4} (hK : IsCompact K) :
    IsFiniteMeasure ((volume : Measure E4).restrict K) :=
  ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩

private theorem jointVolume_isFinite {K : Set E4} (hK : IsCompact K) :
    IsFiniteMeasure (jointVolume K) := by
  have : IsFiniteMeasure ((volume : Measure E4).restrict K) := restrict_isFinite hK
  change IsFiniteMeasure (timeVolume.prod ((volume : Measure E4).restrict K))
  infer_instance

private theorem jointVolume_eq_restrict (K : Set E4) :
    jointVolume K = ((volume : Measure ℝ).prod (volume : Measure E4)).restrict (Icc 0 1 ×ˢ K) :=
  Measure.prod_restrict (Icc 0 1) K

private theorem jointVolume_ae_mem {K : Set E4} (hK : IsCompact K) :
    ∀ᵐ q ∂(jointVolume K), q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ K := by
  rw [jointVolume_eq_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod hK.measurableSet)

private theorem measurePreserving_snd_prob {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [SFinite ν] :
    MeasurePreserving Prod.snd (μ.prod ν) ν := by
  refine ⟨measurable_snd, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_snd hs, Measure.prod_apply (measurable_snd hs)]
  have hPre : ∀ x : α, Prod.mk x ⁻¹' (Prod.snd ⁻¹' s) = s := fun _ => rfl
  simp only [hPre, lintegral_const, measure_univ, mul_one]

private theorem measurePreserving_joint_proj {K : Set E4} (hK : IsCompact K) :
    MeasurePreserving (fun p : (ℝ × E4) × ℝ => (p.2, p.1.2))
      ((jointVolume K).prod timeVolume) (jointVolume K) := by
  have : IsFiniteMeasure ((volume : Measure E4).restrict K) := restrict_isFinite hK
  have : IsFiniteMeasure (jointVolume K) := jointVolume_isFinite hK
  have hSnd : MeasurePreserving Prod.snd (jointVolume K) ((volume : Measure E4).restrict K) :=
    measurePreserving_snd_prob timeVolume ((volume : Measure E4).restrict K)
  have hMap : MeasurePreserving (Prod.map Prod.snd id)
      ((jointVolume K).prod timeVolume) (((volume : Measure E4).restrict K).prod timeVolume) :=
    hSnd.prod (MeasurePreserving.id timeVolume)
  exact Measure.measurePreserving_swap.comp hMap

private theorem p_props {p : ℝ≥0∞} (hp : p = 2 ∨ p = 4) :
    p ≠ 0 ∧ p ≠ ⊤ ∧ 1 ≤ p ∧ 0 < p.toReal := by
  rcases hp with rfl | rfl
  · refine ⟨by simp, by simp, by norm_num, by simp⟩
  · refine ⟨by simp, by simp, by norm_num, by simp⟩

private theorem one_le_two_enn : (1 : ℝ≥0∞) ≤ 2 := by norm_num

private theorem one_le_four_enn : (1 : ℝ≥0∞) ≤ 4 := by norm_num

private theorem jointNorm_add_le {K : Set E4} {E : Type} [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (f g : ℝ → E4 → E) :
    jointNorm K p (fun s x => f s x + g s x) ≤ jointNorm K p f + jointNorm K p g :=
  eLpNorm_add_le (f := fun q : ℝ × E4 => f q.1 q.2) (g := fun q : ℝ × E4 => g q.1 q.2) hp

/-! Theorem 1: Unitary flow generator difference bound via mean value inequality. -/

theorem the_same_unitary_flows_have_their_generator_difference_bound :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4)
    (A B : OriginalCoulombForcingAtomsCarryTheirActualL2Jets.Generator)
    (U V : OriginalCoulombForcingAtomsCarryTheirActualL2Jets.Propagator) (a : NNReal),
    backwardRows K A U → forwardRows K B V → unitaryOn K U → unitaryOn K V →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ‖A t x - B t x‖ ≤ a) →
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 t, ∀ x ∈ K,
      ‖U t s x - V t s x‖ ≤ (t - s) * (a : ℝ) := by
  intro K A B U V a hBwd hFwd hUniU hUniV hDiff t ht s hs x hx
  let f : ℝ → Op := fun r => (U t r x).comp (V r s x)
  let f' : ℝ → Op := fun r => (U t r x).comp ((B r x - A r x).comp (V r s x))
  have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
  have hDeriv : ∀ r ∈ Icc s t, HasDerivWithinAt f (f' r) (Icc s t) r := by
    intro r hr
    have hr0t : r ∈ Icc 0 t := ⟨hs.1.trans hr.1, hr.2⟩
    have hr1 : r ∈ Icc s 1 := ⟨hr.1, hr.2.trans ht.2⟩
    have hU := hBwd.2 t ht r hr0t x hx
    have hV := hFwd.2 s hs1 r hr1 x hx
    have hProd := compRL_hasDerivAt hU hV
    have hEq :
        (U t r x).comp ((B r x).comp (V r s x)) + (-((U t r x).comp (A r x))).comp (V r s x) =
          f' r := by
      ext v
      simp only [f', add_apply, neg_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
      exact (sub_eq_add_neg _ _).symm
    rw [hEq] at hProd
    exact hProd.hasDerivWithinAt
  have hBound : ∀ r ∈ Icc s t, ‖f' r‖ ≤ (a : ℝ) := by
    intro r hr
    have hr0t : r ∈ Icc 0 t := ⟨hs.1.trans hr.1, hr.2⟩
    have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
    have hUr : ‖U t r x‖ ≤ 1 := (hUniU t ht r hr0t x hx).1
    have hVr : ‖V r s x‖ ≤ 1 := (hUniV r hr01 s ⟨hs.1, hr.1⟩ x hx).1
    have hAB : ‖B r x - A r x‖ ≤ a := by
      rw [norm_sub_rev]
      exact hDiff r hr01 x hx
    calc
      ‖f' r‖ ≤ ‖U t r x‖ * ‖(B r x - A r x).comp (V r s x)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖(B r x - A r x).comp (V r s x)‖ :=
        mul_le_mul_of_nonneg_right hUr (norm_nonneg _)
      _ = ‖(B r x - A r x).comp (V r s x)‖ := one_mul _
      _ ≤ ‖B r x - A r x‖ * ‖V r s x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (a : ℝ) * 1 := mul_le_mul hAB hVr (norm_nonneg _) (NNReal.coe_nonneg a)
      _ = (a : ℝ) := mul_one _
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hDeriv hBound (convex_Icc s t) (left_mem_Icc.2 hs.2) (right_mem_Icc.2 hs.2)
  have hft : f t = V t s x := by
    change (U t t x).comp (V t s x) = V t s x
    rw [hBwd.1 t ht x hx, ContinuousLinearMap.id_comp]
  have hfs : f s = U t s x := by
    change (U t s x).comp (V s s x) = U t s x
    rw [hFwd.1 s hs1 x hx, ContinuousLinearMap.comp_id]
  rw [hft, hfs, norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs.2), mul_comm] at hMVT
  exact hMVT

/-! Measurability of time integrals and Theorem 2: Time averages contract Lp norms. -/

private theorem aesm_time_integral_slice {K : Set E4}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ × E4 → E} (hG : AEStronglyMeasurable G (jointVolume K))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    AEStronglyMeasurable (fun x : E4 => ∫ s in Icc (0 : ℝ) t, G (s, x))
      ((volume : Measure E4).restrict K) := by
  let G' : ℝ × E4 → E := (Icc (0 : ℝ) t ×ˢ (Set.univ : Set E4)).indicator G
  have hG' : AEStronglyMeasurable G' (jointVolume K) :=
    hG.indicator (measurableSet_Icc.prod MeasurableSet.univ)
  have hSwap : AEStronglyMeasurable (fun p : E4 × ℝ => G' (p.2, p.1))
      (((volume : Measure E4).restrict K).prod timeVolume) :=
    hG'.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  have hInt := hSwap.integral_prod_right'
  refine hInt.congr (Eventually.of_forall fun x => ?_)
  have hInd : (fun s : ℝ => G' (s, x)) = (Icc (0 : ℝ) t).indicator (fun s => G (s, x)) := by
    funext s
    by_cases hs : s ∈ Icc (0 : ℝ) t
    · simp [G', hs]
    · simp [G', hs]
  change (∫ s : ℝ, G' (s, x) ∂timeVolume) = ∫ s in Icc (0 : ℝ) t, G (s, x)
  rw [hInd, timeVolume, setIntegral_indicator measurableSet_Icc,
    inter_eq_right.2 (Icc_subset_Icc_right ht.2)]

private theorem aesm_time_integral_joint_from_prod {K : Set E4} (hK : IsCompact K)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : (ℝ × E4) × ℝ → E}
    (hΦ : AEStronglyMeasurable Φ ((jointVolume K).prod timeVolume)) :
    AEStronglyMeasurable (fun q : ℝ × E4 => ∫ s in Icc (0 : ℝ) q.1, Φ (q, s))
      (jointVolume K) := by
  have : IsFiniteMeasure ((volume : Measure E4).restrict K) := restrict_isFinite hK
  have : IsFiniteMeasure (jointVolume K) := jointVolume_isFinite hK
  let S : Set ((ℝ × E4) × ℝ) := {p | p.2 ≤ p.1.1}
  have hS : MeasurableSet S :=
    (isClosed_le continuous_snd (continuous_fst.comp continuous_fst)).measurableSet
  have hΦ' : AEStronglyMeasurable (S.indicator Φ) ((jointVolume K).prod timeVolume) :=
    hΦ.indicator hS
  have hInt := hΦ'.integral_prod_right'
  refine hInt.congr ?_
  filter_upwards [jointVolume_ae_mem hK] with q hq
  have hInd : (fun s : ℝ => S.indicator Φ (q, s)) = (Iic q.1).indicator (fun s => Φ (q, s)) := by
    funext s
    by_cases hs : s ≤ q.1
    · simp [S, hs]
    · simp [S, hs]
  change (∫ s : ℝ, S.indicator Φ (q, s) ∂timeVolume) = ∫ s in Icc (0 : ℝ) q.1, Φ (q, s)
  rw [hInd, timeVolume, setIntegral_indicator measurableSet_Iic]
  have hInter : Icc (0 : ℝ) 1 ∩ Iic q.1 = Icc (0 : ℝ) q.1 := by
    ext s
    simp only [mem_inter_iff, mem_Icc, mem_Iic]
    constructor
    · rintro ⟨⟨h0, _⟩, hsq⟩; exact ⟨h0, hsq⟩
    · rintro ⟨h0, hsq⟩; exact ⟨⟨h0, hsq.trans hq.1.2⟩, hsq⟩
  rw [hInter]

private theorem lintegral_rpow_le_of_prob {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} {p : ℝ≥0∞}
    (hp : p = 2 ∨ p = 4) (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ‖f x‖ₑ ∂μ) ^ p.toReal ≤ ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  obtain ⟨hp0, hptop, hp1, hpPos⟩ := p_props hp
  have hExp : eLpNorm f 1 μ ≤ eLpNorm f p μ := eLpNorm_le_eLpNorm_of_exponent_le hp1
  rw [eLpNorm_eq_eLpNorm' one_ne_zero ENNReal.one_ne_top hf,
    eLpNorm_eq_eLpNorm' hp0 hptop hf,
    eLpNorm'_eq_lintegral_enorm, eLpNorm'_eq_lintegral_enorm] at hExp
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one] at hExp
  have hPow := ENNReal.rpow_le_rpow hExp hpPos.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hpPos.ne', ENNReal.rpow_one] at hPow
  exact hPow

theorem the_actual_time_averages_contract_the_physical_lp_norms :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4)
    (F : ℝ → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → ℝ) (p : ℝ≥0∞),
    IsCompact K → (p = 2 ∨ p = 4) →
    MemLp (fun q : ℝ × OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 => F q.1 q.2) p (jointVolume K) →
    let T := fun (t : ℝ) (x : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4) => ∫ s in Icc (0 : ℝ) t, ‖F s x‖
    (∀ t ∈ Icc (0 : ℝ) 1, cutNorm K p (T t) ≤ jointNorm K p F) ∧
    jointNorm K p T ≤ jointNorm K p F := by
  intro K F p hK hp hF T
  have : IsFiniteMeasure ((volume : Measure E4).restrict K) := restrict_isFinite hK
  have : IsFiniteMeasure (jointVolume K) := jointVolume_isFinite hK
  obtain ⟨hp0, hptop, hp1, hpPos⟩ := p_props hp
  have hFInt : Integrable (fun q : ℝ × E4 => F q.1 q.2) (jointVolume K) := hF.integrable hp1
  have hSliceInt : ∀ᵐ x ∂((volume : Measure E4).restrict K), Integrable (fun s : ℝ => F s x) timeVolume :=
    hFInt.prod_left_ae
  have hSliceBound : ∀ᵐ x ∂((volume : Measure E4).restrict K),
      ∀ t ∈ Icc (0 : ℝ) 1, ‖T t x‖ₑ ^ p.toReal ≤ ∫⁻ s, ‖F s x‖ₑ ^ p.toReal ∂timeVolume := by
    filter_upwards [hSliceInt] with x hxInt t ht
    have hNonneg : 0 ≤ T t x := integral_nonneg fun _ => norm_nonneg _
    have hMono : T t x ≤ ∫ s in Icc (0 : ℝ) 1, ‖F s x‖ :=
      setIntegral_mono_set hxInt.norm (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall (Icc_subset_Icc_right ht.2))
    have hEnorm : ‖T t x‖ₑ ≤ ∫⁻ s, ‖F s x‖ₑ ∂timeVolume := by
      rw [Real.enorm_eq_ofReal hNonneg, ← ofReal_integral_norm_eq_lintegral_enorm hxInt]
      exact ENNReal.ofReal_le_ofReal hMono
    exact (ENNReal.rpow_le_rpow hEnorm hpPos.le).trans
      (lintegral_rpow_le_of_prob timeVolume hp hxInt.aestronglyMeasurable)
  have hAEM : AEMeasurable (fun q : ℝ × E4 => ‖F q.1 q.2‖ₑ ^ p.toReal) (jointVolume K) :=
    hF.aestronglyMeasurable.enorm.pow_const p.toReal
  have hProdSymm :
      (∫⁻ x, (∫⁻ s, ‖F s x‖ₑ ^ p.toReal ∂timeVolume) ∂((volume : Measure E4).restrict K)) =
        ∫⁻ q, ‖F q.1 q.2‖ₑ ^ p.toReal ∂(jointVolume K) :=
    (lintegral_prod_symm _ hAEM).symm
  have hT_aesm_slice : ∀ t ∈ Icc (0 : ℝ) 1,
      AEStronglyMeasurable (T t) ((volume : Measure E4).restrict K) := fun t ht =>
    aesm_time_integral_slice hF.aestronglyMeasurable.norm ht
  have hT_aesm_joint : AEStronglyMeasurable (fun q : ℝ × E4 => T q.1 q.2) (jointVolume K) := by
    have hProj := (measurePreserving_joint_proj hK).quasiMeasurePreserving
    have hΦ : AEStronglyMeasurable (fun p : (ℝ × E4) × ℝ => ‖F p.2 p.1.2‖)
        ((jointVolume K).prod timeVolume) :=
      hF.aestronglyMeasurable.norm.comp_quasiMeasurePreserving hProj
    exact aesm_time_integral_joint_from_prod hK hΦ
  constructor
  · intro t ht
    rw [cutNorm, jointNorm, eLpNorm_eq_eLpNorm' hp0 hptop (hT_aesm_slice t ht),
      eLpNorm_eq_eLpNorm' hp0 hptop hF.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_enorm, eLpNorm'_eq_lintegral_enorm]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc
      ∫⁻ x, ‖T t x‖ₑ ^ p.toReal ∂((volume : Measure E4).restrict K)
          ≤ ∫⁻ x, (∫⁻ s, ‖F s x‖ₑ ^ p.toReal ∂timeVolume) ∂((volume : Measure E4).restrict K) :=
            lintegral_mono_ae (hSliceBound.mono fun x hx => hx t ht)
      _ = ∫⁻ q, ‖F q.1 q.2‖ₑ ^ p.toReal ∂(jointVolume K) := hProdSymm
  · rw [jointNorm, jointNorm, eLpNorm_eq_eLpNorm' hp0 hptop hT_aesm_joint,
      eLpNorm_eq_eLpNorm' hp0 hptop hF.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_enorm, eLpNorm'_eq_lintegral_enorm]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have hJointBound : ∀ᵐ q ∂(jointVolume K),
        ‖T q.1 q.2‖ₑ ^ p.toReal ≤ ∫⁻ s, ‖F s q.2‖ₑ ^ p.toReal ∂timeVolume := by
      have hSnd : ∀ᵐ q ∂(jointVolume K),
          ∀ t ∈ Icc (0 : ℝ) 1, ‖T t q.2‖ₑ ^ p.toReal ≤ ∫⁻ s, ‖F s q.2‖ₑ ^ p.toReal ∂timeVolume :=
        (measurePreserving_snd_prob timeVolume ((volume : Measure E4).restrict K)).quasiMeasurePreserving.ae
          hSliceBound
      filter_upwards [jointVolume_ae_mem hK, hSnd] with q hq hqB
      exact hqB q.1 hq.1
    have hSwapAEM : AEMeasurable (fun z : E4 × ℝ => ‖F z.2 z.1‖ₑ ^ p.toReal)
        (((volume : Measure E4).restrict K).prod timeVolume) :=
      hAEM.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
    have hInnerAEM : AEMeasurable (fun x : E4 => ∫⁻ s, ‖F s x‖ₑ ^ p.toReal ∂timeVolume)
        ((volume : Measure E4).restrict K) := hSwapAEM.lintegral_prod_right'
    have hConstAEM : AEMeasurable (fun q : ℝ × E4 => ∫⁻ s, ‖F s q.2‖ₑ ^ p.toReal ∂timeVolume)
        (jointVolume K) :=
      hInnerAEM.comp_quasiMeasurePreserving
        (measurePreserving_snd_prob timeVolume ((volume : Measure E4).restrict K)).quasiMeasurePreserving
    calc
      ∫⁻ q, ‖T q.1 q.2‖ₑ ^ p.toReal ∂(jointVolume K)
          ≤ ∫⁻ q, (∫⁻ s, ‖F s q.2‖ₑ ^ p.toReal ∂timeVolume) ∂(jointVolume K) :=
            lintegral_mono_ae hJointBound
      _ = ∫⁻ _, (∫⁻ x, (∫⁻ s, ‖F s x‖ₑ ^ p.toReal ∂timeVolume) ∂((volume : Measure E4).restrict K)) ∂timeVolume :=
            lintegral_prod _ hConstAEM
      _ = ∫⁻ x, (∫⁻ s, ‖F s x‖ₑ ^ p.toReal ∂timeVolume) ∂((volume : Measure E4).restrict K) := by
            rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ q, ‖F q.1 q.2‖ₑ ^ p.toReal ∂(jointVolume K) := hProdSymm

/-! Measurability of Duhamel integrals under `continuousFlow` and Theorem 3. -/

private theorem aesm_flow_slice_left {K : Set E4} (hK : IsCompact K) {U : Propagator}
    (hU : continuousFlow K U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    AEStronglyMeasurable (fun q : ℝ × E4 => U t q.1 q.2)
      ((volume.restrict (Icc 0 t)).prod ((volume : Measure E4).restrict K)) := by
  rw [Measure.prod_restrict]
  have hMap : Continuous (fun q : ℝ × E4 => ((t, q.1), q.2)) :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  have hCont : ContinuousOn (fun q : ℝ × E4 => U t q.1 q.2) (Icc 0 t ×ˢ K) :=
    hU.comp hMap.continuousOn (fun q hq => ⟨ht, hq.1, hq.2⟩)
  exact hCont.aestronglyMeasurable (measurableSet_Icc.prod hK.measurableSet)

private theorem aesm_flow_zero {K : Set E4} (hK : IsCompact K) {U : Propagator}
    (hU : continuousFlow K U) :
    AEStronglyMeasurable (fun q : ℝ × E4 => U q.1 0 q.2) (jointVolume K) := by
  rw [jointVolume_eq_restrict]
  have hMap : Continuous (fun q : ℝ × E4 => ((q.1, (0 : ℝ)), q.2)) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have hCont : ContinuousOn (fun q : ℝ × E4 => U q.1 0 q.2) (Icc 0 1 ×ˢ K) :=
    hU.comp hMap.continuousOn (fun q hq => ⟨hq.1, ⟨le_rfl, hq.1.1⟩, hq.2⟩)
  exact hCont.aestronglyMeasurable (measurableSet_Icc.prod hK.measurableSet)

private theorem aesm_flow_end_one {K : Set E4} (hK : IsCompact K) {U : Propagator}
    (hU : continuousFlow K U) :
    AEStronglyMeasurable (fun x : E4 => U 1 0 x) ((volume : Measure E4).restrict K) := by
  have hMap : Continuous (fun x : E4 => (((1 : ℝ), (0 : ℝ)), x)) :=
    continuous_const.prodMk continuous_id
  have hCont : ContinuousOn (fun x : E4 => U 1 0 x) K :=
    hU.comp hMap.continuousOn (fun x hx => ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, hx⟩)
  exact hCont.aestronglyMeasurable hK.measurableSet

private theorem aesm_firstDuhamel_slice {K : Set E4} (hK : IsCompact K) {U : Propagator}
    (hU : continuousFlow K U) {G : ℝ × E4 → Op}
    (hG : AEStronglyMeasurable G (jointVolume K)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    AEStronglyMeasurable (fun x : E4 => ∫ s in Icc (0 : ℝ) t, (U t s x).comp (G (s, x)))
      ((volume : Measure E4).restrict K) := by
  have : IsFiniteMeasure ((volume : Measure E4).restrict K) := restrict_isFinite hK
  let S : Set (ℝ × E4) := Icc 0 t ×ˢ K
  have hS : MeasurableSet S := measurableSet_Icc.prod hK.measurableSet
  have hSub : S ⊆ Icc 0 1 ×ˢ K := prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl
  have hU_aesm : AEStronglyMeasurable (fun q : ℝ × E4 => U t q.1 q.2)
      ((jointVolume K).restrict S) := by
    rw [jointVolume_eq_restrict, Measure.restrict_restrict_of_subset hSub, ← Measure.prod_restrict]
    exact aesm_flow_slice_left hK hU ht
  have hInd : AEStronglyMeasurable (S.indicator (fun q : ℝ × E4 => (U t q.1 q.2).comp (G q)))
      (jointVolume K) :=
    (aestronglyMeasurable_indicator_iff hS).2 (comp_aesm hU_aesm hG.restrict)
  have hSwap := hInd.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  have hInt := hSwap.integral_prod_right'
  refine hInt.congr ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  have hEq : (fun s : ℝ => S.indicator (fun q : ℝ × E4 => (U t q.1 q.2).comp (G q)) (s, x)) =
      (Icc 0 t).indicator (fun s => (U t s x).comp (G (s, x))) := by
    funext s
    by_cases hs : s ∈ Icc (0 : ℝ) t
    · simp [S, hs, hx]
    · simp [S, hs]
  change (∫ s : ℝ, S.indicator (fun q : ℝ × E4 => (U t q.1 q.2).comp (G q)) (s, x) ∂timeVolume) = _
  rw [hEq, timeVolume, setIntegral_indicator measurableSet_Icc,
    inter_eq_right.2 (Icc_subset_Icc_right ht.2)]

private theorem aesm_firstDuhamel_joint {K : Set E4} (hK : IsCompact K) {U : Propagator}
    (hU : continuousFlow K U) {D : D1} (i : Fin 4)
    (hD : AEStronglyMeasurable (fun q : ℝ × E4 => D i q.1 q.2) (jointVolume K)) :
    AEStronglyMeasurable (fun q : ℝ × E4 => firstDuhamel U D i q.1 q.2) (jointVolume K) := by
  have : IsFiniteMeasure ((volume : Measure E4).restrict K) := restrict_isFinite hK
  have : IsFiniteMeasure (jointVolume K) := jointVolume_isFinite hK
  let S : Set ((ℝ × E4) × ℝ) := {p | p.1.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 p.1.1 ∧ p.1.2 ∈ K}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {p : (ℝ × E4) × ℝ | p.1.1 ∈ Icc (0 : ℝ) 1} :=
      measurableSet_Icc.preimage (measurable_fst.comp measurable_fst)
    have h2 : MeasurableSet {p : (ℝ × E4) × ℝ | (0 : ℝ) ≤ p.2} :=
      (isClosed_le continuous_const continuous_snd).measurableSet
    have h3 : MeasurableSet {p : (ℝ × E4) × ℝ | p.2 ≤ p.1.1} :=
      (isClosed_le continuous_snd (continuous_fst.comp continuous_fst)).measurableSet
    have h4 : MeasurableSet {p : (ℝ × E4) × ℝ | p.1.2 ∈ K} :=
      hK.measurableSet.preimage (measurable_snd.comp measurable_fst)
    exact h1.inter ((h2.inter h3).inter h4)
  let μ := (jointVolume K).prod timeVolume
  have hMap1 : Continuous (fun p : (ℝ × E4) × ℝ => ((p.1.1, p.2), p.1.2)) :=
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)
  have hMap2 : Continuous (fun p : (ℝ × E4) × ℝ => ((p.2, (0 : ℝ)), p.1.2)) :=
    (continuous_snd.prodMk continuous_const).prodMk (continuous_snd.comp continuous_fst)
  have hUts : AEStronglyMeasurable (fun p : (ℝ × E4) × ℝ => U p.1.1 p.2 p.1.2) (μ.restrict S) :=
    (hU.comp hMap1.continuousOn (fun p hp => hp)).aestronglyMeasurable hS
  have hUs0 : AEStronglyMeasurable (fun p : (ℝ × E4) × ℝ => U p.2 0 p.1.2) (μ.restrict S) :=
    (hU.comp hMap2.continuousOn (fun p hp =>
      ⟨⟨hp.2.1.1, hp.2.1.2.trans hp.1.2⟩, ⟨le_rfl, hp.2.1.1⟩, hp.2.2⟩)).aestronglyMeasurable hS
  have hDproj : AEStronglyMeasurable (fun p : (ℝ × E4) × ℝ => D i p.2 p.1.2) (μ.restrict S) :=
    (hD.comp_quasiMeasurePreserving (measurePreserving_joint_proj hK).quasiMeasurePreserving).restrict
  have hInd : AEStronglyMeasurable
      (S.indicator (fun p : (ℝ × E4) × ℝ => (U p.1.1 p.2 p.1.2).comp ((D i p.2 p.1.2).comp (U p.2 0 p.1.2))))
      μ :=
    (aestronglyMeasurable_indicator_iff hS).2 (comp_aesm hUts (comp_aesm hDproj hUs0))
  have hInt := hInd.integral_prod_right'
  refine hInt.congr ?_
  filter_upwards [jointVolume_ae_mem hK] with q hq
  have hEq : (fun s : ℝ => S.indicator
      (fun p : (ℝ × E4) × ℝ => (U p.1.1 p.2 p.1.2).comp ((D i p.2 p.1.2).comp (U p.2 0 p.1.2))) (q, s)) =
      (Icc 0 q.1).indicator (fun s => (U q.1 s q.2).comp ((D i s q.2).comp (U s 0 q.2))) := by
    funext s
    by_cases hs : s ∈ Icc (0 : ℝ) q.1
    · rw [indicator_of_mem (show (q, s) ∈ S from ⟨hq.1, hs, hq.2⟩), indicator_of_mem hs]
    · rw [indicator_of_notMem (fun h => hs h.2.1), indicator_of_notMem hs]
  change (∫ s : ℝ, S.indicator _ (q, s) ∂timeVolume) = firstDuhamel U D i q.1 q.2
  rw [hEq, timeVolume, setIntegral_indicator measurableSet_Icc,
    inter_eq_right.2 (Icc_subset_Icc_right hq.1.2)]
  rfl

private theorem integrableOn_firstDuhamel_integrand {K : Set E4} {U : Propagator}
    (hU : continuousFlow K U) (hUni : unitaryOn K U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : E4} (hx : x ∈ K)
    {f : ℝ → Op} (hf : Integrable (fun s : ℝ => f s) timeVolume) :
    IntegrableOn (fun s => (U t s x).comp ((f s).comp (U s 0 x))) (Icc 0 t) := by
  have hf_t : IntegrableOn f (Icc 0 t) := IntegrableOn.mono_set hf (Icc_subset_Icc_right ht.2)
  have hMap1 : Continuous (fun s : ℝ => ((t, s), x)) :=
    (continuous_const.prodMk continuous_id).prodMk continuous_const
  have hMap2 : Continuous (fun s : ℝ => ((s, (0 : ℝ)), x)) :=
    (continuous_id.prodMk continuous_const).prodMk continuous_const
  have hUts : AEStronglyMeasurable (fun s => U t s x) (volume.restrict (Icc 0 t)) :=
    (hU.comp hMap1.continuousOn (fun s hs => ⟨ht, hs, hx⟩)).aestronglyMeasurable measurableSet_Icc
  have hUs0 : AEStronglyMeasurable (fun s => U s 0 x) (volume.restrict (Icc 0 t)) :=
    (hU.comp hMap2.continuousOn (fun s hs =>
      ⟨⟨hs.1, hs.2.trans ht.2⟩, ⟨le_rfl, hs.1⟩, hx⟩)).aestronglyMeasurable measurableSet_Icc
  refine hf_t.norm.mono' (comp_aesm hUts (comp_aesm hf_t.aestronglyMeasurable hUs0)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have h1 := (hUni t ht s hs x hx).1
  have h2 := (hUni t ht s hs x hx).2
  calc
    ‖(U t s x).comp ((f s).comp (U s 0 x))‖
        ≤ ‖U t s x‖ * ‖(f s).comp (U s 0 x)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖f s‖ * ‖U s 0 x‖) :=
        mul_le_mul h1 (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖f s‖ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) zero_le_one
    _ = ‖f s‖ := by ring

theorem the_same_first_duhamel_has_its_endpoint_and_joint_difference :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4)
    (U V : OriginalCoulombForcingAtomsCarryTheirActualL2Jets.Propagator)
    (D D' : D1) (i : Fin 4) (p : ℝ≥0∞) (a : NNReal),
    IsCompact K → (p = 2 ∨ p = 4) → continuousFlow K U → continuousFlow K V →
    unitaryOn K U → unitaryOn K V → flowBound K U V a →
    MemLp (fun q : ℝ × OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 => D i q.1 q.2) p (jointVolume K) →
    MemLp (fun q : ℝ × OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 => D' i q.1 q.2) p (jointVolume K) →
    let E := fun t x =>
      OriginalCoulombForcingHasItsActualTwoWeakDerivatives.firstDuhamel U D i t x -
      OriginalCoulombForcingHasItsActualTwoWeakDerivatives.firstDuhamel V D' i t x
    (∀ t ∈ Icc (0 : ℝ) 1, cutNorm K p (E t) ≤
      jointNorm K p (fun s x => D i s x - D' i s x) + (2 : ℝ≥0∞) * a * jointNorm K p (D' i)) ∧
    jointNorm K p E ≤
      jointNorm K p (fun s x => D i s x - D' i s x) + (2 : ℝ≥0∞) * a * jointNorm K p (D' i) := by
  intro K U V D D' i p a hK hp hU hV hUniU hUniV hFlow hD hD' E
  have : IsFiniteMeasure ((volume : Measure E4).restrict K) := restrict_isFinite hK
  have : IsFiniteMeasure (jointVolume K) := jointVolume_isFinite hK
  obtain ⟨_, _, hp1, _⟩ := p_props hp
  let F : ℝ → E4 → ℝ := fun s x => ‖D i s x - D' i s x‖ + (2 * (a : ℝ)) * ‖D' i s x‖
  let T : ℝ → E4 → ℝ := fun t x => ∫ s in Icc (0 : ℝ) t, ‖F s x‖
  have hFMem : MemLp (fun q : ℝ × E4 => F q.1 q.2) p (jointVolume K) :=
    (hD.sub hD').norm.add (hD'.norm.const_mul (2 * (a : ℝ)))
  have hTBound := the_actual_time_averages_contract_the_physical_lp_norms K F p hK hp hFMem
  have hFNorm : jointNorm K p F ≤
      jointNorm K p (fun s x => D i s x - D' i s x) + (2 : ℝ≥0∞) * a * jointNorm K p (D' i) := by
    have h1 : jointNorm K p F ≤
        jointNorm K p (fun s x => ‖D i s x - D' i s x‖) +
          jointNorm K p (fun s x => (2 * (a : ℝ)) • ‖D' i s x‖) :=
      eLpNorm_add_le hp1
    refine h1.trans (add_le_add ?_ ?_)
    · exact le_of_eq (eLpNorm_norm _ (hD.sub hD').aestronglyMeasurable)
    · change eLpNorm ((2 * (a : ℝ)) • fun q : ℝ × E4 => ‖D' i q.1 q.2‖) p (jointVolume K) ≤ _
      rw [eLpNorm_const_smul, eLpNorm_norm _ hD'.aestronglyMeasurable]
      have hEnorm : ‖(2 * (a : ℝ))‖ₑ = (2 : ℝ≥0∞) * a := by
        rw [Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
      rw [hEnorm]
      rfl
  have hSliceIntD : ∀ᵐ x ∂((volume : Measure E4).restrict K), Integrable (fun s => D i s x) timeVolume :=
    (hD.integrable hp1).prod_left_ae
  have hSliceIntD' : ∀ᵐ x ∂((volume : Measure E4).restrict K), Integrable (fun s => D' i s x) timeVolume :=
    (hD'.integrable hp1).prod_left_ae
  have hPt : ∀ᵐ x ∂((volume : Measure E4).restrict K), ∀ t ∈ Icc (0 : ℝ) 1, ‖E t x‖ ≤ T t x := by
    filter_upwards [ae_restrict_mem hK.measurableSet, hSliceIntD, hSliceIntD'] with x hx hxD hxD' t ht
    have hIntU := integrableOn_firstDuhamel_integrand hU hUniU ht hx hxD
    have hIntV := integrableOn_firstDuhamel_integrand hV hUniV ht hx hxD'
    have hIntF : IntegrableOn (fun s => ‖F s x‖) (Icc 0 t) := by
      have h1 : IntegrableOn (fun s => ‖D i s x - D' i s x‖) (Icc 0 t) :=
        IntegrableOn.mono_set (hxD.sub hxD').norm (Icc_subset_Icc_right ht.2)
      have h2 : IntegrableOn (fun s => (2 * (a : ℝ)) * ‖D' i s x‖) (Icc 0 t) :=
        IntegrableOn.mono_set (hxD'.norm.const_mul (2 * (a : ℝ))) (Icc_subset_Icc_right ht.2)
      refine (h1.add h2).congr_fun (fun s _ => ?_) measurableSet_Icc
      have hF0 : 0 ≤ F s x := by dsimp only [F]; positivity
      exact (Real.norm_of_nonneg hF0).symm
    change ‖firstDuhamel U D i t x - firstDuhamel V D' i t x‖ ≤ ∫ s in Icc (0 : ℝ) t, ‖F s x‖
    rw [firstDuhamel, firstDuhamel, ← integral_sub hIntU hIntV]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on (hIntU.sub hIntV).norm hIntF measurableSet_Icc fun s hs => ?_
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    have hTele :
        (U t s x).comp ((D i s x).comp (U s 0 x)) - (V t s x).comp ((D' i s x).comp (V s 0 x)) =
          (U t s x).comp ((D i s x - D' i s x).comp (U s 0 x)) +
          (U t s x - V t s x).comp ((D' i s x).comp (U s 0 x)) +
          (V t s x).comp ((D' i s x).comp (U s 0 x - V s 0 x)) := by
      ext v
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
      rw [sub_add_sub_cancel, sub_add_sub_cancel]
    rw [hTele, Real.norm_of_nonneg (by dsimp only [F]; positivity)]
    have hUts := (hUniU t ht s hs x hx).1
    have hUs0 := (hUniU t ht s hs x hx).2
    have hVts := (hUniV t ht s hs x hx).1
    have hF1 := hFlow t ht s hs x hx
    have hF2 := hFlow s hs1 0 ⟨le_rfl, hs.1⟩ x hx
    have hTerm1 : ‖(U t s x).comp ((D i s x - D' i s x).comp (U s 0 x))‖ ≤ ‖D i s x - D' i s x‖ := by
      calc
        _ ≤ ‖U t s x‖ * ‖(D i s x - D' i s x).comp (U s 0 x)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖D i s x - D' i s x‖ * ‖U s 0 x‖) :=
          mul_le_mul hUts (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖D i s x - D' i s x‖ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUs0 (norm_nonneg _)) zero_le_one
        _ = ‖D i s x - D' i s x‖ := by ring
    have hTerm2 : ‖(U t s x - V t s x).comp ((D' i s x).comp (U s 0 x))‖ ≤ (a : ℝ) * ‖D' i s x‖ := by
      calc
        _ ≤ ‖U t s x - V t s x‖ * ‖(D' i s x).comp (U s 0 x)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (a : ℝ) * (‖D' i s x‖ * ‖U s 0 x‖) :=
          mul_le_mul hF1 (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (NNReal.coe_nonneg a)
        _ ≤ (a : ℝ) * (‖D' i s x‖ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUs0 (norm_nonneg _)) (NNReal.coe_nonneg a)
        _ = (a : ℝ) * ‖D' i s x‖ := by ring
    have hTerm3 : ‖(V t s x).comp ((D' i s x).comp (U s 0 x - V s 0 x))‖ ≤ (a : ℝ) * ‖D' i s x‖ := by
      calc
        _ ≤ ‖V t s x‖ * ‖(D' i s x).comp (U s 0 x - V s 0 x)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖D' i s x‖ * ‖U s 0 x - V s 0 x‖) :=
          mul_le_mul hVts (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖D' i s x‖ * (a : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF2 (norm_nonneg _)) zero_le_one
        _ = (a : ℝ) * ‖D' i s x‖ := by ring
    have hTri :
        ‖(U t s x).comp ((D i s x - D' i s x).comp (U s 0 x)) +
          (U t s x - V t s x).comp ((D' i s x).comp (U s 0 x)) +
          (V t s x).comp ((D' i s x).comp (U s 0 x - V s 0 x))‖ ≤
        ‖(U t s x).comp ((D i s x - D' i s x).comp (U s 0 x))‖ +
          ‖(U t s x - V t s x).comp ((D' i s x).comp (U s 0 x))‖ +
          ‖(V t s x).comp ((D' i s x).comp (U s 0 x - V s 0 x))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    calc
      _ ≤ ‖D i s x - D' i s x‖ + (a : ℝ) * ‖D' i s x‖ + (a : ℝ) * ‖D' i s x‖ :=
        hTri.trans (add_le_add (add_le_add hTerm1 hTerm2) hTerm3)
      _ = F s x := by simp only [F]; ring
  have hEAesmSlice : ∀ t ∈ Icc (0 : ℝ) 1,
      AEStronglyMeasurable (E t) ((volume : Measure E4).restrict K) := fun t ht =>
    (aesm_firstDuhamel_slice hK hU (comp_aesm hD.aestronglyMeasurable (aesm_flow_zero hK hU)) ht).sub
      (aesm_firstDuhamel_slice hK hV (comp_aesm hD'.aestronglyMeasurable (aesm_flow_zero hK hV)) ht)
  have hEAesmJoint : AEStronglyMeasurable (fun q : ℝ × E4 => E q.1 q.2) (jointVolume K) :=
    (aesm_firstDuhamel_joint hK hU i hD.aestronglyMeasurable).sub
      (aesm_firstDuhamel_joint hK hV i hD'.aestronglyMeasurable)
  constructor
  · intro t ht
    exact (eLpNorm_mono_ae_real (hEAesmSlice t ht) (hPt.mono fun x hx => hx t ht)).trans
      ((hTBound.1 t ht).trans hFNorm)
  · have hPtJoint : ∀ᵐ q ∂(jointVolume K), ‖E q.1 q.2‖ ≤ T q.1 q.2 := by
      have hSnd :=
        (measurePreserving_snd_prob timeVolume ((volume : Measure E4).restrict K)).quasiMeasurePreserving.ae
          hPt
      filter_upwards [jointVolume_ae_mem hK, hSnd] with q hq hqPt
      exact hqPt q.1 hq.1
    exact (eLpNorm_mono_ae_real hEAesmJoint hPtJoint).trans (hTBound.2.trans hFNorm)

/-! Theorem 4: Hölder L⁴ × L⁴ → L² product difference bound. -/

private theorem eLpNorm_two_mul_le_four {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f g : α → Op}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => ‖f x‖ * ‖g x‖) 2 μ ≤ eLpNorm f 4 μ * eLpNorm g 4 μ := by
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by simp
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have h40 : (4 : ℝ≥0∞) ≠ 0 := by simp
  have h4t : (4 : ℝ≥0∞) ≠ ⊤ := by simp
  have hProdAesm : AEStronglyMeasurable (fun x => ‖f x‖ * ‖g x‖) μ :=
    hf.norm.mul hg.norm
  rw [eLpNorm_eq_eLpNorm' h20 h2t hProdAesm, eLpNorm_eq_eLpNorm' h40 h4t hf,
    eLpNorm_eq_eLpNorm' h40 h4t hg,
    eLpNorm'_eq_lintegral_enorm, eLpNorm'_eq_lintegral_enorm, eLpNorm'_eq_lintegral_enorm]
  simp only [ENNReal.toReal_ofNat]
  have hConj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hHol := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hConj
    (hf.enorm.pow_const (2 : ℝ)) (hg.enorm.pow_const (2 : ℝ))
  have hEqL : (∫⁻ x, ‖‖f x‖ * ‖g x‖‖ₑ ^ (2 : ℝ) ∂μ) =
      ∫⁻ x, ((fun x => ‖f x‖ₑ ^ (2 : ℝ)) * (fun x => ‖g x‖ₑ ^ (2 : ℝ))) x ∂μ := by
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, Real.enorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.ofReal_mul (norm_nonneg _), ← ofReal_norm,
      ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
  have hPow4 : ∀ {h : α → Op},
      (∫⁻ x, (‖h x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ) ∂μ) = ∫⁻ x, ‖h x‖ₑ ^ (4 : ℝ) ∂μ := by
    intro h
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [hEqL]
  calc
    (∫⁻ x, ((fun x => ‖f x‖ₑ ^ (2 : ℝ)) * (fun x => ‖g x‖ₑ ^ (2 : ℝ))) x ∂μ) ^ (1 / (2 : ℝ))
        ≤ ((∫⁻ x, (‖f x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
            (∫⁻ x, (‖g x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hHol (by positivity)
    _ = ((∫⁻ x, ‖f x‖ₑ ^ (4 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (1 / (2 : ℝ)) *
          ((∫⁻ x, ‖g x‖ₑ ^ (4 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (1 / (2 : ℝ)) := by
          rw [hPow4, hPow4, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    _ = (∫⁻ x, ‖f x‖ₑ ^ (4 : ℝ) ∂μ) ^ (1 / (4 : ℝ)) *
          (∫⁻ x, ‖g x‖ₑ ^ (4 : ℝ) ∂μ) ^ (1 / (4 : ℝ)) := by
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          norm_num

theorem the_actual_ordered_mixed_products_have_their_l2_difference :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4)
    (D D' P P' : ℝ → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 →
      OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op),
    (∀ F ∈ ({D, D', P, P'} : Set (ℝ → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 →
        OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)),
      MemLp (fun q : ℝ × OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 => F q.1 q.2) 4 (jointVolume K)) →
    jointNorm K 2 (fun t x => (D t x).comp (P t x) - (D' t x).comp (P' t x)) ≤
      jointNorm K 4 (fun t x => D t x - D' t x) * jointNorm K 4 P +
      jointNorm K 4 D' * jointNorm K 4 (fun t x => P t x - P' t x) := by
  intro K D D' P P' hMem
  have hD : MemLp (fun q : ℝ × E4 => D q.1 q.2) 4 (jointVolume K) := hMem D (by simp)
  have hD' : MemLp (fun q : ℝ × E4 => D' q.1 q.2) 4 (jointVolume K) := hMem D' (by simp)
  have hP : MemLp (fun q : ℝ × E4 => P q.1 q.2) 4 (jointVolume K) := hMem P (by simp)
  have hP' : MemLp (fun q : ℝ × E4 => P' q.1 q.2) 4 (jointVolume K) := hMem P' (by simp)
  have hAesm : AEStronglyMeasurable
      (fun q : ℝ × E4 => (D q.1 q.2).comp (P q.1 q.2) - (D' q.1 q.2).comp (P' q.1 q.2))
      (jointVolume K) :=
    (comp_aesm hD.aestronglyMeasurable hP.aestronglyMeasurable).sub
      (comp_aesm hD'.aestronglyMeasurable hP'.aestronglyMeasurable)
  have hPt : ∀ q : ℝ × E4,
      ‖(D q.1 q.2).comp (P q.1 q.2) - (D' q.1 q.2).comp (P' q.1 q.2)‖ ≤
        ‖D q.1 q.2 - D' q.1 q.2‖ * ‖P q.1 q.2‖ + ‖D' q.1 q.2‖ * ‖P q.1 q.2 - P' q.1 q.2‖ := by
    intro q
    have hTele : (D q.1 q.2).comp (P q.1 q.2) - (D' q.1 q.2).comp (P' q.1 q.2) =
        (D q.1 q.2 - D' q.1 q.2).comp (P q.1 q.2) +
        (D' q.1 q.2).comp (P q.1 q.2 - P' q.1 q.2) := by
      ext v
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
      exact (sub_add_sub_cancel _ _ _).symm
    rw [hTele]
    exact (norm_add_le _ _).trans
      (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _))
  calc
    jointNorm K 2 (fun t x => (D t x).comp (P t x) - (D' t x).comp (P' t x))
        ≤ eLpNorm (fun q : ℝ × E4 =>
            ‖D q.1 q.2 - D' q.1 q.2‖ * ‖P q.1 q.2‖ + ‖D' q.1 q.2‖ * ‖P q.1 q.2 - P' q.1 q.2‖)
            2 (jointVolume K) :=
          eLpNorm_mono_real hAesm hPt
    _ ≤ eLpNorm (fun q : ℝ × E4 => ‖D q.1 q.2 - D' q.1 q.2‖ * ‖P q.1 q.2‖) 2 (jointVolume K) +
          eLpNorm (fun q : ℝ × E4 => ‖D' q.1 q.2‖ * ‖P q.1 q.2 - P' q.1 q.2‖) 2 (jointVolume K) :=
          eLpNorm_add_le (by norm_num)
    _ ≤ jointNorm K 4 (fun t x => D t x - D' t x) * jointNorm K 4 P +
          jointNorm K 4 D' * jointNorm K 4 (fun t x => P t x - P' t x) :=
          add_le_add
            (eLpNorm_two_mul_le_four (hD.sub hD').aestronglyMeasurable hP.aestronglyMeasurable)
            (eLpNorm_two_mul_le_four hD'.aestronglyMeasurable (hP.sub hP').aestronglyMeasurable)

/-! Smoothness of `gen1`/`gen2` from `loopRows` and Theorem 5: Duhamel convergence. -/

private theorem fderiv_space_slice_op {F : ℝ × E4 → Op} (hF : ContDiff ℝ ∞ F)
    (t : ℝ) (x v : E4) :
    fderiv ℝ (fun y : E4 => F (t, y)) x v = fderiv ℝ F (t, x) (0, v) := by
  have hp : HasFDerivAt (fun y : E4 => (t, y))
      ((0 : E4 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E4)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hcomp := ((hF.differentiable (by simp) (t, x)).hasFDerivAt.comp x hp).fderiv
  have hEq := congrArg (fun L : E4 →L[ℝ] Op => L v) hcomp
  change fderiv ℝ (F ∘ fun y : E4 => (t, y)) x v = _
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply] using hEq

private theorem joint_space_deriv_contDiff_op {F : ℝ × E4 → Op} (hF : ContDiff ℝ ∞ F) (v : E4) :
    ContDiff ℝ ∞ (fun q : ℝ × E4 => fderiv ℝ (fun y => F (q.1, y)) q.2 v) := by
  have hEq : (fun q : ℝ × E4 => fderiv ℝ (fun y => F (q.1, y)) q.2 v) =
      fun q => fderiv ℝ F q (0, v) := by
    funext q
    exact fderiv_space_slice_op hF q.1 q.2 v
  rw [hEq]
  exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

private theorem gen1_contDiff_joint {A : Generator} {U : Propagator}
    (hLoop : loopRows A U) (i : Fin 4) :
    ContDiff ℝ ∞ (fun q : ℝ × E4 => gen1 A i q.1 q.2) :=
  joint_space_deriv_contDiff_op hLoop.1 (basis i)

private theorem gen2_contDiff_joint {A : Generator} {U : Propagator}
    (hLoop : loopRows A U) (i j : Fin 4) :
    ContDiff ℝ ∞ (fun q : ℝ × E4 => gen2 A i j q.1 q.2) :=
  joint_space_deriv_contDiff_op (gen1_contDiff_joint hLoop i) (basis j)

private theorem continuous_memLp_joint {K : Set E4} (hK : IsCompact K) {p : ℝ≥0∞}
    {F : ℝ × E4 → Op} (hF : Continuous F) : MemLp F p (jointVolume K) := by
  have : IsFiniteMeasure (jointVolume K) := jointVolume_isFinite hK
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hF.continuousOn
  refine MemLp.of_bound hF.aestronglyMeasurable C ?_
  filter_upwards [jointVolume_ae_mem hK] with q hq
  exact hC q ⟨hq.1, hq.2⟩

private theorem unitaryRows_to_unitaryOn (K : Set E4) {U : Propagator} (h : unitaryRows U) :
    unitaryOn K U := fun t ht s hs x _ => h t ht s hs x

private theorem firstDuhamel_memLp_and_bound {K : Set E4} (hK : IsCompact K)
    {U : Propagator} (hU : continuousFlow K U) (hUni : unitaryOn K U)
    {D : D1} (i : Fin 4) {p : ℝ≥0∞} (hp : p = 2 ∨ p = 4)
    (hD : MemLp (fun q : ℝ × E4 => D i q.1 q.2) p (jointVolume K)) :
    (∀ t ∈ Icc (0 : ℝ) 1,
      MemLp (firstDuhamel U D i t) p ((volume : Measure E4).restrict K) ∧
      cutNorm K p (firstDuhamel U D i t) ≤ jointNorm K p (D i)) ∧
    MemLp (fun q : ℝ × E4 => firstDuhamel U D i q.1 q.2) p (jointVolume K) ∧
    jointNorm K p (firstDuhamel U D i) ≤ jointNorm K p (D i) := by
  have : IsFiniteMeasure (jointVolume K) := jointVolume_isFinite hK
  have hZeroMem : MemLp (fun _ : ℝ × E4 => (0 : Op)) p (jointVolume K) := memLp_const 0
  have hDiff := the_same_first_duhamel_has_its_endpoint_and_joint_difference
    K U U D (fun _ _ _ => 0) i p 0 hK hp hU hU hUni hUni
    (fun _ _ _ _ _ _ => by simp) hD hZeroMem
  have hZeroDuh : ∀ t x, firstDuhamel U (fun _ _ _ => 0) i t x = 0 := by
    intro t x; simp [firstDuhamel]
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have hCut : cutNorm K p (firstDuhamel U D i t) ≤ jointNorm K p (D i) := by
      have h1 := hDiff.1 t ht
      simp only [hZeroDuh, sub_zero, ENNReal.coe_zero, mul_zero, zero_mul, add_zero] at h1
      exact h1
    exact ⟨lt_of_le_of_lt hCut hD.eLpNorm_lt_top, hCut⟩
  · have hJnt : jointNorm K p (firstDuhamel U D i) ≤ jointNorm K p (D i) := by
      have h1 := hDiff.2
      simp only [hZeroDuh, sub_zero, ENNReal.coe_zero, mul_zero, zero_mul, add_zero] at h1
      exact h1
    exact lt_of_le_of_lt hJnt hD.eLpNorm_lt_top
  · have h1 := hDiff.2
    simp only [hZeroDuh, sub_zero, ENNReal.coe_zero, mul_zero, zero_mul, add_zero] at h1
    exact h1

private theorem comp_four_memLp_two {K : Set E4} {f g : ℝ × E4 → Op}
    (hf : MemLp f 4 (jointVolume K)) (hg : MemLp g 4 (jointVolume K)) :
    MemLp (fun q => (f q).comp (g q)) 2 (jointVolume K) ∧
    eLpNorm (fun q => (f q).comp (g q)) 2 (jointVolume K) ≤
      eLpNorm f 4 (jointVolume K) * eLpNorm g 4 (jointVolume K) := by
  have hAesm := comp_aesm hf.aestronglyMeasurable hg.aestronglyMeasurable
  have hBound : eLpNorm (fun q => (f q).comp (g q)) 2 (jointVolume K) ≤
      eLpNorm f 4 (jointVolume K) * eLpNorm g 4 (jointVolume K) :=
    (eLpNorm_mono_real hAesm (fun q => ContinuousLinearMap.opNorm_comp_le (f q) (g q))).trans
      (eLpNorm_two_mul_le_four hf.aestronglyMeasurable hg.aestronglyMeasurable)
  exact ⟨lt_of_le_of_lt hBound (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top), hBound⟩

private theorem secondDuhamel_inner_memLp {K : Set E4} (hK : IsCompact K)
    {U : Propagator} (hU : continuousFlow K U) (hUni : unitaryOn K U)
    {D : D1} {H : D2} (i j : Fin 4)
    (hDi : MemLp (fun q : ℝ × E4 => D i q.1 q.2) 4 (jointVolume K))
    (hDj : MemLp (fun q : ℝ × E4 => D j q.1 q.2) 4 (jointVolume K))
    (hHij : MemLp (fun q : ℝ × E4 => H i j q.1 q.2) 2 (jointVolume K)) :
    let Z : ℝ → E4 → Op := fun s x =>
      (H i j s x).comp (U s 0 x) +
        (D i s x).comp (firstDuhamel U D j s x) +
        (D j s x).comp (firstDuhamel U D i s x)
    MemLp (fun q : ℝ × E4 => Z q.1 q.2) 2 (jointVolume K) ∧
    jointNorm K 2 Z ≤ jointNorm K 2 (H i j) +
      jointNorm K 4 (D i) * jointNorm K 4 (D j) +
      jointNorm K 4 (D j) * jointNorm K 4 (D i) := by
  intro Z
  have hPi := (firstDuhamel_memLp_and_bound hK hU hUni i (Or.inr rfl) hDi).2
  have hPj := (firstDuhamel_memLp_and_bound hK hU hUni j (Or.inr rfl) hDj).2
  have hHU_aesm := comp_aesm hHij.aestronglyMeasurable (aesm_flow_zero hK hU)
  have hHU_bound : jointNorm K 2 (fun s x => (H i j s x).comp (U s 0 x)) ≤
      jointNorm K 2 (H i j) := by
    refine eLpNorm_mono_ae hHU_aesm ?_
    filter_upwards [jointVolume_ae_mem hK] with q hq
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left (hUni q.1 hq.1 q.1 (right_mem_Icc.2 hq.1.1) q.2 hq.2).2
        (norm_nonneg _)).trans (le_of_eq (mul_one _)))
  have hDP1_b : jointNorm K 2 (fun s x => (D i s x).comp (firstDuhamel U D j s x)) ≤
      jointNorm K 4 (D i) * jointNorm K 4 (D j) :=
    (comp_four_memLp_two hDi hPj.1).2.trans (mul_le_mul' le_rfl hPj.2)
  have hDP2_b : jointNorm K 2 (fun s x => (D j s x).comp (firstDuhamel U D i s x)) ≤
      jointNorm K 4 (D j) * jointNorm K 4 (D i) :=
    (comp_four_memLp_two hDj hPi.1).2.trans (mul_le_mul' le_rfl hPi.2)
  have hAdd1 : jointNorm K 2 Z ≤
      jointNorm K 2 (fun s x => (H i j s x).comp (U s 0 x) + (D i s x).comp (firstDuhamel U D j s x)) +
      jointNorm K 2 (fun s x => (D j s x).comp (firstDuhamel U D i s x)) :=
    jointNorm_add_le one_le_two_enn
      (fun s x => (H i j s x).comp (U s 0 x) + (D i s x).comp (firstDuhamel U D j s x))
      (fun s x => (D j s x).comp (firstDuhamel U D i s x))
  have hAdd2 : jointNorm K 2 (fun s x => (H i j s x).comp (U s 0 x) + (D i s x).comp (firstDuhamel U D j s x)) ≤
      jointNorm K 2 (fun s x => (H i j s x).comp (U s 0 x)) +
      jointNorm K 2 (fun s x => (D i s x).comp (firstDuhamel U D j s x)) :=
    jointNorm_add_le one_le_two_enn
      (fun s x => (H i j s x).comp (U s 0 x))
      (fun s x => (D i s x).comp (firstDuhamel U D j s x))
  have hZBound : jointNorm K 2 Z ≤ jointNorm K 2 (H i j) +
      jointNorm K 4 (D i) * jointNorm K 4 (D j) +
      jointNorm K 4 (D j) * jointNorm K 4 (D i) :=
    hAdd1.trans (add_le_add (hAdd2.trans (add_le_add hHU_bound hDP1_b)) hDP2_b)
  have hFin : jointNorm K 2 (H i j) +
      jointNorm K 4 (D i) * jointNorm K 4 (D j) +
      jointNorm K 4 (D j) * jointNorm K 4 (D i) < ⊤ :=
    ENNReal.add_lt_top.2
      ⟨ENNReal.add_lt_top.2 ⟨hHij.eLpNorm_lt_top, ENNReal.mul_lt_top hDi.eLpNorm_lt_top hDj.eLpNorm_lt_top⟩,
        ENNReal.mul_lt_top hDj.eLpNorm_lt_top hDi.eLpNorm_lt_top⟩
  exact ⟨lt_of_le_of_lt hZBound hFin, hZBound⟩

private theorem secondDuhamel_end_memLp_and_bound {K : Set E4} (hK : IsCompact K)
    {U : Propagator} (hU : continuousFlow K U) (hUni : unitaryOn K U)
    {D : D1} {H : D2} (i j : Fin 4)
    (hDi : MemLp (fun q : ℝ × E4 => D i q.1 q.2) 4 (jointVolume K))
    (hDj : MemLp (fun q : ℝ × E4 => D j q.1 q.2) 4 (jointVolume K))
    (hHij : MemLp (fun q : ℝ × E4 => H i j q.1 q.2) 2 (jointVolume K)) :
    MemLp (secondDuhamel U D H i j 1) 2 ((volume : Measure E4).restrict K) ∧
    cutNorm K 2 (secondDuhamel U D H i j 1) ≤
      jointNorm K 2 (H i j) + jointNorm K 4 (D i) * jointNorm K 4 (D j) +
        jointNorm K 4 (D j) * jointNorm K 4 (D i) := by
  have : IsFiniteMeasure ((volume : Measure E4).restrict K) := restrict_isFinite hK
  have : IsFiniteMeasure (jointVolume K) := jointVolume_isFinite hK
  let Z : ℝ → E4 → Op := fun s x =>
    (H i j s x).comp (U s 0 x) +
      (D i s x).comp (firstDuhamel U D j s x) +
      (D j s x).comp (firstDuhamel U D i s x)
  obtain ⟨hZMem, hZBound⟩ := secondDuhamel_inner_memLp hK hU hUni i j hDi hDj hHij
  have h1Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hAesm : AEStronglyMeasurable (secondDuhamel U D H i j 1) ((volume : Measure E4).restrict K) :=
    aesm_firstDuhamel_slice hK hU hZMem.aestronglyMeasurable h1Icc
  have hT := (the_actual_time_averages_contract_the_physical_lp_norms K
    (fun s x => ‖Z s x‖) 2 hK (Or.inl rfl) hZMem.norm).1 1 h1Icc
  have hSliceZ : ∀ᵐ x ∂((volume : Measure E4).restrict K), Integrable (fun s => Z s x) timeVolume :=
    (hZMem.integrable (by norm_num)).prod_left_ae
  have hPt : ∀ᵐ x ∂((volume : Measure E4).restrict K),
      ‖secondDuhamel U D H i j 1 x‖ ≤ ∫ s in Icc (0 : ℝ) 1, ‖‖Z s x‖‖ := by
    filter_upwards [ae_restrict_mem hK.measurableSet, hSliceZ] with x hx hxZ
    have hMap : Continuous (fun s : ℝ => (((1 : ℝ), s), x)) :=
      (continuous_const.prodMk continuous_id).prodMk continuous_const
    have hU1s : AEStronglyMeasurable (fun s => U 1 s x) timeVolume :=
      (hU.comp hMap.continuousOn (fun s hs => ⟨h1Icc, hs, hx⟩)).aestronglyMeasurable measurableSet_Icc
    have hIntUZ : IntegrableOn (fun s => (U 1 s x).comp (Z s x)) (Icc 0 1) := by
      refine hxZ.norm.mono' (comp_aesm hU1s hxZ.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_right (hUni 1 h1Icc s hs x hx).1 (norm_nonneg _)).trans
          (le_of_eq (one_mul _)))
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on hIntUZ.norm hxZ.norm.norm measurableSet_Icc fun s hs => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right (hUni 1 h1Icc s hs x hx).1 (norm_nonneg _)).trans
        (le_of_eq (one_mul _)))
  have hCut : cutNorm K 2 (secondDuhamel U D H i j 1) ≤ jointNorm K 2 Z := by
    calc
      cutNorm K 2 (secondDuhamel U D H i j 1)
          ≤ cutNorm K 2 (fun x => ∫ s in Icc (0 : ℝ) 1, ‖‖Z s x‖‖) :=
            eLpNorm_mono_ae_real hAesm hPt
      _ ≤ jointNorm K 2 (fun s x => ‖Z s x‖) := hT
      _ = jointNorm K 2 Z := eLpNorm_norm _ hZMem.aestronglyMeasurable
  exact ⟨lt_of_le_of_lt hCut hZMem.eLpNorm_lt_top, hCut.trans hZBound⟩

private theorem ennreal_tendsto_zero_of_le {u v : ℕ → ℝ≥0∞}
    (hv : Tendsto v atTop (𝓝 0)) (hle : ∀ n, u n ≤ v n) :
    Tendsto u atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv (fun _ => bot_le) hle

private theorem ennreal_mul_const_tendsto_zero {u : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hu : Tendsto u atTop (𝓝 0)) (hc : c ≠ ⊤) :
    Tendsto (fun n => u n * c) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul hu (a := c) (Or.inr hc)
  simpa only [mul_zero, mul_comm] using h

theorem the_same_first_and_second_duhamel_rows_converge :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4)
    (A : ℕ → OriginalCoulombForcingAtomsCarryTheirActualL2Jets.Generator)
    (U : ℕ → OriginalCoulombForcingAtomsCarryTheirActualL2Jets.Propagator)
    (V : OriginalCoulombForcingAtomsCarryTheirActualL2Jets.Propagator) (D : D1) (H : D2)
    (δ : ℕ → NNReal),
    IsCompact K → sameCutApproximation K A U V D H δ →
    (∀ i,
      MemLp (OriginalCoulombForcingHasItsActualTwoWeakDerivatives.firstDuhamel V D i 1) 4
        ((volume : Measure OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4).restrict K) ∧
      Tendsto (fun n => cutNorm K 4 (fun x =>
        OriginalCoulombForcingAtomsCarryTheirActualL2Jets.hol1 (U n) i 1 x -
        OriginalCoulombForcingHasItsActualTwoWeakDerivatives.firstDuhamel V D i 1 x))
        atTop (nhds 0)) ∧
    ∀ i j,
      MemLp (OriginalCoulombForcingHasItsActualTwoWeakDerivatives.secondDuhamel V D H i j 1) 2
        ((volume : Measure OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4).restrict K) ∧
      Tendsto (fun n => cutNorm K 2 (fun x =>
        OriginalCoulombForcingAtomsCarryTheirActualL2Jets.hol2 (U n) i j 1 x -
        OriginalCoulombForcingHasItsActualTwoWeakDerivatives.secondDuhamel V D H i j 1 x))
        atTop (nhds 0) := by
  intro K A U V D H δ hK hApp
  have : IsFiniteMeasure ((volume : Measure E4).restrict K) := restrict_isFinite hK
  have : IsFiniteMeasure (jointVolume K) := jointVolume_isFinite hK
  rcases hApp with ⟨hVCont, hVUni, hUn, hδ, hD, hH⟩
  have hδE : Tendsto (fun n => (δ n : ℝ≥0∞)) atTop (𝓝 0) := by
    change Tendsto (ENNReal.ofNNReal ∘ δ) atTop (𝓝 0)
    simpa only [ENNReal.coe_zero] using (ENNReal.continuous_coe.tendsto 0).comp hδ
  have h1Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hFirstConv : ∀ i,
      MemLp (firstDuhamel V D i 1) 4 ((volume : Measure E4).restrict K) ∧
      Tendsto (fun n => cutNorm K 4 (fun x => hol1 (U n) i 1 x - firstDuhamel V D i 1 x))
        atTop (𝓝 0) ∧
      Tendsto (fun n => jointNorm K 4 (fun t x =>
        firstDuhamel (U n) (gen1 (A n)) i t x - firstDuhamel V D i t x)) atTop (𝓝 0) := by
    intro i
    have hDMem := (hD i).1
    have hV1Mem := (firstDuhamel_memLp_and_bound hK hVCont hVUni i (Or.inr rfl) hDMem).1 1 h1Icc
    have hRHS : Tendsto (fun n =>
        jointNorm K 4 (fun s x => gen1 (A n) i s x - D i s x) +
          (2 : ℝ≥0∞) * (δ n) * jointNorm K 4 (D i)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => (2 : ℝ≥0∞) * (δ n) * jointNorm K 4 (D i)) atTop (𝓝 0) := by
        have h2a : Tendsto (fun n => (2 : ℝ≥0∞) * (δ n : ℝ≥0∞)) atTop (𝓝 0) := by
          simpa only [mul_zero] using ENNReal.Tendsto.const_mul hδE (a := (2 : ℝ≥0∞)) (Or.inr (by simp))
        exact ennreal_mul_const_tendsto_zero h2a hDMem.eLpNorm_lt_top.ne
      simpa only [add_zero] using (hD i).2.add h2
    have hEst : ∀ n,
        cutNorm K 4 (fun x => hol1 (U n) i 1 x - firstDuhamel V D i 1 x) ≤
          jointNorm K 4 (fun s x => gen1 (A n) i s x - D i s x) +
            (2 : ℝ≥0∞) * (δ n) * jointNorm K 4 (D i) ∧
        jointNorm K 4 (fun t x => firstDuhamel (U n) (gen1 (A n)) i t x - firstDuhamel V D i t x) ≤
          jointNorm K 4 (fun s x => gen1 (A n) i s x - D i s x) +
            (2 : ℝ≥0∞) * (δ n) * jointNorm K 4 (D i) := by
      intro n
      have hGen1Mem : MemLp (fun q : ℝ × E4 => gen1 (A n) i q.1 q.2) 4 (jointVolume K) :=
        continuous_memLp_joint hK (gen1_contDiff_joint (hUn n).2.1 i).continuous
      have hDiff := the_same_first_duhamel_has_its_endpoint_and_joint_difference
        K (U n) V (gen1 (A n)) D i 4 (δ n) hK (Or.inr rfl)
        (hUn n).1 hVCont (unitaryRows_to_unitaryOn K (hUn n).2.2.1) hVUni (hUn n).2.2.2
        hGen1Mem hDMem
      have hEq1 : (fun x => hol1 (U n) i 1 x - firstDuhamel V D i 1 x) =
          fun x => firstDuhamel (U n) (gen1 (A n)) i 1 x - firstDuhamel V D i 1 x := by
        funext x
        rw [OriginalCoulombForcingAtomsCarryTheirActualL2Jets.the_same_first_spatial_jet_is_the_actual_duhamel_integral
          (A n) (U n) (hUn n).2.1 1 h1Icc i x]
      rw [hEq1]
      exact ⟨hDiff.1 1 h1Icc, hDiff.2⟩
    exact ⟨hV1Mem.1,
      ennreal_tendsto_zero_of_le hRHS (fun n => (hEst n).1),
      ennreal_tendsto_zero_of_le hRHS (fun n => (hEst n).2)⟩
  refine ⟨fun i => ⟨(hFirstConv i).1, (hFirstConv i).2.1⟩, fun i j => ?_⟩
  have hDi := (hD i).1
  have hDj := (hD j).1
  have hHij := (hH i j).1
  have hSecV := secondDuhamel_end_memLp_and_bound hK hVCont hVUni i j hDi hDj hHij
  refine ⟨hSecV.1, ?_⟩
  let ZV : ℝ → E4 → Op := fun s x =>
    (H i j s x).comp (V s 0 x) +
      (D i s x).comp (firstDuhamel V D j s x) +
      (D j s x).comp (firstDuhamel V D i s x)
  obtain ⟨hZVMem, _⟩ := secondDuhamel_inner_memLp hK hVCont hVUni i j hDi hDj hHij
  have hPiV := (firstDuhamel_memLp_and_bound hK hVCont hVUni i (Or.inr rfl) hDi).2
  have hPjV := (firstDuhamel_memLp_and_bound hK hVCont hVUni j (Or.inr rfl) hDj).2
  let ZU : ℕ → ℝ → E4 → Op := fun n s x =>
    (gen2 (A n) i j s x).comp (U n s 0 x) +
      (gen1 (A n) i s x).comp (firstDuhamel (U n) (gen1 (A n)) j s x) +
      (gen1 (A n) j s x).comp (firstDuhamel (U n) (gen1 (A n)) i s x)
  have hZUMem : ∀ n, MemLp (fun q : ℝ × E4 => ZU n q.1 q.2) 2 (jointVolume K) := fun n =>
    (secondDuhamel_inner_memLp hK (hUn n).1 (unitaryRows_to_unitaryOn K (hUn n).2.2.1) i j
      (continuous_memLp_joint hK (gen1_contDiff_joint (hUn n).2.1 i).continuous)
      (continuous_memLp_joint hK (gen1_contDiff_joint (hUn n).2.1 j).continuous)
      (continuous_memLp_joint hK (gen2_contDiff_joint (hUn n).2.1 i j).continuous)).1
  have hOuter : ∀ n,
      cutNorm K 2 (fun x => hol2 (U n) i j 1 x - secondDuhamel V D H i j 1 x) ≤
        jointNorm K 2 (fun s x => ZU n s x - ZV s x) + (δ n : ℝ≥0∞) * jointNorm K 2 ZV := by
    intro n
    have hEq2 : (fun x => hol2 (U n) i j 1 x - secondDuhamel V D H i j 1 x) =
        fun x => secondDuhamel (U n) (gen1 (A n)) (gen2 (A n)) i j 1 x - secondDuhamel V D H i j 1 x := by
      funext x
      rw [OriginalCoulombForcingAtomsCarryTheirActualL2Jets.the_same_second_spatial_jet_is_the_actual_duhamel_integral
        (A n) (U n) (hUn n).2.1 1 h1Icc i j x]
    rw [hEq2]
    let Fn : ℝ → E4 → ℝ := fun s x => ‖ZU n s x - ZV s x‖ + (δ n : ℝ) * ‖ZV s x‖
    have hFnMem : MemLp (fun q : ℝ × E4 => Fn q.1 q.2) 2 (jointVolume K) :=
      ((hZUMem n).sub hZVMem).norm.add (hZVMem.norm.const_mul (δ n : ℝ))
    have hTn := (the_actual_time_averages_contract_the_physical_lp_norms K Fn 2 hK (Or.inl rfl) hFnMem).1 1 h1Icc
    have hAesmDiff : AEStronglyMeasurable
        (fun x => secondDuhamel (U n) (gen1 (A n)) (gen2 (A n)) i j 1 x - secondDuhamel V D H i j 1 x)
        ((volume : Measure E4).restrict K) :=
      (aesm_firstDuhamel_slice hK (hUn n).1 (hZUMem n).aestronglyMeasurable h1Icc).sub
        (aesm_firstDuhamel_slice hK hVCont hZVMem.aestronglyMeasurable h1Icc)
    have hSliceZU : ∀ᵐ x ∂((volume : Measure E4).restrict K), Integrable (fun s => ZU n s x) timeVolume :=
      ((hZUMem n).integrable (by norm_num)).prod_left_ae
    have hSliceZV : ∀ᵐ x ∂((volume : Measure E4).restrict K), Integrable (fun s => ZV s x) timeVolume :=
      (hZVMem.integrable (by norm_num)).prod_left_ae
    have hPt : ∀ᵐ x ∂((volume : Measure E4).restrict K),
        ‖secondDuhamel (U n) (gen1 (A n)) (gen2 (A n)) i j 1 x - secondDuhamel V D H i j 1 x‖ ≤
          ∫ s in Icc (0 : ℝ) 1, ‖Fn s x‖ := by
      filter_upwards [ae_restrict_mem hK.measurableSet, hSliceZU, hSliceZV] with x hx hxZU hxZV
      have hMap : Continuous (fun s : ℝ => (((1 : ℝ), s), x)) :=
        (continuous_const.prodMk continuous_id).prodMk continuous_const
      have hIntU : IntegrableOn (fun s => (U n 1 s x).comp (ZU n s x)) (Icc 0 1) := by
        refine hxZU.norm.mono'
          (comp_aesm (((hUn n).1.comp hMap.continuousOn (fun s hs => ⟨h1Icc, hs, hx⟩)).aestronglyMeasurable
            measurableSet_Icc) hxZU.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_right ((hUn n).2.2.1 1 h1Icc s hs x).1 (norm_nonneg _)).trans
            (le_of_eq (one_mul _)))
      have hIntV : IntegrableOn (fun s => (V 1 s x).comp (ZV s x)) (Icc 0 1) := by
        refine hxZV.norm.mono'
          (comp_aesm ((hVCont.comp hMap.continuousOn (fun s hs => ⟨h1Icc, hs, hx⟩)).aestronglyMeasurable
            measurableSet_Icc) hxZV.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_right (hVUni 1 h1Icc s hs x hx).1 (norm_nonneg _)).trans
            (le_of_eq (one_mul _)))
      have hIntFn : IntegrableOn (fun s => ‖Fn s x‖) (Icc 0 1) := by
        refine IntegrableOn.congr_fun ((hxZU.sub hxZV).norm.add (hxZV.norm.const_mul (δ n : ℝ)))
          (fun s _ => by
            have hFn0 : 0 ≤ Fn s x := by dsimp only [Fn]; positivity
            exact (Real.norm_of_nonneg hFn0).symm) measurableSet_Icc
      change ‖(∫ s in Icc (0 : ℝ) 1, (U n 1 s x).comp (ZU n s x)) -
        (∫ s in Icc (0 : ℝ) 1, (V 1 s x).comp (ZV s x))‖ ≤ _
      rw [← integral_sub hIntU hIntV]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on (hIntU.sub hIntV).norm hIntFn measurableSet_Icc fun s hs => ?_
      have hTele : (U n 1 s x).comp (ZU n s x) - (V 1 s x).comp (ZV s x) =
          (U n 1 s x).comp (ZU n s x - ZV s x) + (U n 1 s x - V 1 s x).comp (ZV s x) := by
        ext v
        simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
        exact (sub_add_sub_cancel _ _ _).symm
      rw [hTele, Real.norm_of_nonneg (by dsimp only [Fn]; positivity)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_right ((hUn n).2.2.1 1 h1Icc s hs x).1 (norm_nonneg _)).trans
            (le_of_eq (one_mul _)))
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right ((hUn n).2.2.2 1 h1Icc s hs x hx) (norm_nonneg _))
    have hFnBound : jointNorm K 2 Fn ≤
        jointNorm K 2 (fun s x => ZU n s x - ZV s x) + (δ n : ℝ≥0∞) * jointNorm K 2 ZV := by
      have h1 : jointNorm K 2 Fn ≤
          jointNorm K 2 (fun s x => ‖ZU n s x - ZV s x‖) +
          jointNorm K 2 (fun s x => (δ n : ℝ) • ‖ZV s x‖) :=
        jointNorm_add_le one_le_two_enn (fun s x => ‖ZU n s x - ZV s x‖)
          (fun s x => (δ n : ℝ) • ‖ZV s x‖)
      refine h1.trans (add_le_add (le_of_eq (eLpNorm_norm _ ((hZUMem n).sub hZVMem).aestronglyMeasurable)) ?_)
      change eLpNorm ((δ n : ℝ) • fun q : ℝ × E4 => ‖ZV q.1 q.2‖) 2 (jointVolume K) ≤ _
      rw [eLpNorm_const_smul, eLpNorm_norm _ hZVMem.aestronglyMeasurable,
        Real.enorm_eq_ofReal (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
      rfl
    exact (eLpNorm_mono_ae_real hAesmDiff hPt).trans (hTn.trans hFnBound)
  let B : ℕ → ℝ≥0∞ := fun n =>
    (jointNorm K 2 (fun s x => gen2 (A n) i j s x - H i j s x) + (δ n : ℝ≥0∞) * jointNorm K 2 (H i j)) +
    (jointNorm K 4 (fun s x => gen1 (A n) i s x - D i s x) *
      (jointNorm K 4 (fun s x => gen1 (A n) j s x - D j s x) + jointNorm K 4 (D j)) +
      jointNorm K 4 (D i) * jointNorm K 4 (fun s x =>
        firstDuhamel (U n) (gen1 (A n)) j s x - firstDuhamel V D j s x)) +
    (jointNorm K 4 (fun s x => gen1 (A n) j s x - D j s x) *
      (jointNorm K 4 (fun s x => gen1 (A n) i s x - D i s x) + jointNorm K 4 (D i)) +
      jointNorm K 4 (D j) * jointNorm K 4 (fun s x =>
        firstDuhamel (U n) (gen1 (A n)) i s x - firstDuhamel V D i s x)) +
    (δ n : ℝ≥0∞) * jointNorm K 2 ZV
  have hBZero : Tendsto B atTop (𝓝 0) := by
    have hT1 : Tendsto (fun n =>
        jointNorm K 2 (fun s x => gen2 (A n) i j s x - H i j s x) +
          (δ n : ℝ≥0∞) * jointNorm K 2 (H i j)) atTop (𝓝 0) := by
      simpa only [add_zero] using
        (hH i j).2.add
          (ennreal_mul_const_tendsto_zero (c := jointNorm K 2 (H i j)) hδE hHij.eLpNorm_lt_top.ne)
    have hT2a : Tendsto (fun n =>
        jointNorm K 4 (fun s x => gen1 (A n) i s x - D i s x) *
          (jointNorm K 4 (fun s x => gen1 (A n) j s x - D j s x) + jointNorm K 4 (D j)))
        atTop (𝓝 0) := by
      have hFac : Tendsto (fun n =>
          jointNorm K 4 (fun s x => gen1 (A n) j s x - D j s x) + jointNorm K 4 (D j))
          atTop (𝓝 (jointNorm K 4 (D j))) := by
        simpa only [zero_add] using (hD j).2.add tendsto_const_nhds
      simpa only [zero_mul] using
        ENNReal.Tendsto.mul (hD i).2 (Or.inr hDj.eLpNorm_lt_top.ne) hFac (Or.inr (by simp))
    have hT2b : Tendsto (fun n =>
        jointNorm K 4 (D i) * jointNorm K 4 (fun s x =>
          firstDuhamel (U n) (gen1 (A n)) j s x - firstDuhamel V D j s x)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul (hFirstConv j).2.2 (a := jointNorm K 4 (D i))
          (Or.inr hDi.eLpNorm_lt_top.ne)
    have hT3a : Tendsto (fun n =>
        jointNorm K 4 (fun s x => gen1 (A n) j s x - D j s x) *
          (jointNorm K 4 (fun s x => gen1 (A n) i s x - D i s x) + jointNorm K 4 (D i)))
        atTop (𝓝 0) := by
      have hFac : Tendsto (fun n =>
          jointNorm K 4 (fun s x => gen1 (A n) i s x - D i s x) + jointNorm K 4 (D i))
          atTop (𝓝 (jointNorm K 4 (D i))) := by
        simpa only [zero_add] using (hD i).2.add tendsto_const_nhds
      simpa only [zero_mul] using
        ENNReal.Tendsto.mul (hD j).2 (Or.inr hDi.eLpNorm_lt_top.ne) hFac (Or.inr (by simp))
    have hT3b : Tendsto (fun n =>
        jointNorm K 4 (D j) * jointNorm K 4 (fun s x =>
          firstDuhamel (U n) (gen1 (A n)) i s x - firstDuhamel V D i s x)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul (hFirstConv i).2.2 (a := jointNorm K 4 (D j))
          (Or.inr hDj.eLpNorm_lt_top.ne)
    have hT4 : Tendsto (fun n => (δ n : ℝ≥0∞) * jointNorm K 2 ZV) atTop (𝓝 0) :=
      ennreal_mul_const_tendsto_zero hδE hZVMem.eLpNorm_lt_top.ne
    have hT2 : Tendsto (fun n =>
        jointNorm K 4 (fun s x => gen1 (A n) i s x - D i s x) *
          (jointNorm K 4 (fun s x => gen1 (A n) j s x - D j s x) + jointNorm K 4 (D j)) +
        jointNorm K 4 (D i) * jointNorm K 4 (fun s x =>
          firstDuhamel (U n) (gen1 (A n)) j s x - firstDuhamel V D j s x)) atTop (𝓝 0) := by
      simpa only [add_zero] using hT2a.add hT2b
    have hT3 : Tendsto (fun n =>
        jointNorm K 4 (fun s x => gen1 (A n) j s x - D j s x) *
          (jointNorm K 4 (fun s x => gen1 (A n) i s x - D i s x) + jointNorm K 4 (D i)) +
        jointNorm K 4 (D j) * jointNorm K 4 (fun s x =>
          firstDuhamel (U n) (gen1 (A n)) i s x - firstDuhamel V D i s x)) atTop (𝓝 0) := by
      simpa only [add_zero] using hT3a.add hT3b
    simpa only [B, add_zero] using ((hT1.add hT2).add hT3).add hT4
  refine ennreal_tendsto_zero_of_le hBZero fun n => (hOuter n).trans (add_le_add ?_ le_rfl)
  have hGiMem : MemLp (fun q : ℝ × E4 => gen1 (A n) i q.1 q.2) 4 (jointVolume K) :=
    continuous_memLp_joint hK (gen1_contDiff_joint (hUn n).2.1 i).continuous
  have hGjMem : MemLp (fun q : ℝ × E4 => gen1 (A n) j q.1 q.2) 4 (jointVolume K) :=
    continuous_memLp_joint hK (gen1_contDiff_joint (hUn n).2.1 j).continuous
  have hG2Mem : MemLp (fun q : ℝ × E4 => gen2 (A n) i j q.1 q.2) 2 (jointVolume K) :=
    continuous_memLp_joint hK (gen2_contDiff_joint (hUn n).2.1 i j).continuous
  have hPiU := (firstDuhamel_memLp_and_bound hK (hUn n).1
    (unitaryRows_to_unitaryOn K (hUn n).2.2.1) i (Or.inr rfl) hGiMem).2
  have hPjU := (firstDuhamel_memLp_and_bound hK (hUn n).1
    (unitaryRows_to_unitaryOn K (hUn n).2.2.1) j (Or.inr rfl) hGjMem).2
  have hZSplit : (fun s x => ZU n s x - ZV s x) =
      fun s x =>
        (((gen2 (A n) i j s x).comp (U n s 0 x) - (H i j s x).comp (V s 0 x)) +
          ((gen1 (A n) i s x).comp (firstDuhamel (U n) (gen1 (A n)) j s x) -
            (D i s x).comp (firstDuhamel V D j s x))) +
        ((gen1 (A n) j s x).comp (firstDuhamel (U n) (gen1 (A n)) i s x) -
          (D j s x).comp (firstDuhamel V D i s x)) := by
    funext s x; simp only [ZU, ZV]; abel
  rw [hZSplit]
  have hStep1 :
      jointNorm K 2 (fun s x => (gen2 (A n) i j s x).comp (U n s 0 x) - (H i j s x).comp (V s 0 x)) ≤
        jointNorm K 2 (fun s x => gen2 (A n) i j s x - H i j s x) +
          (δ n : ℝ≥0∞) * jointNorm K 2 (H i j) := by
    have hAesm1 : AEStronglyMeasurable
        (fun q : ℝ × E4 => (gen2 (A n) i j q.1 q.2).comp (U n q.1 0 q.2) - (H i j q.1 q.2).comp (V q.1 0 q.2))
        (jointVolume K) :=
      (comp_aesm hG2Mem.aestronglyMeasurable (aesm_flow_zero hK (hUn n).1)).sub
        (comp_aesm hHij.aestronglyMeasurable (aesm_flow_zero hK hVCont))
    have hPt1 : ∀ᵐ q ∂(jointVolume K),
        ‖(gen2 (A n) i j q.1 q.2).comp (U n q.1 0 q.2) - (H i j q.1 q.2).comp (V q.1 0 q.2)‖ ≤
          ‖gen2 (A n) i j q.1 q.2 - H i j q.1 q.2‖ + (δ n : ℝ) * ‖H i j q.1 q.2‖ := by
      filter_upwards [jointVolume_ae_mem hK] with q hq
      have hTele : (gen2 (A n) i j q.1 q.2).comp (U n q.1 0 q.2) - (H i j q.1 q.2).comp (V q.1 0 q.2) =
          (gen2 (A n) i j q.1 q.2 - H i j q.1 q.2).comp (U n q.1 0 q.2) +
          (H i j q.1 q.2).comp (U n q.1 0 q.2 - V q.1 0 q.2) := by
        ext v
        simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
        exact (sub_add_sub_cancel _ _ _).symm
      rw [hTele]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_left ((hUn n).2.2.1 q.1 hq.1 q.1 (right_mem_Icc.2 hq.1.1) q.2).2
            (norm_nonneg _)).trans (le_of_eq (mul_one _)))
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_left ((hUn n).2.2.2 q.1 hq.1 0 ⟨le_rfl, hq.1.1⟩ q.2 hq.2)
            (norm_nonneg _)).trans (le_of_eq (mul_comm _ _)))
    have h1 : jointNorm K 2 (fun s x =>
          (gen2 (A n) i j s x).comp (U n s 0 x) - (H i j s x).comp (V s 0 x)) ≤
        eLpNorm (fun q : ℝ × E4 => ‖gen2 (A n) i j q.1 q.2 - H i j q.1 q.2‖) 2 (jointVolume K) +
        eLpNorm (fun q : ℝ × E4 => (δ n : ℝ) • ‖H i j q.1 q.2‖) 2 (jointVolume K) :=
      (eLpNorm_mono_ae_real hAesm1 hPt1).trans
        (eLpNorm_add_le (f := fun q : ℝ × E4 => ‖gen2 (A n) i j q.1 q.2 - H i j q.1 q.2‖)
          (g := fun q : ℝ × E4 => (δ n : ℝ) • ‖H i j q.1 q.2‖) one_le_two_enn)
    refine h1.trans (add_le_add (le_of_eq (eLpNorm_norm _ (hG2Mem.sub hHij).aestronglyMeasurable)) ?_)
    change eLpNorm ((δ n : ℝ) • fun q : ℝ × E4 => ‖H i j q.1 q.2‖) 2 (jointVolume K) ≤ _
    rw [eLpNorm_const_smul, eLpNorm_norm _ hHij.aestronglyMeasurable,
      Real.enorm_eq_ofReal (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    rfl
  have hStep2 :
      jointNorm K 2 (fun s x =>
          (gen1 (A n) i s x).comp (firstDuhamel (U n) (gen1 (A n)) j s x) -
            (D i s x).comp (firstDuhamel V D j s x)) ≤
        jointNorm K 4 (fun s x => gen1 (A n) i s x - D i s x) *
          (jointNorm K 4 (fun s x => gen1 (A n) j s x - D j s x) + jointNorm K 4 (D j)) +
        jointNorm K 4 (D i) * jointNorm K 4 (fun s x =>
          firstDuhamel (U n) (gen1 (A n)) j s x - firstDuhamel V D j s x) := by
    have hP4 := the_actual_ordered_mixed_products_have_their_l2_difference K
      (gen1 (A n) i) (D i) (firstDuhamel (U n) (gen1 (A n)) j) (firstDuhamel V D j)
      (by
        intro F hF
        simp only [mem_insert_iff, mem_singleton_iff] at hF
        rcases hF with rfl | rfl | rfl | rfl
        · exact hGiMem
        · exact hDi
        · exact hPjU.1
        · exact hPjV.1)
    have hPjBound : jointNorm K 4 (firstDuhamel (U n) (gen1 (A n)) j) ≤
        jointNorm K 4 (fun s x => gen1 (A n) j s x - D j s x) + jointNorm K 4 (D j) := by
      refine hPjU.2.trans ?_
      have h := jointNorm_add_le (K := K) one_le_four_enn (fun s x => gen1 (A n) j s x - D j s x) (D j)
      simpa only [sub_add_cancel] using h
    exact hP4.trans (add_le_add (mul_le_mul' le_rfl hPjBound) le_rfl)
  have hStep3 :
      jointNorm K 2 (fun s x =>
          (gen1 (A n) j s x).comp (firstDuhamel (U n) (gen1 (A n)) i s x) -
            (D j s x).comp (firstDuhamel V D i s x)) ≤
        jointNorm K 4 (fun s x => gen1 (A n) j s x - D j s x) *
          (jointNorm K 4 (fun s x => gen1 (A n) i s x - D i s x) + jointNorm K 4 (D i)) +
        jointNorm K 4 (D j) * jointNorm K 4 (fun s x =>
          firstDuhamel (U n) (gen1 (A n)) i s x - firstDuhamel V D i s x) := by
    have hP4 := the_actual_ordered_mixed_products_have_their_l2_difference K
      (gen1 (A n) j) (D j) (firstDuhamel (U n) (gen1 (A n)) i) (firstDuhamel V D i)
      (by
        intro F hF
        simp only [mem_insert_iff, mem_singleton_iff] at hF
        rcases hF with rfl | rfl | rfl | rfl
        · exact hGjMem
        · exact hDj
        · exact hPiU.1
        · exact hPiV.1)
    have hPiBound : jointNorm K 4 (firstDuhamel (U n) (gen1 (A n)) i) ≤
        jointNorm K 4 (fun s x => gen1 (A n) i s x - D i s x) + jointNorm K 4 (D i) := by
      refine hPiU.2.trans ?_
      have h := jointNorm_add_le (K := K) one_le_four_enn (fun s x => gen1 (A n) i s x - D i s x) (D i)
      simpa only [sub_add_cancel] using h
    exact hP4.trans (add_le_add (mul_le_mul' le_rfl hPiBound) le_rfl)
  have hTri1 : jointNorm K 2 (fun s x =>
        (((gen2 (A n) i j s x).comp (U n s 0 x) - (H i j s x).comp (V s 0 x)) +
          ((gen1 (A n) i s x).comp (firstDuhamel (U n) (gen1 (A n)) j s x) -
            (D i s x).comp (firstDuhamel V D j s x))) +
        ((gen1 (A n) j s x).comp (firstDuhamel (U n) (gen1 (A n)) i s x) -
          (D j s x).comp (firstDuhamel V D i s x))) ≤
      jointNorm K 2 (fun s x =>
        ((gen2 (A n) i j s x).comp (U n s 0 x) - (H i j s x).comp (V s 0 x)) +
        ((gen1 (A n) i s x).comp (firstDuhamel (U n) (gen1 (A n)) j s x) -
          (D i s x).comp (firstDuhamel V D j s x))) +
      jointNorm K 2 (fun s x =>
        (gen1 (A n) j s x).comp (firstDuhamel (U n) (gen1 (A n)) i s x) -
          (D j s x).comp (firstDuhamel V D i s x)) :=
    jointNorm_add_le one_le_two_enn
      (fun s x => ((gen2 (A n) i j s x).comp (U n s 0 x) - (H i j s x).comp (V s 0 x)) +
        ((gen1 (A n) i s x).comp (firstDuhamel (U n) (gen1 (A n)) j s x) -
          (D i s x).comp (firstDuhamel V D j s x)))
      (fun s x => (gen1 (A n) j s x).comp (firstDuhamel (U n) (gen1 (A n)) i s x) -
        (D j s x).comp (firstDuhamel V D i s x))
  have hTri2 : jointNorm K 2 (fun s x =>
        ((gen2 (A n) i j s x).comp (U n s 0 x) - (H i j s x).comp (V s 0 x)) +
        ((gen1 (A n) i s x).comp (firstDuhamel (U n) (gen1 (A n)) j s x) -
          (D i s x).comp (firstDuhamel V D j s x))) ≤
      jointNorm K 2 (fun s x => (gen2 (A n) i j s x).comp (U n s 0 x) - (H i j s x).comp (V s 0 x)) +
      jointNorm K 2 (fun s x =>
        (gen1 (A n) i s x).comp (firstDuhamel (U n) (gen1 (A n)) j s x) -
          (D i s x).comp (firstDuhamel V D j s x)) :=
    jointNorm_add_le one_le_two_enn
      (fun s x => (gen2 (A n) i j s x).comp (U n s 0 x) - (H i j s x).comp (V s 0 x))
      (fun s x => (gen1 (A n) i s x).comp (firstDuhamel (U n) (gen1 (A n)) j s x) -
        (D i s x).comp (firstDuhamel V D j s x))
  exact hTri1.trans (add_le_add (hTri2.trans (add_le_add hStep1 hStep2)) hStep3)

/-! Compact-support L² helpers and Theorem 6: Limit weak jets of the cut atom. -/

private theorem cut_zero_outside {K : Set E4} {χ : E4 → ℝ} {m : NNReal}
    (hCut : compactCutRows K χ m) :
    (∀ {x : E4}, x ∉ K → χ x = 0) ∧
    (∀ i {x : E4}, x ∉ K → cut1 χ i x = 0) ∧
    ∀ i j {x : E4}, x ∉ K → cut2 χ i j x = 0 := by
  refine ⟨fun hx => image_eq_zero_of_notMem_tsupport (fun hmem => hx (hCut.2.1 hmem)),
    fun i x hx => image_eq_zero_of_notMem_tsupport
      (fun hmem => hx (hCut.2.1 (tsupport_fderiv_apply_subset ℝ (basis i) hmem))),
    fun i j x hx => image_eq_zero_of_notMem_tsupport (fun hmem =>
      hx (hCut.2.1 ((tsupport_fderiv_apply_subset ℝ (basis i))
        (tsupport_fderiv_apply_subset ℝ (basis j) hmem))))⟩

private theorem memLp_of_restrict_and_zero_outside {K : Set E4} (hK : IsCompact K)
    {f : E4 → C4} (hRes : MemLp f 2 ((volume : Measure E4).restrict K))
    (hZero : ∀ x, x ∉ K → f x = 0) : MemLp f 2 (volume : Measure E4) := by
  have hInd : K.indicator f = f := by
    funext x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hZero x hx]
  have hAesm : AEStronglyMeasurable f (volume : Measure E4) := by
    rw [← hInd]
    exact (aestronglyMeasurable_indicator_iff hK.measurableSet).2 hRes.aestronglyMeasurable
  have hSupp : Function.support f ⊆ K := fun x hx => by
    by_contra hn; exact hx (hZero x hn)
  change eLpNorm f 2 (volume : Measure E4) < ⊤
  rw [← eLpNorm_restrict_eq_of_support_subset hAesm hSupp]
  exact hRes.eLpNorm_lt_top

private theorem cut_scalar_op_apply_memLp {K : Set E4} (hK : IsCompact K)
    {ψ : E4 → ℝ} {M : E4 → Op} (a : C4) {m : NNReal}
    (hψ : AEStronglyMeasurable ψ ((volume : Measure E4).restrict K))
    (hψB : ∀ x ∈ K, |ψ x| ≤ m)
    (hM : MemLp M 2 ((volume : Measure E4).restrict K)) :
    MemLp (fun x => ψ x • M x a) 2 ((volume : Measure E4).restrict K) ∧
    cutNorm K 2 (fun x => ψ x • M x a) ≤ ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 M := by
  let ev : Op →L[ℝ] C4 := (ContinuousLinearMap.apply ℂ C4 a).restrictScalars ℝ
  have hAesm : AEStronglyMeasurable (fun x => ψ x • M x a) ((volume : Measure E4).restrict K) :=
    hψ.smul (ev.continuous.comp_aestronglyMeasurable hM.aestronglyMeasurable)
  have hBound : cutNorm K 2 (fun x => ψ x • M x a) ≤ ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 M := by
    have hPt : ∀ᵐ x ∂((volume : Measure E4).restrict K), ‖ψ x • M x a‖ ≤ (‖a‖ * m) * ‖M x‖ := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      calc
        ‖ψ x • M x a‖ = |ψ x| * ‖M x a‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ (m : ℝ) * (‖M x‖ * ‖a‖) :=
          mul_le_mul (hψB x hx) ((M x).le_opNorm a) (norm_nonneg _) (NNReal.coe_nonneg m)
        _ = (‖a‖ * m) * ‖M x‖ := by ring
    calc
      cutNorm K 2 (fun x => ψ x • M x a)
          ≤ eLpNorm (fun x => (‖a‖ * (m : ℝ)) • ‖M x‖) 2 ((volume : Measure E4).restrict K) :=
            eLpNorm_mono_ae_real hAesm hPt
      _ = ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 M := by
            change eLpNorm ((‖a‖ * (m : ℝ)) • fun x => ‖M x‖) 2 ((volume : Measure E4).restrict K) = _
            rw [eLpNorm_const_smul, eLpNorm_norm _ hM.aestronglyMeasurable,
              Real.enorm_eq_ofReal (by positivity)]
            rfl
  exact ⟨lt_of_le_of_lt hBound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM.eLpNorm_lt_top), hBound⟩

private theorem cutNorm_two_le_four {K : Set E4} {f : E4 → Op}
    (hf : AEStronglyMeasurable f ((volume : Measure E4).restrict K)) :
    cutNorm K 2 f ≤ cutNorm K 4 f * ((volume : Measure E4) K) ^ (1 / (4 : ℝ)) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := 4) (by norm_num) hf
  simp only [Measure.restrict_apply_univ, ENNReal.toReal_ofNat] at h
  have hExp : (1 / (2 : ℝ) - 1 / (4 : ℝ)) = 1 / (4 : ℝ) := by norm_num
  rw [hExp] at h
  exact h

private theorem cutNorm_two_le_of_ae_bound {K : Set E4} {f : E4 → Op} {C : ℝ}
    (hC : 0 ≤ C) (hf : AEStronglyMeasurable f ((volume : Measure E4).restrict K))
    (hB : ∀ᵐ x ∂((volume : Measure E4).restrict K), ‖f x‖ ≤ C) :
    cutNorm K 2 f ≤ ENNReal.ofReal C * ((volume : Measure E4) K) ^ (1 / (2 : ℝ)) := by
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by simp
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hC_aesm : AEStronglyMeasurable (fun _ : E4 => C) ((volume : Measure E4).restrict K) :=
    aestronglyMeasurable_const
  calc
    cutNorm K 2 f ≤ eLpNorm (fun _ : E4 => C) 2 ((volume : Measure E4).restrict K) :=
      eLpNorm_mono_ae_real hf hB
    _ = (∫⁻ _ : E4, ‖C‖ₑ ^ (2 : ℝ) ∂((volume : Measure E4).restrict K)) ^ (1 / (2 : ℝ)) := by
      rw [eLpNorm_eq_eLpNorm' h20 h2t hC_aesm, eLpNorm'_eq_lintegral_enorm]
      simp only [ENNReal.toReal_ofNat]
    _ = (ENNReal.ofReal C ^ (2 : ℝ) * (volume : Measure E4) K) ^ (1 / (2 : ℝ)) := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.enorm_eq_ofReal hC]
    _ = ENNReal.ofReal C * ((volume : Measure E4) K) ^ (1 / (2 : ℝ)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
      have hTwo : (2 : ℝ) * (1 / (2 : ℝ)) = 1 := by norm_num
      rw [hTwo, ENNReal.rpow_one]

private theorem lp_dist_eq_cutNorm {K : Set E4}
    {u v : L} {f g : E4 → C4}
    (hu : (fun x => u x) =ᵐ[volume] f) (hv : (fun x => v x) =ᵐ[volume] g)
    (hf0 : ∀ x, x ∉ K → f x = 0) (hg0 : ∀ x, x ∉ K → g x = 0) :
    ‖u - v‖ = (cutNorm K 2 (fun x => f x - g x)).toReal := by
  have hDiffAe : (fun x : E4 => (u - v : L) x) =ᵐ[volume] fun x => f x - g x := by
    filter_upwards [Lp.coeFn_sub u v, hu, hv] with x hsub hfu hgv
    rw [hsub, Pi.sub_apply, hfu, hgv]
  have hSupp : Function.support (fun x => f x - g x) ⊆ K := fun x hx => by
    by_contra hn
    exact hx (by simp [hf0 x hn, hg0 x hn])
  have hAesm : AEStronglyMeasurable (fun x => f x - g x) volume :=
    (Lp.aestronglyMeasurable (u - v)).congr hDiffAe
  rw [Lp.norm_def, eLpNorm_congr_ae hDiffAe,
    ← eLpNorm_restrict_eq_of_support_subset hAesm hSupp]
  rfl

private theorem exist_smooth_atom_bounds {K : Set E4} (hK : IsCompact K)
    {A : Generator} {U : Propagator} {χ : E4 → ℝ} {m : NNReal}
    (hLoop : loopRows A U) (hCut : compactCutRows K χ m) :
    ∃ d h : ℝ, OriginalCoulombForcingAtomsCarryTheirActualL2Jets.atomBounds K χ A m m m d h := by
  have hCpt : IsCompact (Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  have hB1 : ∀ i : Fin 4, ∃ C : ℝ, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ K, ‖gen1 A i q.1 q.2‖ ≤ C := fun i =>
    hCpt.exists_bound_of_continuousOn (gen1_contDiff_joint hLoop i).continuous.continuousOn
  have hB2 : ∀ i j : Fin 4, ∃ C : ℝ, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ K, ‖gen2 A i j q.1 q.2‖ ≤ C :=
    fun i j => hCpt.exists_bound_of_continuousOn
      (gen2_contDiff_joint hLoop i j).continuous.continuousOn
  choose C1 hC1 using hB1
  choose C2 hC2 using hB2
  refine ⟨∑ i : Fin 4, max (C1 i) 0, ∑ i : Fin 4, ∑ j : Fin 4, max (C2 i j) 0,
    NNReal.coe_nonneg m, NNReal.coe_nonneg m, NNReal.coe_nonneg m,
    Finset.sum_nonneg fun i _ => le_max_right _ _,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => le_max_right _ _,
    fun x hx => ⟨(hCut.2.2 x hx).1, (hCut.2.2 x hx).2.1, (hCut.2.2 x hx).2.2, fun s hs => ⟨fun i => ?_, fun i j => ?_⟩⟩⟩
  · exact (hC1 i (s, x) ⟨hs, hx⟩).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun k _ => le_max_right (C1 k) 0) (Finset.mem_univ i)))
  · exact (hC2 i j (s, x) ⟨hs, hx⟩).trans ((le_max_left _ _).trans
      ((Finset.single_le_sum (fun l _ => le_max_right (C2 i l) 0) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => le_max_right (C2 k l) 0)
          (Finset.mem_univ i))))

theorem the_same_cut_atom_has_its_actual_limit_weak_jets :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4)
    (χ : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → ℝ)
    (a : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.C4) (m : NNReal)
    (A : ℕ → OriginalCoulombForcingAtomsCarryTheirActualL2Jets.Generator)
    (U : ℕ → OriginalCoulombForcingAtomsCarryTheirActualL2Jets.Propagator)
    (V : OriginalCoulombForcingAtomsCarryTheirActualL2Jets.Propagator)
    (D : D1) (H : D2) (δ : ℕ → NNReal),
    IsCompact K → compactCutRows K χ m → sameCutApproximation K A U V D H δ →
    ∃ (v : L) (G : Fin 4 → L) (Q : Fin 4 → Fin 4 → L)
      (vₙ : ℕ → L) (Gₙ : ℕ → Fin 4 → L) (Qₙ : ℕ → Fin 4 → Fin 4 → L),
      sameAtomJets K χ V D H a v G Q ∧
      (∀ n, (fun x : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 => vₙ n x) =ᵐ[volume]
          OriginalCoulombForcingAtomsCarryTheirActualL2Jets.atom χ (U n) a ∧
        (∀ i, (fun x : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 => Gₙ n i x) =ᵐ[volume]
          OriginalCoulombForcingAtomsCarryTheirActualL2Jets.atom1 χ (U n) a i) ∧
        ∀ i j, (fun x : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 => Qₙ n i j x) =ᵐ[volume]
          OriginalCoulombForcingAtomsCarryTheirActualL2Jets.atom2 χ (U n) a i j) ∧
      Tendsto vₙ atTop (nhds v) ∧ (∀ i, Tendsto (fun n => Gₙ n i) atTop (nhds (G i))) ∧
      ∀ i j, Tendsto (fun n => Qₙ n i j) atTop (nhds (Q i j)) := by
  intro K χ a m A U V D H δ hK hCut hApp
  have : IsFiniteMeasure ((volume : Measure E4).restrict K) := restrict_isFinite hK
  obtain ⟨hDuh1, hDuh2⟩ := the_same_first_and_second_duhamel_rows_converge K A U V D H δ hK hApp
  rcases hApp with ⟨hVCont, hVUni, hUn, hδ, _, _⟩
  obtain ⟨hχ0, hC1_0, hC2_0⟩ := cut_zero_outside hCut
  have h1Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hδE : Tendsto (fun n => (δ n : ℝ≥0∞)) atTop (𝓝 0) := by
    change Tendsto (ENNReal.ofNNReal ∘ δ) atTop (𝓝 0)
    simpa only [ENNReal.coe_zero] using (ENNReal.continuous_coe.tendsto 0).comp hδ
  have hExN : ∀ n, ∃ (vn : L) (Gn : Fin 4 → L) (Qn : Fin 4 → Fin 4 → L),
      (fun x : E4 => vn x) =ᵐ[volume] atom χ (U n) a ∧
      (∀ i, (fun x : E4 => Gn i x) =ᵐ[volume] atom1 χ (U n) a i ∧ firstWeakJet vn (Gn i) i) ∧
      ∀ i j, (fun x : E4 => Qn i j x) =ᵐ[volume] atom2 χ (U n) a i j ∧
        firstWeakJet (Gn i) (Qn i j) j := by
    intro n
    obtain ⟨dn, hn, hBnds⟩ := exist_smooth_atom_bounds hK (hUn n).2.1 hCut
    obtain ⟨vn, Gn, Qn, hvn, _, hGn, hQn⟩ :=
      OriginalCoulombForcingAtomsCarryTheirActualL2Jets.the_actual_cut_atom_has_its_compact_l2_weak_jets
        K (A n) (U n) χ a m m m dn hn (hUn n).2.1 (hUn n).2.2.1 hCut.1 hK hCut.2.1 hBnds
    exact ⟨vn, Gn, Qn, hvn, fun i => ⟨(hGn i).1, (hGn i).2.2⟩,
      fun i j => ⟨(hQn i j).1, (hQn i j).2.2⟩⟩
  let vₙ : ℕ → L := fun n => Classical.choose (hExN n)
  have hvₙSpec := fun n => Classical.choose_spec (hExN n)
  let Gₙ : ℕ → Fin 4 → L := fun n => Classical.choose (hvₙSpec n)
  have hGₙSpec := fun n => Classical.choose_spec (hvₙSpec n)
  let Qₙ : ℕ → Fin 4 → Fin 4 → L := fun n => Classical.choose (hGₙSpec n)
  have hQₙSpec := fun n => Classical.choose_spec (hGₙSpec n)
  have hV10Mem : MemLp (fun x : E4 => V 1 0 x) 2 ((volume : Measure E4).restrict K) := by
    refine MemLp.of_bound (aesm_flow_end_one hK hVCont) 1 ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (hVUni 1 h1Icc 1 h1Icc x hx).2
  have hCut1Cont : ∀ i, ContDiff ℝ ∞ (cut1 χ i) := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (basis i)).contDiff.comp (hCut.1.fderiv_right (by simp))
  have hCut2Cont : ∀ i j, ContDiff ℝ ∞ (cut2 χ i j) := fun i j =>
    (ContinuousLinearMap.apply ℝ ℝ (basis j)).contDiff.comp ((hCut1Cont i).fderiv_right (by simp))
  have hAtomVMem : MemLp (atom χ V a) 2 volume :=
    memLp_of_restrict_and_zero_outside hK
      (cut_scalar_op_apply_memLp hK a hCut.1.continuous.aestronglyMeasurable
        (fun x hx => (hCut.2.2 x hx).1) hV10Mem).1
      (fun x hx => by simp [atom, hχ0 hx])
  have hFirstMem : ∀ i, MemLp (cutFirstRow χ V D a i) 2 volume := fun i => by
    have hT1 := (cut_scalar_op_apply_memLp hK a (hCut1Cont i).continuous.aestronglyMeasurable
      (fun x hx => (hCut.2.2 x hx).2.1 i) hV10Mem).1
    have hT2 := (cut_scalar_op_apply_memLp hK a hCut.1.continuous.aestronglyMeasurable
      (fun x hx => (hCut.2.2 x hx).1) ((hDuh1 i).1.mono_exponent (by norm_num))).1
    exact memLp_of_restrict_and_zero_outside hK (hT1.add hT2)
      (fun x hx => by simp [cutFirstRow, hχ0 hx, hC1_0 i hx])
  have hSecondMem : ∀ i j, MemLp (cutSecondRow χ V D H a i j) 2 volume := fun i j => by
    have hT1 := (cut_scalar_op_apply_memLp hK a (hCut2Cont i j).continuous.aestronglyMeasurable
      (fun x hx => (hCut.2.2 x hx).2.2 i j) hV10Mem).1
    have hT2 := (cut_scalar_op_apply_memLp hK a (hCut1Cont i).continuous.aestronglyMeasurable
      (fun x hx => (hCut.2.2 x hx).2.1 i) ((hDuh1 j).1.mono_exponent (by norm_num))).1
    have hT3 := (cut_scalar_op_apply_memLp hK a (hCut1Cont j).continuous.aestronglyMeasurable
      (fun x hx => (hCut.2.2 x hx).2.1 j) ((hDuh1 i).1.mono_exponent (by norm_num))).1
    have hT4 := (cut_scalar_op_apply_memLp hK a hCut.1.continuous.aestronglyMeasurable
      (fun x hx => (hCut.2.2 x hx).1) (hDuh2 i j).1).1
    exact memLp_of_restrict_and_zero_outside hK (((hT1.add hT2).add hT3).add hT4)
      (fun x hx => by simp [cutSecondRow, hχ0 hx, hC1_0 i hx, hC1_0 j hx, hC2_0 i j hx])
  let v : L := hAtomVMem.toLp (atom χ V a)
  let G : Fin 4 → L := fun i => (hFirstMem i).toLp (cutFirstRow χ V D a i)
  let Q : Fin 4 → Fin 4 → L := fun i j => (hSecondMem i j).toLp (cutSecondRow χ V D H a i j)
  have hVolFin : ((volume : Measure E4) K) ≠ ⊤ := hK.measure_lt_top.ne
  have hVolHalf : ((volume : Measure E4) K) ^ (1 / (2 : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hVolFin
  have hVolQuarter : ((volume : Measure E4) K) ^ (1 / (4 : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hVolFin
  have hFlowDiffTendsto : Tendsto (fun n => cutNorm K 2 (fun x => U n 1 0 x - V 1 0 x)) atTop (𝓝 0) := by
    have hLim : Tendsto (fun n => (δ n : ℝ≥0∞) * ((volume : Measure E4) K) ^ (1 / (2 : ℝ))) atTop (𝓝 0) :=
      ennreal_mul_const_tendsto_zero hδE hVolHalf
    refine ennreal_tendsto_zero_of_le hLim fun n => ?_
    have hAesm : AEStronglyMeasurable (fun x => U n 1 0 x - V 1 0 x) ((volume : Measure E4).restrict K) :=
      (aesm_flow_end_one hK (hUn n).1).sub (aesm_flow_end_one hK hVCont)
    have hB := cutNorm_two_le_of_ae_bound (NNReal.coe_nonneg (δ n)) hAesm (by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact (hUn n).2.2.2 1 h1Icc 0 ⟨le_rfl, zero_le_one⟩ x hx)
    rw [ENNReal.ofReal_coe_nnreal] at hB
    exact hB
  have hHol1Tendsto2 : ∀ i,
      Tendsto (fun n => cutNorm K 2 (fun x => hol1 (U n) i 1 x - firstDuhamel V D i 1 x)) atTop (𝓝 0) := by
    intro i
    have hLim := ennreal_mul_const_tendsto_zero (hDuh1 i).2 hVolQuarter
    refine ennreal_tendsto_zero_of_le hLim fun n => ?_
    have hH1Cont : Continuous (fun x => hol1 (U n) i 1 x) :=
      ((joint_space_deriv_contDiff_op (hUn n).2.1.2.1 (basis i)).comp
        (contDiff_const.prodMk contDiff_id)).continuous
    exact cutNorm_two_le_four (hH1Cont.aestronglyMeasurable.sub (hDuh1 i).1.aestronglyMeasurable)
  have hLimV : Tendsto vₙ atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hE : Tendsto (fun n => cutNorm K 2 (fun x => atom χ (U n) a x - atom χ V a x)) atTop (𝓝 0) := by
      have hLim : Tendsto (fun n =>
          ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 (fun x => U n 1 0 x - V 1 0 x)) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul hFlowDiffTendsto (a := ENNReal.ofReal (‖a‖ * m))
            (Or.inr ENNReal.ofReal_ne_top)
      refine ennreal_tendsto_zero_of_le hLim fun n => ?_
      have hEq : (fun x => atom χ (U n) a x - atom χ V a x) =
          fun x => χ x • (U n 1 0 x - V 1 0 x) a := by
        funext x; simp [atom, smul_sub]
      rw [hEq]
      have hFlowMem : MemLp (fun x => U n 1 0 x - V 1 0 x) 2 ((volume : Measure E4).restrict K) := by
        refine MemLp.of_bound ((aesm_flow_end_one hK (hUn n).1).sub (aesm_flow_end_one hK hVCont)) (δ n : ℝ) ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        exact (hUn n).2.2.2 1 h1Icc 0 ⟨le_rfl, zero_le_one⟩ x hx
      exact (cut_scalar_op_apply_memLp hK a hCut.1.continuous.aestronglyMeasurable
        (fun x hx => (hCut.2.2 x hx).1) hFlowMem).2
    have hToReal : Tendsto (fun n => (cutNorm K 2 (fun x => atom χ (U n) a x - atom χ V a x)).toReal)
        atTop (𝓝 0) := by
      change Tendsto (ENNReal.toReal ∘ fun n => cutNorm K 2 (fun x => atom χ (U n) a x - atom χ V a x))
        atTop (𝓝 0)
      simpa only [ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE
    exact hToReal.congr fun n =>
      (lp_dist_eq_cutNorm (hQₙSpec n).1 hAtomVMem.coeFn_toLp
        (fun x hx => by simp [atom, hχ0 hx]) (fun x hx => by simp [atom, hχ0 hx])).symm
  have hLimG : ∀ i, Tendsto (fun n => Gₙ n i) atTop (𝓝 (G i)) := by
    intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hE : Tendsto (fun n => cutNorm K 2 (fun x => atom1 χ (U n) a i x - cutFirstRow χ V D a i x))
        atTop (𝓝 0) := by
      have hLim1 : Tendsto (fun n =>
          ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 (fun x => U n 1 0 x - V 1 0 x)) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul hFlowDiffTendsto (a := ENNReal.ofReal (‖a‖ * m))
            (Or.inr ENNReal.ofReal_ne_top)
      have hLim2 : Tendsto (fun n =>
          ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 (fun x => hol1 (U n) i 1 x - firstDuhamel V D i 1 x))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul (hHol1Tendsto2 i) (a := ENNReal.ofReal (‖a‖ * m))
            (Or.inr ENNReal.ofReal_ne_top)
      have hLim : Tendsto (fun n =>
          ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 (fun x => U n 1 0 x - V 1 0 x) +
          ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 (fun x => hol1 (U n) i 1 x - firstDuhamel V D i 1 x))
          atTop (𝓝 0) := by simpa only [add_zero] using hLim1.add hLim2
      refine ennreal_tendsto_zero_of_le hLim fun n => ?_
      have hEq : (fun x => atom1 χ (U n) a i x - cutFirstRow χ V D a i x) =
          (fun x => cut1 χ i x • (U n 1 0 x - V 1 0 x) a) +
          (fun x => χ x • (hol1 (U n) i 1 x - firstDuhamel V D i 1 x) a) := by
        funext x
        simp only [Pi.add_apply, atom1, cutFirstRow, sub_apply, smul_sub]
        rw [add_sub_add_comm]
      rw [hEq]
      have hFlowMem : MemLp (fun x => U n 1 0 x - V 1 0 x) 2 ((volume : Measure E4).restrict K) := by
        refine MemLp.of_bound ((aesm_flow_end_one hK (hUn n).1).sub (aesm_flow_end_one hK hVCont)) (δ n : ℝ) ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        exact (hUn n).2.2.2 1 h1Icc 0 ⟨le_rfl, zero_le_one⟩ x hx
      have hH1Mem : MemLp (fun x => hol1 (U n) i 1 x - firstDuhamel V D i 1 x) 2
          ((volume : Measure E4).restrict K) := by
        have hH1C : Continuous (fun x => hol1 (U n) i 1 x) :=
          ((joint_space_deriv_contDiff_op (hUn n).2.1.2.1 (basis i)).comp
            (contDiff_const.prodMk contDiff_id)).continuous
        obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hH1C.continuousOn
        have h1 : MemLp (fun x => hol1 (U n) i 1 x) 2 ((volume : Measure E4).restrict K) :=
          MemLp.of_bound hH1C.aestronglyMeasurable C
            (by filter_upwards [ae_restrict_mem hK.measurableSet] with x hx; exact hC x hx)
        exact h1.sub ((hDuh1 i).1.mono_exponent (by norm_num))
      exact (eLpNorm_add_le (by norm_num)).trans (add_le_add
        (cut_scalar_op_apply_memLp hK a (hCut1Cont i).continuous.aestronglyMeasurable
          (fun x hx => (hCut.2.2 x hx).2.1 i) hFlowMem).2
        (cut_scalar_op_apply_memLp hK a hCut.1.continuous.aestronglyMeasurable
          (fun x hx => (hCut.2.2 x hx).1) hH1Mem).2)
    have hToReal : Tendsto (fun n =>
        (cutNorm K 2 (fun x => atom1 χ (U n) a i x - cutFirstRow χ V D a i x)).toReal)
        atTop (𝓝 0) := by
      change Tendsto (ENNReal.toReal ∘ fun n =>
        cutNorm K 2 (fun x => atom1 χ (U n) a i x - cutFirstRow χ V D a i x)) atTop (𝓝 0)
      simpa only [ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE
    exact hToReal.congr fun n =>
      (lp_dist_eq_cutNorm ((hQₙSpec n).2.1 i).1 (hFirstMem i).coeFn_toLp
        (fun x hx => by simp [atom1, hχ0 hx, hC1_0 i hx])
        (fun x hx => by simp [cutFirstRow, hχ0 hx, hC1_0 i hx])).symm
  have hLimQ : ∀ i j, Tendsto (fun n => Qₙ n i j) atTop (𝓝 (Q i j)) := by
    intro i j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hE : Tendsto (fun n => cutNorm K 2 (fun x => atom2 χ (U n) a i j x - cutSecondRow χ V D H a i j x))
        atTop (𝓝 0) := by
      have hL1 : Tendsto (fun n =>
          ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 (fun x => U n 1 0 x - V 1 0 x)) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul hFlowDiffTendsto (a := ENNReal.ofReal (‖a‖ * m))
            (Or.inr ENNReal.ofReal_ne_top)
      have hL2 : Tendsto (fun n =>
          ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 (fun x => hol1 (U n) j 1 x - firstDuhamel V D j 1 x))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul (hHol1Tendsto2 j) (a := ENNReal.ofReal (‖a‖ * m))
            (Or.inr ENNReal.ofReal_ne_top)
      have hL3 : Tendsto (fun n =>
          ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 (fun x => hol1 (U n) i 1 x - firstDuhamel V D i 1 x))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul (hHol1Tendsto2 i) (a := ENNReal.ofReal (‖a‖ * m))
            (Or.inr ENNReal.ofReal_ne_top)
      have hL4 : Tendsto (fun n =>
          ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 (fun x => hol2 (U n) i j 1 x - secondDuhamel V D H i j 1 x))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul (hDuh2 i j).2 (a := ENNReal.ofReal (‖a‖ * m))
            (Or.inr ENNReal.ofReal_ne_top)
      have hLim : Tendsto (fun n =>
          ((ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 (fun x => U n 1 0 x - V 1 0 x) +
            ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 (fun x => hol1 (U n) j 1 x - firstDuhamel V D j 1 x)) +
            ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 (fun x => hol1 (U n) i 1 x - firstDuhamel V D i 1 x)) +
            ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 (fun x => hol2 (U n) i j 1 x - secondDuhamel V D H i j 1 x))
          atTop (𝓝 0) := by simpa only [add_zero] using ((hL1.add hL2).add hL3).add hL4
      refine ennreal_tendsto_zero_of_le hLim fun n => ?_
      have hEq : (fun x => atom2 χ (U n) a i j x - cutSecondRow χ V D H a i j x) =
          (((fun x => cut2 χ i j x • (U n 1 0 x - V 1 0 x) a) +
            (fun x => cut1 χ i x • (hol1 (U n) j 1 x - firstDuhamel V D j 1 x) a)) +
            (fun x => cut1 χ j x • (hol1 (U n) i 1 x - firstDuhamel V D i 1 x) a)) +
            (fun x => χ x • (hol2 (U n) i j 1 x - secondDuhamel V D H i j 1 x) a) := by
        funext x
        simp only [Pi.add_apply, atom2, cutSecondRow, sub_apply, smul_sub]
        rw [add_sub_add_comm, add_sub_add_comm, add_sub_add_comm]
      rw [hEq]
      have hFlowMem : MemLp (fun x => U n 1 0 x - V 1 0 x) 2 ((volume : Measure E4).restrict K) := by
        refine MemLp.of_bound ((aesm_flow_end_one hK (hUn n).1).sub (aesm_flow_end_one hK hVCont)) (δ n : ℝ) ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        exact (hUn n).2.2.2 1 h1Icc 0 ⟨le_rfl, zero_le_one⟩ x hx
      have hH1Mem : ∀ k : Fin 4,
          MemLp (fun x => hol1 (U n) k 1 x - firstDuhamel V D k 1 x) 2
            ((volume : Measure E4).restrict K) := fun k => by
        have hH1C : Continuous (fun x => hol1 (U n) k 1 x) :=
          ((joint_space_deriv_contDiff_op (hUn n).2.1.2.1 (basis k)).comp
            (contDiff_const.prodMk contDiff_id)).continuous
        obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hH1C.continuousOn
        have h1 : MemLp (fun x => hol1 (U n) k 1 x) 2 ((volume : Measure E4).restrict K) :=
          MemLp.of_bound hH1C.aestronglyMeasurable C
            (by filter_upwards [ae_restrict_mem hK.measurableSet] with x hx; exact hC x hx)
        exact h1.sub ((hDuh1 k).1.mono_exponent (by norm_num))
      have hH2Mem : MemLp (fun x => hol2 (U n) i j 1 x - secondDuhamel V D H i j 1 x) 2
          ((volume : Measure E4).restrict K) := by
        have hH2C : Continuous (fun x => hol2 (U n) i j 1 x) :=
          ((joint_space_deriv_contDiff_op
            (joint_space_deriv_contDiff_op (hUn n).2.1.2.1 (basis i)) (basis j)).comp
            (contDiff_const.prodMk contDiff_id)).continuous
        obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hH2C.continuousOn
        have h1 : MemLp (fun x => hol2 (U n) i j 1 x) 2 ((volume : Measure E4).restrict K) :=
          MemLp.of_bound hH2C.aestronglyMeasurable C
            (by filter_upwards [ae_restrict_mem hK.measurableSet] with x hx; exact hC x hx)
        exact h1.sub (hDuh2 i j).1
      have hA1 : cutNorm K 2 (fun x => cut2 χ i j x • (U n 1 0 x - V 1 0 x) a) ≤
          ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 (fun x => U n 1 0 x - V 1 0 x) :=
        (cut_scalar_op_apply_memLp hK a (hCut2Cont i j).continuous.aestronglyMeasurable
          (fun x hx => (hCut.2.2 x hx).2.2 i j) hFlowMem).2
      have hA2 : cutNorm K 2 (fun x => cut1 χ i x • (hol1 (U n) j 1 x - firstDuhamel V D j 1 x) a) ≤
          ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 (fun x => hol1 (U n) j 1 x - firstDuhamel V D j 1 x) :=
        (cut_scalar_op_apply_memLp hK a (hCut1Cont i).continuous.aestronglyMeasurable
          (fun x hx => (hCut.2.2 x hx).2.1 i) (hH1Mem j)).2
      have hA3 : cutNorm K 2 (fun x => cut1 χ j x • (hol1 (U n) i 1 x - firstDuhamel V D i 1 x) a) ≤
          ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 (fun x => hol1 (U n) i 1 x - firstDuhamel V D i 1 x) :=
        (cut_scalar_op_apply_memLp hK a (hCut1Cont j).continuous.aestronglyMeasurable
          (fun x hx => (hCut.2.2 x hx).2.1 j) (hH1Mem i)).2
      have hA4 : cutNorm K 2 (fun x => χ x • (hol2 (U n) i j 1 x - secondDuhamel V D H i j 1 x) a) ≤
          ENNReal.ofReal (‖a‖ * m) * cutNorm K 2 (fun x => hol2 (U n) i j 1 x - secondDuhamel V D H i j 1 x) :=
        (cut_scalar_op_apply_memLp hK a hCut.1.continuous.aestronglyMeasurable
          (fun x hx => (hCut.2.2 x hx).1) hH2Mem).2
      exact (eLpNorm_add_le (by norm_num)).trans
        (add_le_add ((eLpNorm_add_le (by norm_num)).trans
          (add_le_add ((eLpNorm_add_le (by norm_num)).trans (add_le_add hA1 hA2)) hA3)) hA4)
    have hToReal : Tendsto (fun n =>
        (cutNorm K 2 (fun x => atom2 χ (U n) a i j x - cutSecondRow χ V D H a i j x)).toReal)
        atTop (𝓝 0) := by
      change Tendsto (ENNReal.toReal ∘ fun n =>
        cutNorm K 2 (fun x => atom2 χ (U n) a i j x - cutSecondRow χ V D H a i j x)) atTop (𝓝 0)
      simpa only [ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE
    exact hToReal.congr fun n =>
      (lp_dist_eq_cutNorm ((hQₙSpec n).2.2 i j).1 (hSecondMem i j).coeFn_toLp
        (fun x hx => by simp [atom2, hχ0 hx, hC1_0 i hx, hC1_0 j hx, hC2_0 i j hx])
        (fun x hx => by simp [cutSecondRow, hχ0 hx, hC1_0 i hx, hC1_0 j hx, hC2_0 i j hx])).symm
  have hWeak :=
    OriginalCoulombForcingHasItsActualTwoWeakDerivatives.the_same_smooth_atom_jets_give_the_actual_weak_derivatives
      vₙ Gₙ Qₙ v G Q hLimV hLimG hLimQ
      (fun n i => ((hQₙSpec n).2.1 i).2) (fun n i j => ((hQₙSpec n).2.2 i j).2)
  refine ⟨v, G, Q, vₙ, Gₙ, Qₙ,
    ⟨hAtomVMem.coeFn_toLp,
      fun i => ⟨(hFirstMem i).coeFn_toLp, hWeak.1 i,
        (hFirstMem i).coeFn_toLp.mono fun x hxEq hxNot => by
          rw [hxEq]; simp [cutFirstRow, hχ0 hxNot, hC1_0 i hxNot]⟩,
      fun i j => ⟨(hSecondMem i j).coeFn_toLp, hWeak.2 i j,
        (hSecondMem i j).coeFn_toLp.mono fun x hxEq hxNot => by
          rw [hxEq]; simp [cutSecondRow, hχ0 hxNot, hC1_0 i hxNot, hC1_0 j hxNot, hC2_0 i j hxNot]⟩⟩,
    fun n => ⟨(hQₙSpec n).1, fun i => ((hQₙSpec n).2.1 i).1, fun i j => ((hQₙSpec n).2.2 i j).1⟩,
    hLimV, hLimG, hLimQ⟩

/-! Theorem 7: Mixed L² bound for the compact weak atom jets. -/

private theorem lp_norm_eq_cutNorm_of_ae_zero {K : Set E4}
    {u : L} {f : E4 → C4} (hu : (fun x => u x) =ᵐ[volume] f)
    (hf0 : ∀ x, x ∉ K → f x = 0) :
    ‖u‖ = (cutNorm K 2 f).toReal := by
  have hSupp : Function.support f ⊆ K := fun x hx => by by_contra hn; exact hx (hf0 x hn)
  have hAesm : AEStronglyMeasurable f volume := (Lp.aestronglyMeasurable u).congr hu
  rw [Lp.norm_def, eLpNorm_congr_ae hu, ← eLpNorm_restrict_eq_of_support_subset hAesm hSupp]
  rfl

private theorem sqrt_vol_eq {K : Set E4} :
    (((volume : Measure E4) K) ^ (1 / (2 : ℝ))).toReal =
      Real.sqrt (((volume : Measure E4) K).toReal) := by
  rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]

private theorem quarter_vol_eq {K : Set E4} :
    (((volume : Measure E4) K) ^ (1 / (4 : ℝ))).toReal =
      Real.sqrt (Real.sqrt (((volume : Measure E4) K).toReal)) := by
  rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num

theorem the_actual_compact_weak_atom_has_its_mixed_lp_bound :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4)
    (χ : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → ℝ)
    (a : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.C4) (m d h : NNReal)
    (V : OriginalCoulombForcingAtomsCarryTheirActualL2Jets.Propagator) (D : D1) (H : D2)
    (v : L) (G : Fin 4 → L) (Q : Fin 4 → Fin 4 → L),
    IsCompact K → compactCutRows K χ m → continuousFlow K V → unitaryOn K V →
    (∀ i, MemLp (fun q : ℝ × OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 => D i q.1 q.2) 4 (jointVolume K) ∧
      jointNorm K 4 (D i) ≤ d) →
    (∀ i j, MemLp (fun q : ℝ × OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 => H i j q.1 q.2) 2 (jointVolume K) ∧
      jointNorm K 2 (H i j) ≤ h) →
    sameAtomJets K χ V D H a v G Q →
    let b := sameAtomBound K a m d h
    0 ≤ b ∧ ‖v‖ ≤ b ∧ (∀ i, ‖G i‖ ≤ b) ∧ ∀ i j, ‖Q i j‖ ≤ b := by
  intro K χ a m d h V D H v G Q hK hCut hVCont hVUni hD hH hJets b
  have : IsFiniteMeasure ((volume : Measure E4).restrict K) := restrict_isFinite hK
  obtain ⟨hχ0, hC1_0, hC2_0⟩ := cut_zero_outside hCut
  have h1Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let s : ℝ := ((volume : Measure E4) K).toReal
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := by
    change 0 ≤ ‖a‖ * (m : ℝ) * (Real.sqrt s + 2 * Real.sqrt (Real.sqrt s) * d + h + 2 * (d : ℝ) ^ 2)
    positivity
  have hVolFin : ((volume : Measure E4) K) ≠ ⊤ := hK.measure_lt_top.ne
  have hVolHalf : ((volume : Measure E4) K) ^ (1 / (2 : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hVolFin
  have hVolQuarter : ((volume : Measure E4) K) ^ (1 / (4 : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hVolFin
  have hCut1Cont : ∀ i, ContDiff ℝ ∞ (cut1 χ i) := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (basis i)).contDiff.comp (hCut.1.fderiv_right (by simp))
  have hCut2Cont : ∀ i j, ContDiff ℝ ∞ (cut2 χ i j) := fun i j =>
    (ContinuousLinearMap.apply ℝ ℝ (basis j)).contDiff.comp ((hCut1Cont i).fderiv_right (by simp))
  have hV10Mem : MemLp (fun x : E4 => V 1 0 x) 2 ((volume : Measure E4).restrict K) := by
    refine MemLp.of_bound (aesm_flow_end_one hK hVCont) 1 ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (hVUni 1 h1Icc 1 h1Icc x hx).2
  have hV10Norm : cutNorm K 2 (fun x : E4 => V 1 0 x) ≤ ((volume : Measure E4) K) ^ (1 / (2 : ℝ)) := by
    have hB := cutNorm_two_le_of_ae_bound zero_le_one hV10Mem.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact (hVUni 1 h1Icc 1 h1Icc x hx).2)
    simpa only [ENNReal.ofReal_one, one_mul] using hB
  have hDuh1Mem : ∀ i,
      MemLp (firstDuhamel V D i 1) 2 ((volume : Measure E4).restrict K) ∧
      cutNorm K 2 (firstDuhamel V D i 1) ≤ (d : ℝ≥0∞) * ((volume : Measure E4) K) ^ (1 / (4 : ℝ)) := by
    intro i
    obtain ⟨hMem4, hBound4⟩ :=
      (firstDuhamel_memLp_and_bound hK hVCont hVUni i (Or.inr rfl) (hD i).1).1 1 h1Icc
    refine ⟨hMem4.mono_exponent (by norm_num), ?_⟩
    exact (cutNorm_two_le_four hMem4.aestronglyMeasurable).trans
      (mul_le_mul' (hBound4.trans (hD i).2) le_rfl)
  have hDuh2Mem : ∀ i j,
      MemLp (secondDuhamel V D H i j 1) 2 ((volume : Measure E4).restrict K) ∧
      cutNorm K 2 (secondDuhamel V D H i j 1) ≤ (h : ℝ≥0∞) + 2 * (d : ℝ≥0∞) ^ 2 := by
    intro i j
    obtain ⟨hMem2, hBound2⟩ :=
      secondDuhamel_end_memLp_and_bound hK hVCont hVUni i j (hD i).1 (hD j).1 (hH i j).1
    refine ⟨hMem2, hBound2.trans ?_⟩
    have hdd : (d : ℝ≥0∞) * (d : ℝ≥0∞) + (d : ℝ≥0∞) * (d : ℝ≥0∞) = 2 * (d : ℝ≥0∞) ^ 2 := by
      rw [sq, two_mul]
    calc
      jointNorm K 2 (H i j) + jointNorm K 4 (D i) * jointNorm K 4 (D j) +
          jointNorm K 4 (D j) * jointNorm K 4 (D i)
          ≤ (h : ℝ≥0∞) + (d : ℝ≥0∞) * (d : ℝ≥0∞) + (d : ℝ≥0∞) * (d : ℝ≥0∞) :=
            add_le_add (add_le_add (hH i j).2 (mul_le_mul' (hD i).2 (hD j).2))
              (mul_le_mul' (hD j).2 (hD i).2)
      _ = (h : ℝ≥0∞) + ((d : ℝ≥0∞) * (d : ℝ≥0∞) + (d : ℝ≥0∞) * (d : ℝ≥0∞)) := add_assoc _ _ _
      _ = (h : ℝ≥0∞) + 2 * (d : ℝ≥0∞) ^ 2 := by rw [hdd]
  have hBEnn : ENNReal.ofReal b =
      ENNReal.ofReal (‖a‖ * m) *
        (((volume : Measure E4) K) ^ (1 / (2 : ℝ)) +
          (d : ℝ≥0∞) * ((volume : Measure E4) K) ^ (1 / (4 : ℝ)) +
          (d : ℝ≥0∞) * ((volume : Measure E4) K) ^ (1 / (4 : ℝ)) +
          ((h : ℝ≥0∞) + 2 * (d : ℝ≥0∞) ^ 2)) := by
    have hEqR : b = (‖a‖ * (m : ℝ)) *
        ((Real.sqrt (((volume : Measure E4) K).toReal) +
            (d : ℝ) * Real.sqrt (Real.sqrt (((volume : Measure E4) K).toReal))) +
          (d : ℝ) * Real.sqrt (Real.sqrt (((volume : Measure E4) K).toReal)) +
          ((h : ℝ) + 2 * (d : ℝ) ^ 2)) := by
      simp only [b, sameAtomBound]; ring
    rw [hEqR, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (NNReal.coe_nonneg d),
      ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_pow (NNReal.coe_nonneg d),
      ENNReal.ofReal_ofNat,
      ← quarter_vol_eq, ENNReal.ofReal_toReal hVolQuarter,
      ← sqrt_vol_eq, ENNReal.ofReal_toReal hVolHalf]
    simp only [ENNReal.ofReal_coe_nnreal]
  have hBFin : ENNReal.ofReal b ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨hb0, ?_, fun i => ?_, fun i j => ?_⟩
  · rw [lp_norm_eq_cutNorm_of_ae_zero hJets.1 (fun x hx => by simp [atom, hχ0 hx])]
    have hCutV : cutNorm K 2 (atom χ V a) ≤ ENNReal.ofReal b := by
      have h1 := (cut_scalar_op_apply_memLp hK a hCut.1.continuous.aestronglyMeasurable
        (fun x hx => (hCut.2.2 x hx).1) hV10Mem).2
      rw [hBEnn]
      exact h1.trans (mul_le_mul' le_rfl
        (((hV10Norm.trans le_self_add).trans le_self_add).trans le_self_add))
    simpa only [ENNReal.toReal_ofReal hb0] using ENNReal.toReal_mono hBFin hCutV
  · rw [lp_norm_eq_cutNorm_of_ae_zero (hJets.2.1 i).1
      (fun x hx => by simp [cutFirstRow, hχ0 hx, hC1_0 i hx])]
    have hCutG : cutNorm K 2 (cutFirstRow χ V D a i) ≤ ENNReal.ofReal b := by
      have h1 := (cut_scalar_op_apply_memLp hK a (hCut1Cont i).continuous.aestronglyMeasurable
        (fun x hx => (hCut.2.2 x hx).2.1 i) hV10Mem).2.trans (mul_le_mul' le_rfl hV10Norm)
      have h2 := (cut_scalar_op_apply_memLp hK a hCut.1.continuous.aestronglyMeasurable
        (fun x hx => (hCut.2.2 x hx).1) (hDuh1Mem i).1).2.trans (mul_le_mul' le_rfl (hDuh1Mem i).2)
      have hSum : cutNorm K 2 (cutFirstRow χ V D a i) ≤
          ENNReal.ofReal (‖a‖ * m) * (((volume : Measure E4) K) ^ (1 / (2 : ℝ)) +
            (d : ℝ≥0∞) * ((volume : Measure E4) K) ^ (1 / (4 : ℝ))) := by
        rw [mul_add]
        exact (eLpNorm_add_le (f := fun x => cut1 χ i x • V 1 0 x a)
          (g := fun x => χ x • firstDuhamel V D i 1 x a) (by norm_num)).trans (add_le_add h1 h2)
      rw [hBEnn]
      exact hSum.trans (mul_le_mul' le_rfl (le_self_add.trans le_self_add))
    simpa only [ENNReal.toReal_ofReal hb0] using ENNReal.toReal_mono hBFin hCutG
  · rw [lp_norm_eq_cutNorm_of_ae_zero (hJets.2.2 i j).1
      (fun x hx => by simp [cutSecondRow, hχ0 hx, hC1_0 i hx, hC1_0 j hx, hC2_0 i j hx])]
    have hCutQ : cutNorm K 2 (cutSecondRow χ V D H a i j) ≤ ENNReal.ofReal b := by
      have h1 := (cut_scalar_op_apply_memLp hK a (hCut2Cont i j).continuous.aestronglyMeasurable
        (fun x hx => (hCut.2.2 x hx).2.2 i j) hV10Mem).2.trans (mul_le_mul' le_rfl hV10Norm)
      have h2 := (cut_scalar_op_apply_memLp hK a (hCut1Cont i).continuous.aestronglyMeasurable
        (fun x hx => (hCut.2.2 x hx).2.1 i) (hDuh1Mem j).1).2.trans (mul_le_mul' le_rfl (hDuh1Mem j).2)
      have h3 := (cut_scalar_op_apply_memLp hK a (hCut1Cont j).continuous.aestronglyMeasurable
        (fun x hx => (hCut.2.2 x hx).2.1 j) (hDuh1Mem i).1).2.trans (mul_le_mul' le_rfl (hDuh1Mem i).2)
      have h4 := (cut_scalar_op_apply_memLp hK a hCut.1.continuous.aestronglyMeasurable
        (fun x hx => (hCut.2.2 x hx).1) (hDuh2Mem i j).1).2.trans (mul_le_mul' le_rfl (hDuh2Mem i j).2)
      rw [hBEnn, mul_add, mul_add, mul_add]
      have hT12 : cutNorm K 2 (fun x => cut2 χ i j x • V 1 0 x a + cut1 χ i x • firstDuhamel V D j 1 x a) ≤ _ :=
        (eLpNorm_add_le (f := fun x => cut2 χ i j x • V 1 0 x a)
          (g := fun x => cut1 χ i x • firstDuhamel V D j 1 x a) (by norm_num)).trans (add_le_add h1 h2)
      have hT123 : cutNorm K 2 (fun x => (cut2 χ i j x • V 1 0 x a + cut1 χ i x • firstDuhamel V D j 1 x a) +
          cut1 χ j x • firstDuhamel V D i 1 x a) ≤ _ :=
        (eLpNorm_add_le (f := fun x => cut2 χ i j x • V 1 0 x a + cut1 χ i x • firstDuhamel V D j 1 x a)
          (g := fun x => cut1 χ j x • firstDuhamel V D i 1 x a) (by norm_num)).trans (add_le_add hT12 h3)
      exact (eLpNorm_add_le
        (f := fun x => (cut2 χ i j x • V 1 0 x a + cut1 χ i x • firstDuhamel V D j 1 x a) +
          cut1 χ j x • firstDuhamel V D i 1 x a)
        (g := fun x => χ x • secondDuhamel V D H i j 1 x a) (by norm_num)).trans (add_le_add hT123 h4)
    simpa only [ENNReal.toReal_ofReal hb0] using ENNReal.toReal_mono hBFin hCutQ

/-! Theorem 8: Countable limit-atom assembly feeding AGY133's original Coulomb H²/H³ graph. -/

theorem the_same_limit_atom_sum_supplies_the_original_coulomb_graph :
∀ (K : Set OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4)
    (χ : ℕ → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 → ℝ)
    (a : ℕ → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.C4) (m d h : ℕ → NNReal)
    (Aₙ : ℕ → ℕ → OriginalCoulombForcingAtomsCarryTheirActualL2Jets.Generator)
    (Uₙ : ℕ → ℕ → OriginalCoulombForcingAtomsCarryTheirActualL2Jets.Propagator)
    (V : ℕ → OriginalCoulombForcingAtomsCarryTheirActualL2Jets.Propagator)
    (D : ℕ → D1) (H : ℕ → D2) (δ : ℕ → ℕ → NNReal) (c : ℕ → ℝ)
    (A : Fin 4 → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 →
      OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (B : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 →
      OriginalCoulombForcingHasItsActualTwoWeakDerivatives.Op)
    (field g : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 →
      OriginalCoulombForcingHasItsActualTwoWeakDerivatives.C4)
    (C ε₀ : ℝ),
    IsCompact K →
    (∀ n, compactCutRows K (χ n) (m n) ∧ sameCutApproximation K (Aₙ n) (Uₙ n)
      (V n) (D n) (H n) (δ n)) →
    (∀ n i, jointNorm K 4 (D n i) ≤ d n) → (∀ n i j, jointNorm K 2 (H n i j) ≤ h n) →
    Summable (fun n => |c n| * sameAtomBound K (a n) (m n) (d n) (h n)) →
    (∀ᵐ x ∂(volume : Measure OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4),
      HasSum (fun n => c n • OriginalCoulombForcingAtomsCarryTheirActualL2Jets.atom (χ n) (V n) (a n) x) (g x)) →
    (∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) →
    ContDiff ℝ ∞ B → HasCompactSupport B →
    Function.support field ⊆ K → Function.support g ⊆ K →
    MemLp field 2 volume → OriginalCoulombForcingHasItsActualTwoWeakDerivatives.weakFirstOrder A B field g →
    0 ≤ C → 0 < ε₀ →
    (∀ (f : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4 →
        OriginalCoulombForcingHasItsActualTwoWeakDerivatives.C4),
      ContDiff ℝ ∞ f →
      tsupport f ⊆ K + Metric.closedBall (0 : OriginalCoulombForcingHasItsActualTwoWeakDerivatives.E4) ε₀ →
      ∀ (i : Fin 4)
        (hD : MemLp (fun x => fderiv ℝ f x (OriginalCoulombForcingAtomsCarryTheirActualL2Jets.basis i)) 2 volume)
        (hg : MemLp (OriginalCoulombForcingHasItsActualTwoWeakDerivatives.actualFirstOrder A B f) 2 volume),
        ‖hD.toLp _‖ ≤ C * ‖hg.toLp _‖) →
    ∃ (J : Fin 4 → L) (J₂ : Fin 4 → Fin 4 → L) (J₃ : Fin 4 → Fin 4 → Fin 4 → L),
      (∀ i, OriginalCoulombForcingHasItsActualTwoWeakDerivatives.firstWeakJet field (J i) i) ∧
      (∀ i j, OriginalCoulombForcingHasItsActualTwoWeakDerivatives.firstWeakJet (J i) (J₂ i j) j) ∧
      (∀ i j k, OriginalCoulombForcingHasItsActualTwoWeakDerivatives.firstWeakJet (J₂ i j) (J₃ i j k) k) ∧
      (∀ i, ∀ᵐ x ∂volume, x ∉ K → J i x = 0) ∧
      (∀ i j, ∀ᵐ x ∂volume, x ∉ K → J₂ i j x = 0) ∧
      (∀ i j k, ∀ᵐ x ∂volume, x ∉ K → J₃ i j k x = 0) := by
  intro K χ a m d h Aₙ Uₙ V D H δ c A B field g C ε₀
    hK hFam hDBnd hHBnd hSum hPoint hA hB hBc hfieldK hgK hfieldMem hweak hC hε₀ hEst
  let b : ℕ → ℝ := fun n => sameAtomBound K (a n) (m n) (d n) (h n)
  have hEx : ∀ n, ∃ (v : L) (G : Fin 4 → L) (Q : Fin 4 → Fin 4 → L),
      sameAtomJets K (χ n) (V n) (D n) (H n) (a n) v G Q := by
    intro n
    obtain ⟨v, G, Q, _, _, _, hJ, _⟩ :=
      the_same_cut_atom_has_its_actual_limit_weak_jets K (χ n) (a n) (m n)
        (Aₙ n) (Uₙ n) (V n) (D n) (H n) (δ n) hK (hFam n).1 (hFam n).2
    exact ⟨v, G, Q, hJ⟩
  let v : ℕ → L := fun n => Classical.choose (hEx n)
  have hvSpec := fun n => Classical.choose_spec (hEx n)
  let G : ℕ → Fin 4 → L := fun n => Classical.choose (hvSpec n)
  have hGSpec := fun n => Classical.choose_spec (hvSpec n)
  let Q : ℕ → Fin 4 → Fin 4 → L := fun n => Classical.choose (hGSpec n)
  have hJets : ∀ n, sameAtomJets K (χ n) (V n) (D n) (H n) (a n) (v n) (G n) (Q n) :=
    fun n => Classical.choose_spec (hGSpec n)
  have hBnds : ∀ n, 0 ≤ b n ∧ ‖v n‖ ≤ b n ∧ (∀ i, ‖G n i‖ ≤ b n) ∧ ∀ i j, ‖Q n i j‖ ≤ b n := by
    intro n
    exact the_actual_compact_weak_atom_has_its_mixed_lp_bound K (χ n) (a n) (m n) (d n) (h n)
      (V n) (D n) (H n) (v n) (G n) (Q n) hK (hFam n).1 (hFam n).2.1 (hFam n).2.2.1
      (fun i => ⟨((hFam n).2.2.2.2.2.1 i).1, hDBnd n i⟩)
      (fun i j => ⟨((hFam n).2.2.2.2.2.2 i j).1, hHBnd n i j⟩)
      (hJets n)
  have hPointV : ∀ᵐ x ∂(volume : Measure E4), HasSum (fun n => c n • v n x) (g x) := by
    have hAll : ∀ᵐ x ∂(volume : Measure E4), ∀ n, v n x = atom (χ n) (V n) (a n) x :=
      ae_all_iff.2 fun n => (hJets n).1
    filter_upwards [hPoint, hAll] with x hxSum hxEq
    simpa only [hxEq] using hxSum
  exact OriginalCoulombForcingHasItsActualTwoWeakDerivatives.the_actual_two_forcing_derivatives_supply_the_same_higher_coulomb_graph
    c b v G Q A B K field g C ε₀
    (fun n => (hBnds n).1) hSum
    (fun n => ⟨(hBnds n).2.1,
      fun i => ⟨(hBnds n).2.2.1 i, ((hJets n).2.1 i).2.1⟩,
      fun i j => ⟨(hBnds n).2.2.2 i j, ((hJets n).2.2 i j).2.1⟩⟩)
    hPointV
    (fun n i => ((hJets n).2.1 i).2.2)
    (fun n i j => ((hJets n).2.2 i j).2.2)
    hA hB hBc hK hfieldK hgK hfieldMem hweak hC hε₀ hEst

end KnotHolonomy.ProofExecution20261113.OriginalApproximateHolonomyReturnsItsSameWeakCoulombJets
