import KnotHolonomy.ProofExecution20261113.OriginalSmallBallCapHasItsActualPhysicalP3Estimate
import KnotHolonomy.ProofExecution20261113.OriginalCompactFieldsHaveTheirActualP3DivCurlEstimate

noncomputable section

open Set MeasureTheory
open scoped _root_.Topology ContDiff BigOperators ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallSmoothNormalZeroHasItsActualP3Estimate

open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (E4 V)
open OriginalNormalizedBallCapCarriesItsActualCovectorCurl (physicalCurl)
open OriginalNormalizedBallCapCarriesItsActualDivergence (physicalDiv)
open OriginalUnitBallHasItsActualSmallCapPartition
  (BoundaryPatch boundaryPatchBounds interiorOrBoundary partitionOnUnitBall)
open OriginalSmoothBallCapSuppliesItsActualPhysicalP3Rows (smoothSupportedNormalZero)
open OriginalSmallBallCapHasItsActualPhysicalP3Estimate
  (physicalP3Norm physicalFirstJet physicalValueNorm physicalJetNorm)

def ExpectedActualUnitBallInteriorCompactP3Estimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (K : Set E4) (a : Fin 4 → E4 → V),
    IsCompact K → K ⊆ Metric.ball (0 : E4) 1 →
    (∀ i, ContDiff ℝ ∞ (a i) ∧ tsupport (a i) ⊆ K) →
    physicalJetNorm (physicalFirstJet a) ≤
      C * (physicalP3Norm (physicalDiv a) + physicalJetNorm (physicalCurl a))

def ExpectedActualUnitBallSmoothNormalZeroP3Estimate : Prop :=
  ∃ (ε : ℝ) (m : ℕ) (p : Fin m → BoundaryPatch)
    (χ : Option (Fin m) → E4 → ℝ) (W : Set E4) (C : ℝ),
    0 < ε ∧ (∀ i, boundaryPatchBounds (p i) ε) ∧
    (∀ i, IsOpen (interiorOrBoundary p i)) ∧
    partitionOnUnitBall (interiorOrBoundary p) χ W ∧ 0 < C ∧
    ∀ (K : Set E4) (a : Fin 4 → E4 → V),
      IsCompact K → smoothSupportedNormalZero a K →
      physicalValueNorm a + physicalJetNorm (physicalFirstJet a) ≤
        C * (physicalP3Norm (physicalDiv a) + physicalJetNorm (physicalCurl a) +
          physicalValueNorm a)


open Filter Function
open OriginalNormalizedBallCapCarriesItsActualCovectorCurl (physicalDir)
open OriginalSmallBallCapHasItsActualPhysicalP3Estimate (physicalBallVolume)
open OriginalCompactFieldsHaveTheirActualP3DivCurlEstimate
  (divergence curl the_same_compact_finite_dimensional_fields_have_their_actual_p3_div_curl_bound)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem compact_support_of_subset {f : E4 → V} {K : Set E4}
    (hK : IsCompact K) (h : tsupport f ⊆ K) : HasCompactSupport f :=
  hK.of_isClosed_subset (isClosed_tsupport f) h

private theorem p3_nonneg (f : E4 → V) : 0 ≤ physicalP3Norm f :=
  ENNReal.toReal_nonneg

private theorem p3_slot_le_value (a : Fin 4 → E4 → V) (k : Fin 4) :
    physicalP3Norm (a k) ≤ physicalValueNorm a :=
  Finset.single_le_sum (fun i _ => p3_nonneg (a i)) (Finset.mem_univ k)

private theorem jet_norm_nonneg (b : Fin 4 → Fin 4 → E4 → V) : 0 ≤ physicalJetNorm b :=
  Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun k _ => p3_nonneg (b l k)

private theorem p3_slot_le_jet (b : Fin 4 → Fin 4 → E4 → V) (l k : Fin 4) :
    physicalP3Norm (b l k) ≤ physicalJetNorm b := by
  have hk : physicalP3Norm (b l k) ≤ ∑ j : Fin 4, physicalP3Norm (b l j) :=
    Finset.single_le_sum (fun j _ => p3_nonneg (b l j)) (Finset.mem_univ k)
  exact hk.trans (Finset.single_le_sum
    (fun i _ => Finset.sum_nonneg fun j _ => p3_nonneg (b i j)) (Finset.mem_univ l))

private theorem physical_p3_of_supported_ae_lp {f : E4 → V}
    (g : Lp V 3 (volume : Measure E4))
    (hs : Function.support f ⊆ Metric.ball (0 : E4) 1)
    (h : (fun x => g x) =ᵐ[(volume : Measure E4)] f) :
    physicalP3Norm f = ‖g‖ := by
  have hMeas : AEStronglyMeasurable f (volume : Measure E4) :=
    (Lp.aestronglyMeasurable g).congr h
  unfold physicalP3Norm physicalBallVolume
  rw [Lp.norm_def]
  apply congrArg ENNReal.toReal
  exact (eLpNorm_restrict_eq_of_support_subset hMeas hs).trans (eLpNorm_congr_ae h).symm

theorem the_actual_unit_ball_interior_uses_its_compact_p3_estimate :
    ExpectedActualUnitBallInteriorCompactP3Estimate := by
  obtain ⟨C, hC, hWhole, _⟩ :=
    the_same_compact_finite_dimensional_fields_have_their_actual_p3_div_curl_bound V
  refine ⟨16 * C, by positivity, ?_⟩
  intro K a hK hInside ha
  obtain ⟨J, hRead, hEst⟩ :=
    hWhole a fun i => ⟨(ha i).1, compact_support_of_subset hK (ha i).2⟩
  have hJetSupport (l k : Fin 4) :
      Function.support (physicalFirstJet a l k) ⊆ Metric.ball (0 : E4) 1 :=
    (subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ (physicalDir l)).trans
      ((ha k).2.trans hInside))
  have hJetZero (l k : Fin 4) {x : E4} (hx : x ∉ Metric.ball (0 : E4) 1) :
      physicalFirstJet a l k x = 0 :=
    notMem_support.mp (fun hh => hx (hJetSupport l k hh))
  have hDivSupport : Function.support (physicalDiv a) ⊆ Metric.ball (0 : E4) 1 := by
    intro x hx
    by_contra hout
    apply (Function.mem_support.mp hx)
    change (∑ k : Fin 4, physicalFirstJet a k k x) = 0
    exact Finset.sum_eq_zero fun k _ => hJetZero k k hout
  have hCurlSupport (l k : Fin 4) :
      Function.support (physicalCurl a l k) ⊆ Metric.ball (0 : E4) 1 := by
    intro x hx
    by_contra hout
    apply (Function.mem_support.mp hx)
    change physicalFirstJet a l k x - physicalFirstJet a k l x = 0
    rw [hJetZero l k hout, hJetZero k l hout, sub_zero]
  have hDivRead : (fun x => divergence J x) =ᵐ[(volume : Measure E4)] physicalDiv a := by
    change (fun x => (∑ k : Fin 4, J k k) x) =ᵐ[(volume : Measure E4)] _
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k : Fin 4 => J k k),
      ae_all_iff.mpr (fun k : Fin 4 => hRead k k)] with x hd hJ
    change (∑ k : Fin 4, J k k) x = ∑ k : Fin 4, physicalFirstJet a k k x
    rw [hd]
    exact Finset.sum_congr rfl fun k _ => hJ k
  have hDiv := physical_p3_of_supported_ae_lp _ hDivSupport hDivRead
  have hCurl (l k : Fin 4) : physicalP3Norm (physicalCurl a l k) = ‖curl J l k‖ := by
    apply physical_p3_of_supported_ae_lp _ (hCurlSupport l k)
    exact (Lp.coeFn_sub (J l k) (J k l)).trans ((hRead l k).sub (hRead k l))
  have hJet (l k : Fin 4) : physicalP3Norm (physicalFirstJet a l k) = ‖J l k‖ :=
    physical_p3_of_supported_ae_lp _ (hJetSupport l k) (hRead l k)
  have hJetSum : physicalJetNorm (physicalFirstJet a) ≤ 16 * ‖J‖ := by
    calc
      physicalJetNorm (physicalFirstJet a) ≤ ∑ l : Fin 4, ∑ k : Fin 4, ‖J‖ := by
        apply Finset.sum_le_sum
        intro l _
        apply Finset.sum_le_sum
        intro k _
        rw [hJet l k]
        exact (norm_le_pi_norm (J l) k).trans (norm_le_pi_norm J l)
      _ = _ := by
        simp only [Fin.sum_univ_four]
        ring
  have hCurlSup : ‖curl J‖ ≤ physicalJetNorm (physicalCurl a) := by
    apply (pi_norm_le_iff_of_nonneg (jet_norm_nonneg (physicalCurl a))).2
    intro l
    apply (pi_norm_le_iff_of_nonneg (jet_norm_nonneg (physicalCurl a))).2
    intro k
    rw [← hCurl l k]
    exact p3_slot_le_jet (physicalCurl a) l k
  calc
    physicalJetNorm (physicalFirstJet a) ≤ 16 * ‖J‖ := hJetSum
    _ ≤ 16 * (C * (‖divergence J‖ + ‖curl J‖)) := mul_le_mul_of_nonneg_left hEst (by norm_num)
    _ ≤ (16 * C) * (physicalP3Norm (physicalDiv a) + physicalJetNorm (physicalCurl a)) := by
      rw [mul_assoc, hDiv]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hCurlSup) hC.le) (by norm_num)


open OriginalUnitBallHasItsActualSmallCapPartition
  (ExpectedActualUnitBallUsesItsSmallPhysicalPartition chartOpen)
open OriginalSmallBallCapHasItsActualPhysicalP3Estimate
  (the_same_small_ball_cap_has_its_actual_physical_p3_estimate)

private abbrev ballP3 (f : E4 → V) := MemLp f 3 physicalBallVolume

private local instance : IsFiniteMeasureOnCompacts physicalBallVolume := by
  unfold physicalBallVolume
  infer_instance

private def p3Right (a : Fin 4 → E4 → V) : ℝ :=
  physicalP3Norm (physicalDiv a) + physicalJetNorm (physicalCurl a) + physicalValueNorm a

private theorem value_norm_nonneg (a : Fin 4 → E4 → V) : 0 ≤ physicalValueNorm a :=
  Finset.sum_nonneg fun i _ => p3_nonneg (a i)

private theorem p3Right_nonneg (a : Fin 4 → E4 → V) : 0 ≤ p3Right a :=
  add_nonneg (add_nonneg (p3_nonneg _) (jet_norm_nonneg _)) (value_norm_nonneg a)

private theorem p3_add_le {f g : E4 → V} (hf : ballP3 f) (hg : ballP3 g) :
    physicalP3Norm (f + g) ≤ physicalP3Norm f + physicalP3Norm g := by
  have hfin := (ENNReal.add_lt_top.mpr ⟨hf.eLpNorm_lt_top, hg.eLpNorm_lt_top⟩).ne
  simpa only [physicalP3Norm, ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] using
    ENNReal.toReal_mono hfin
      (eLpNorm_add_le (μ := physicalBallVolume) (f := f) (g := g) (by norm_num : (1 : ℝ≥0∞) ≤ 3))

private theorem p3_sub_le {f g : E4 → V} (hf : ballP3 f) (hg : ballP3 g) :
    physicalP3Norm (f - g) ≤ physicalP3Norm f + physicalP3Norm g := by
  have hfin := (ENNReal.add_lt_top.mpr ⟨hf.eLpNorm_lt_top, hg.eLpNorm_lt_top⟩).ne
  simpa only [physicalP3Norm, ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] using
    ENNReal.toReal_mono hfin
      (eLpNorm_sub_le (μ := physicalBallVolume) (f := f) (g := g) (by norm_num : (1 : ℝ≥0∞) ≤ 3))

private theorem p3_sum_le {ι : Type} {s : Finset ι} {b : ι → E4 → V}
    (hb : ∀ i ∈ s, ballP3 (b i)) :
    physicalP3Norm (fun x => ∑ i ∈ s, b i x) ≤ ∑ i ∈ s, physicalP3Norm (b i) := by
  have hFin : ∀ i ∈ s, eLpNorm (b i) 3 physicalBallVolume ≠ ⊤ :=
    fun i hi => (hb i hi).eLpNorm_ne_top
  have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hFin)
    (eLpNorm_sum_le (μ := physicalBallVolume) (f := b) (s := s) (by norm_num : (1 : ℝ≥0∞) ≤ 3))
  have hSum : (∑ i ∈ s, b i) = fun x => ∑ i ∈ s, b i x := by
    funext x
    simp only [Finset.sum_apply]
  simpa only [hSum, ENNReal.toReal_sum hFin, physicalP3Norm] using h

private theorem p3_le_sum_of_ae_eq {ι : Type} {s : Finset ι}
    {f : E4 → V} {b : ι → E4 → V}
    (h : f =ᵐ[physicalBallVolume] fun x => ∑ i ∈ s, b i x)
    (hb : ∀ i ∈ s, ballP3 (b i)) :
    physicalP3Norm f ≤ ∑ i ∈ s, physicalP3Norm (b i) := by
  calc
    _ = physicalP3Norm (fun x => ∑ i ∈ s, b i x) :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae h)
    _ ≤ _ := p3_sum_le hb

private theorem p3_bounded_smul {c : E4 → ℝ} {f : E4 → V} {M : ℝ}
    (hM : 0 ≤ M) (hc : Continuous c) (hBound : ∀ x, ‖c x‖ ≤ M) (hf : ballP3 f) :
    ballP3 (c • f) ∧ physicalP3Norm (c • f) ≤ M * physicalP3Norm f := by
  have hMeas : AEStronglyMeasurable (c • f) physicalBallVolume :=
    hc.aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hSize : ∀ᵐ x ∂physicalBallVolume, ‖(c • f) x‖ ≤ M * ‖f x‖ := by
    filter_upwards with x
    change ‖c x • f x‖ ≤ M * ‖f x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hBound x) (norm_nonneg _)
  refine ⟨hf.of_le_mul hMeas hSize, ?_⟩
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hMeas hSize 3
  have hFin : ENNReal.ofReal M * eLpNorm f 3 physicalBallVolume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top
  simpa only [physicalP3Norm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]
    using ENNReal.toReal_mono hFin h

private def cutField (χ : E4 → ℝ) (a : Fin 4 → E4 → V) (k : Fin 4) : E4 → V :=
  χ • a k

private def dCut (χ : E4 → ℝ) (l : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ χ x (physicalDir l)

private theorem cut_first_jet {χ : E4 → ℝ} {a : Fin 4 → E4 → V}
    (hχ : ContDiff ℝ ∞ χ) (ha : ∀ k, ContDiff ℝ ∞ (a k)) (l k : Fin 4) (x : E4) :
    physicalFirstJet (cutField χ a) l k x =
      χ x • physicalFirstJet a l k x + dCut χ l x • a k x := by
  change fderiv ℝ (fun y => χ y • a k y) x (physicalDir l) = _
  rw [fderiv_fun_smul (hχ.differentiable (by simp) x) ((ha k).differentiable (by simp) x)]
  rfl

private theorem cut_div {χ : E4 → ℝ} {a : Fin 4 → E4 → V}
    (hχ : ContDiff ℝ ∞ χ) (ha : ∀ k, ContDiff ℝ ∞ (a k)) (x : E4) :
    physicalDiv (cutField χ a) x =
      χ x • physicalDiv a x + ∑ k : Fin 4, dCut χ k x • a k x := by
  change (∑ k : Fin 4, physicalFirstJet (cutField χ a) k k x) =
    χ x • (∑ k : Fin 4, physicalFirstJet a k k x) + ∑ k : Fin 4, dCut χ k x • a k x
  simp_rw [cut_first_jet hχ ha]
  rw [Finset.sum_add_distrib, Finset.smul_sum]

private theorem cut_curl {χ : E4 → ℝ} {a : Fin 4 → E4 → V}
    (hχ : ContDiff ℝ ∞ χ) (ha : ∀ k, ContDiff ℝ ∞ (a k)) (l k : Fin 4) (x : E4) :
    physicalCurl (cutField χ a) l k x = χ x • physicalCurl a l k x +
      (dCut χ l x • a k x - dCut χ k x • a l x) := by
  change physicalFirstJet (cutField χ a) l k x - physicalFirstJet (cutField χ a) k l x =
    χ x • (physicalFirstJet a l k x - physicalFirstJet a k l x) +
      (dCut χ l x • a k x - dCut χ k x • a l x)
  simp only [cut_first_jet hχ ha, smul_sub]
  abel

private theorem cut_is_normal_zero {χ : E4 → ℝ} {a : Fin 4 → E4 → V} {K : Set E4}
    (hχ : ContDiff ℝ ∞ χ) (ha : smoothSupportedNormalZero a K) :
    smoothSupportedNormalZero (cutField χ a) (tsupport χ) := by
  refine ⟨fun i => ⟨hχ.smul (ha.1 i).1, tsupport_smul_subset_left χ (a i)⟩, ?_⟩
  intro x hx
  change (∑ i : Fin 4, x i • (χ x • a i x)) = 0
  calc
    _ = ∑ i : Fin 4, χ x • (x i • a i x) :=
      Finset.sum_congr rfl fun i _ => smul_comm (x i) (χ x) (a i x)
    _ = 0 := by rw [← Finset.smul_sum, ha.2 x hx, smul_zero]

private theorem first_jet_continuous {a : Fin 4 → E4 → V}
    (ha : ∀ k, ContDiff ℝ ∞ (a k)) (l k : Fin 4) :
    Continuous (physicalFirstJet a l k) :=
  ((ha k).continuous_fderiv (by simp)).clm_apply continuous_const

private theorem smooth_field_p3_rows {a : Fin 4 → E4 → V}
    (ha : ∀ k, ContDiff ℝ ∞ (a k) ∧ HasCompactSupport (a k)) :
    (∀ k, ballP3 (a k)) ∧ (∀ l k, ballP3 (physicalFirstJet a l k)) ∧
    (∀ l k, ballP3 (physicalCurl a l k)) ∧ ballP3 (physicalDiv a) := by
  have hJet (l k : Fin 4) : ballP3 (physicalFirstJet a l k) :=
    (first_jet_continuous (fun i => (ha i).1) l k).memLp_of_hasCompactSupport
      ((ha k).2.fderiv_apply ℝ (physicalDir l))
  refine ⟨fun k => (ha k).1.continuous.memLp_of_hasCompactSupport (ha k).2,
    hJet, fun l k => (hJet l k).sub (hJet k l), ?_⟩
  exact memLp_finsetSum Finset.univ fun k _ => hJet k k

private theorem cutoff_has_uniform_bounds {χ : E4 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hComp : HasCompactSupport χ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x, ‖χ x‖ ≤ M) ∧ ∀ l x, ‖dCut χ l x‖ ≤ M := by
  obtain ⟨M, hM, hBound⟩ := hComp.exists_bound_iteratedFDeriv hχ 1
  refine ⟨M, hM, fun x => ?_, fun l x => ?_⟩
  · simpa only [norm_iteratedFDeriv_zero] using hBound 0 (by norm_num) x
  · have hDir : ‖physicalDir l‖ = 1 := by
      simp only [physicalDir, S4StereographicMetric.basis, EuclideanSpace.single, PiLp.norm_single, norm_one]
    calc
      ‖dCut χ l x‖ ≤ ‖fderiv ℝ χ x‖ * ‖physicalDir l‖ :=
        (fderiv ℝ χ x).le_opNorm (physicalDir l)
      _ ≤ M := by
        rw [hDir, mul_one]
        simpa only [norm_iteratedFDeriv_one] using hBound 1 le_rfl x

private theorem cutoff_controls_p3_right {χ : E4 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hComp : HasCompactSupport χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (a : Fin 4 → E4 → V),
      (∀ k, ContDiff ℝ ∞ (a k) ∧ HasCompactSupport (a k)) →
      p3Right (cutField χ a) ≤ B * p3Right a := by
  obtain ⟨M, hM, hχB, hdB⟩ := cutoff_has_uniform_bounds hχ hComp
  refine ⟨57 * M + 1, by positivity, ?_⟩
  intro a ha
  obtain ⟨hmA, _, hmCurl, hmDiv⟩ := smooth_field_p3_rows ha
  have hSmooth (k : Fin 4) := (ha k).1
  let R := p3Right a
  have hR : 0 ≤ R := p3Right_nonneg a
  have hA (k : Fin 4) : physicalP3Norm (a k) ≤ R := by
    have h := p3_slot_le_value a k
    dsimp only [R, p3Right]
    linarith [p3_nonneg (physicalDiv a), jet_norm_nonneg (physicalCurl a)]
  have hC (l k : Fin 4) : physicalP3Norm (physicalCurl a l k) ≤ R := by
    have h := p3_slot_le_jet (physicalCurl a) l k
    dsimp only [R, p3Right]
    linarith [p3_nonneg (physicalDiv a), value_norm_nonneg a]
  have hD : physicalP3Norm (physicalDiv a) ≤ R := by
    dsimp only [R, p3Right]
    linarith [jet_norm_nonneg (physicalCurl a), value_norm_nonneg a]
  have hχ_f {f : E4 → V} (hf : ballP3 f) (hs : physicalP3Norm f ≤ R) :
      ballP3 (χ • f) ∧ physicalP3Norm (χ • f) ≤ M * R := by
    obtain ⟨hm, h⟩ := p3_bounded_smul hM hχ.continuous hχB hf
    exact ⟨hm, h.trans (mul_le_mul_of_nonneg_left hs hM)⟩
  let error (l k : Fin 4) : E4 → V := dCut χ l • a k
  have hError (l k : Fin 4) : ballP3 (error l k) ∧ physicalP3Norm (error l k) ≤ M * R := by
    have hc : Continuous (dCut χ l) :=
      (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨hm, h⟩ := p3_bounded_smul hM hc (hdB l) (hmA k)
    exact ⟨hm, h.trans (mul_le_mul_of_nonneg_left (hA k) hM)⟩
  have hValue : physicalValueNorm (cutField χ a) ≤ 4 * (M * R) := by
    calc
      _ ≤ ∑ _ : Fin 4, M * R :=
        Finset.sum_le_sum fun k _ => (hχ_f (hmA k) (hA k)).2
      _ = _ := by
        simp only [Fin.sum_univ_four]
        ring
  have hDiv : physicalP3Norm (physicalDiv (cutField χ a)) ≤ 5 * (M * R) := by
    let err : E4 → V := fun x => ∑ k : Fin 4, error k k x
    have hmErr : ballP3 err := memLp_finsetSum Finset.univ fun k _ => (hError k k).1
    have hMain := hχ_f hmDiv hD
    calc
      _ = physicalP3Norm (χ • physicalDiv a + err) :=
        congrArg physicalP3Norm (funext (cut_div hχ hSmooth))
      _ ≤ physicalP3Norm (χ • physicalDiv a) + physicalP3Norm err := p3_add_le hMain.1 hmErr
      _ ≤ M * R + ∑ k : Fin 4, physicalP3Norm (error k k) :=
        add_le_add hMain.2 (p3_sum_le fun k _ => (hError k k).1)
      _ ≤ M * R + ∑ _ : Fin 4, M * R :=
        add_le_add le_rfl (Finset.sum_le_sum fun k _ => (hError k k).2)
      _ = _ := by
        simp only [Fin.sum_univ_four]
        ring
  have hCurlSlot (l k : Fin 4) :
      physicalP3Norm (physicalCurl (cutField χ a) l k) ≤ 3 * (M * R) := by
    have hMain := hχ_f (hmCurl l k) (hC l k)
    have hl := hError l k
    have hk := hError k l
    calc
      _ = physicalP3Norm (χ • physicalCurl a l k + (error l k - error k l)) :=
        congrArg physicalP3Norm (funext (cut_curl hχ hSmooth l k))
      _ ≤ physicalP3Norm (χ • physicalCurl a l k) + physicalP3Norm (error l k - error k l) :=
        p3_add_le hMain.1 (hl.1.sub hk.1)
      _ ≤ physicalP3Norm (χ • physicalCurl a l k) +
          (physicalP3Norm (error l k) + physicalP3Norm (error k l)) :=
        add_le_add le_rfl (p3_sub_le hl.1 hk.1)
      _ ≤ _ := by linarith [hMain.2, hl.2, hk.2]
  have hCurl : physicalJetNorm (physicalCurl (cutField χ a)) ≤ 48 * (M * R) := by
    calc
      _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, 3 * (M * R) :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => hCurlSlot l k
      _ = _ := by
        simp only [Fin.sum_univ_four]
        ring
  change p3Right (cutField χ a) ≤ (57 * M + 1) * R
  unfold p3Right at *
  calc
    _ ≤ 57 * M * R := by linarith
    _ ≤ _ := by gcongr; linarith

private theorem partition_reconstructs_p3_rows {m : ℕ} {U : Option (Fin m) → Set E4}
    {χ : Option (Fin m) → E4 → ℝ} {W : Set E4}
    (hPart : partitionOnUnitBall U χ W) {K : Set E4} {a : Fin 4 → E4 → V}
    (ha : smoothSupportedNormalZero a K) :
    physicalValueNorm a + physicalJetNorm (physicalFirstJet a) ≤
      ∑ i : Option (Fin m),
        (physicalValueNorm (cutField (χ i) a) + physicalJetNorm (physicalFirstJet (cutField (χ i) a))) := by
  obtain ⟨_, hInside, hχ, hUnity⟩ := hPart
  have hW : ∀ᵐ x ∂physicalBallVolume, x ∈ W :=
    (ae_restrict_mem (μ := (volume : Measure E4)) Metric.isOpen_ball.measurableSet).mono
      (fun _ hx => hInside (Metric.ball_subset_closedBall hx))
  have hRows (i : Option (Fin m)) := smooth_field_p3_rows
    (a := cutField (χ i) a) fun k =>
      ⟨(hχ i).1.smul (ha.1 k).1, ((hχ i).2.1).of_isClosed_subset
        (isClosed_tsupport _) (tsupport_smul_subset_left (χ i) (a k))⟩
  have hVal (k : Fin 4) :
      a k =ᵐ[physicalBallVolume] fun x => ∑ i : Option (Fin m), cutField (χ i) a k x := by
    filter_upwards [hW] with x hx
    change a k x = ∑ i : Option (Fin m), χ i x • a k x
    rw [← Finset.sum_smul, (hUnity x hx).1, one_smul]
  have hJet (l k : Fin 4) :
      physicalFirstJet a l k =ᵐ[physicalBallVolume]
        fun x => ∑ i : Option (Fin m), physicalFirstJet (cutField (χ i) a) l k x := by
    filter_upwards [hW] with x hx
    have hZero : (∑ i : Option (Fin m), dCut (χ i) l x) = 0 := by
      have h := congrArg (fun L : E4 →L[ℝ] ℝ => L (physicalDir l)) (hUnity x hx).2
      simpa only [dCut, _root_.sum_apply, _root_.zero_apply] using h
    simp_rw [cut_first_jet (hχ _).1 (fun j => (ha.1 j).1)]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul,
      (hUnity x hx).1, hZero, one_smul, zero_smul, add_zero]
  have hValue : physicalValueNorm a ≤ ∑ i : Option (Fin m), physicalValueNorm (cutField (χ i) a) := by
    calc
      _ ≤ ∑ k : Fin 4, ∑ i : Option (Fin m), physicalP3Norm (cutField (χ i) a k) :=
        Finset.sum_le_sum fun k _ => p3_le_sum_of_ae_eq (hVal k) (fun i _ => (hRows i).1 k)
      _ = _ := Finset.sum_comm
  have hDerivative : physicalJetNorm (physicalFirstJet a) ≤
      ∑ i : Option (Fin m), physicalJetNorm (physicalFirstJet (cutField (χ i) a)) := by
    calc
      _ ≤ ∑ l : Fin 4, ∑ k : Fin 4, ∑ i : Option (Fin m),
          physicalP3Norm (physicalFirstJet (cutField (χ i) a) l k) :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ =>
          p3_le_sum_of_ae_eq (hJet l k) (fun i _ => (hRows i).2.1 l k)
      _ = ∑ l : Fin 4, ∑ i : Option (Fin m), ∑ k : Fin 4,
          physicalP3Norm (physicalFirstJet (cutField (χ i) a) l k) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  simpa only [Finset.sum_add_distrib] using add_le_add hValue hDerivative

private theorem global_estimate_from_partition_and_caps
    (hPartition : ExpectedActualUnitBallUsesItsSmallPhysicalPartition) :
    ExpectedActualUnitBallSmoothNormalZeroP3Estimate := by
  classical
  obtain ⟨ε, hε, hCap⟩ := the_same_small_ball_cap_has_its_actual_physical_p3_estimate
  obtain ⟨m, p, χ, W, hp, hOpen, hPart⟩ := hPartition ε hε
  obtain ⟨C₀, hC₀, hInterior⟩ := the_actual_unit_ball_interior_uses_its_compact_p3_estimate
  have hχ := hPart.2.2.1
  have hLocal (i : Option (Fin m)) : ∃ A : ℝ, 0 < A ∧ ∀ b : Fin 4 → E4 → V,
      smoothSupportedNormalZero b (tsupport (χ i)) →
      physicalValueNorm b + physicalJetNorm (physicalFirstJet b) ≤ A * p3Right b := by
    cases i with
    | none =>
      refine ⟨C₀ + 1, by positivity, fun b hb => ?_⟩
      have h := hInterior (tsupport (χ none)) b (hχ none).2.1 (hχ none).2.2.1 hb.1
      unfold p3Right
      have hR := add_nonneg (p3_nonneg (physicalDiv b)) (jet_norm_nonneg (physicalCurl b))
      nlinarith [value_norm_nonneg b, mul_nonneg hC₀.le (value_norm_nonneg b)]
    | some i =>
      obtain ⟨A, hA, h⟩ := hCap (p i) (hp i)
      refine ⟨A, hA, fun b hb => ?_⟩
      exact (h (tsupport (χ (some i))) b (hχ (some i)).2.1 (hχ (some i)).2.2.1 hb).2.2.2
  choose A hA hEstimate using hLocal
  choose B hB hCut using fun i : Option (Fin m) =>
    cutoff_controls_p3_right (hχ i).1 (hχ i).2.1
  let S := ∑ i : Option (Fin m), A i * B i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (hA i).le (hB i).le
  refine ⟨ε, m, p, χ, W, S + 1, hε, hp, hOpen, hPart, by positivity, ?_⟩
  intro K a hK ha
  have hSmoothCompact (k : Fin 4) : ContDiff ℝ ∞ (a k) ∧ HasCompactSupport (a k) :=
    ⟨(ha.1 k).1, compact_support_of_subset hK (ha.1 k).2⟩
  change physicalValueNorm a + physicalJetNorm (physicalFirstJet a) ≤ (S + 1) * p3Right a
  calc
    _ ≤ ∑ i : Option (Fin m), (physicalValueNorm (cutField (χ i) a) +
        physicalJetNorm (physicalFirstJet (cutField (χ i) a))) := partition_reconstructs_p3_rows hPart ha
    _ ≤ ∑ i : Option (Fin m), A i * p3Right (cutField (χ i) a) :=
      Finset.sum_le_sum fun i _ => hEstimate i _ (cut_is_normal_zero (hχ i).1 ha)
    _ ≤ ∑ i : Option (Fin m), (A i * B i) * p3Right a := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hCut i a hSmoothCompact) (hA i).le
    _ = S * p3Right a := by
      dsimp only [S]
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (p3Right_nonneg a)

theorem the_same_unit_ball_smooth_normal_zero_fields_have_their_actual_p3_estimate :
    ExpectedActualUnitBallSmoothNormalZeroP3Estimate :=
  global_estimate_from_partition_and_caps
    OriginalUnitBallHasItsActualSmallCapPartition.the_same_unit_ball_uses_its_actual_small_physical_partition

#print axioms the_same_unit_ball_smooth_normal_zero_fields_have_their_actual_p3_estimate

#print axioms the_actual_unit_ball_interior_uses_its_compact_p3_estimate

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallSmoothNormalZeroHasItsActualP3Estimate
