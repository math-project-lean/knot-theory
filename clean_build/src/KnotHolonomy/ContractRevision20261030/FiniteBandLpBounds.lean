import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Only the finite-cover L2 estimate and bounded-band L2-to-L1 direction
needed by the actual electric coarse-band argument. No endpoint
partition or disjointness theorem is required. SOURCE ONLY until a
matching kernel-on verification receipt exists. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory Filter
open scoped ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261030.FiniteBandLpBounds
variable {T E F I : Type*} [MeasurableSpace T]
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  (eta : Measure T)

/-- A finite nonnegative majorant keeps all original restricted norms. -/
theorem lpNorm_le_mul_sum_restrict
    (q : T → E) (hq : MemLp q 2 eta) (v : T → F)
    (U : I → Set T) (J : Finset I) (hU : ∀ i ∈ J, MeasurableSet (U i))
    (C : ℝ) (hC : 0 ≤ C)
    (hdom : ∀ t, ‖v t‖ ≤ C * ∑ i ∈ J, (U i).indicator (fun t => ‖q t‖) t) :
    lpNorm v 2 eta ≤ C * ∑ i ∈ J, lpNorm q 2 (eta.restrict (U i)) := by
  classical
  let g : I → T → ℝ := fun i => (U i).indicator (fun t => ‖q t‖)
  have hg (i : I) (hi : i ∈ J) : MemLp (g i) 2 eta :=
    hq.norm.indicator (hU i hi)
  have hsum : MemLp (∑ i ∈ J, g i) 2 eta := memLp_finsetSum' J hg
  have hmono : lpNorm v 2 eta ≤ lpNorm (C • ∑ i ∈ J, g i) 2 eta := by
    apply lpNorm_mono_real (hsum.const_smul C)
    intro t
    simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, g] using hdom t
  have hnorm (i : I) (hi : i ∈ J) :
      lpNorm (g i) 2 eta = lpNorm q 2 (eta.restrict (U i)) := by
    change (eLpNorm _ 2 eta).toReal = (eLpNorm _ 2 _).toReal
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hU i hi),
      eLpNorm_norm q hq.aestronglyMeasurable.restrict]
  calc
    _ ≤ _ := hmono
    _ = C * lpNorm (∑ i ∈ J, g i) 2 eta := by
      rw [lpNorm_const_smul]
      simp only [NNReal.coe_mk, Real.nnnorm_of_nonneg hC]
    _ ≤ C * ∑ i ∈ J, lpNorm (g i) 2 eta :=
      mul_le_mul_of_nonneg_left (lpNorm_sum_le hg (by norm_num)) hC
    _ = _ := by congr 1; exact Finset.sum_congr rfl hnorm

/-- A multiplier supported in a finite cover is bounded by the sum of
those restricted L2 norms. The original field q is unchanged. -/
theorem lpNorm_smul_le_mul_sum_restrict [NormedSpace ℝ E]
    (q : T → E) (hq : MemLp q 2 eta) (b : T → ℝ)
    (U : I → Set T) (J : Finset I) (hU : ∀ i ∈ J, MeasurableSet (U i))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ t, |b t| ≤ C)
    (hcover : ∀ t, b t ≠ 0 → ∃ i ∈ J, t ∈ U i) :
    lpNorm (fun t => b t • q t) 2 eta ≤
      C * ∑ i ∈ J, lpNorm q 2 (eta.restrict (U i)) := by
  classical
  apply lpNorm_le_mul_sum_restrict eta q hq _ U J hU C hC
  intro t
  have hn (i : I) : 0 ≤ (U i).indicator (fun t => ‖q t‖) t := by
    by_cases ht : t ∈ U i <;> simp [ht, norm_nonneg]
  by_cases hz : b t = 0
  · simp only [hz,zero_smul,norm_zero]
    exact mul_nonneg hC (Finset.sum_nonneg (fun i _ => hn i))
  · obtain ⟨i,hi,hti⟩ := hcover t hz
    calc
      ‖b t • q t‖ = |b t| * ‖q t‖ := by rw [norm_smul,Real.norm_eq_abs]
      _ ≤ C * ‖q t‖ := mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)
      _ ≤ C * ∑ j ∈ J, (U j).indicator (fun t => ‖q t‖) t := by
        apply mul_le_mul_of_nonneg_left _ hC
        have h := Finset.single_le_sum (fun j _ => hn j) hi
        simpa only [indicator_of_mem hti] using h

/-- Finite grouping uses subadditivity only, so overlapping endpoints
need no measure-zero bookkeeping. -/
theorem lpNorm_restrict_le_sum
    (q : T → E) (hq : MemLp q 2 eta)
    (P : Set T) (hP : MeasurableSet P)
    (U : I → Set T) (J : Finset I) (hU : ∀ i ∈ J, MeasurableSet (U i))
    (hcover : ∀ t ∈ P, ∃ i ∈ J, t ∈ U i) :
    lpNorm q 2 (eta.restrict P) ≤ ∑ i ∈ J, lpNorm q 2 (eta.restrict (U i)) := by
  classical
  have he : lpNorm (P.indicator q) 2 eta = lpNorm q 2 (eta.restrict P) := by
    exact congrArg ENNReal.toReal (eLpNorm_indicator_eq_eLpNorm_restrict hP)
  rw [← he]
  simpa only [one_mul] using lpNorm_le_mul_sum_restrict eta q hq (P.indicator q) U J hU
    1 (by norm_num) (by
      intro t
      have hn (i : I) : 0 ≤ (U i).indicator (fun t => ‖q t‖) t := by
        by_cases ht : t ∈ U i <;> simp [ht,norm_nonneg]
      by_cases ht : t ∈ P
      · obtain ⟨i,hi,hti⟩ := hcover t ht
        simpa only [indicator_of_mem ht,indicator_of_mem hti,one_mul] using
          (Finset.single_le_sum (fun j _ => hn j) hi)
      · simp only [indicator_of_notMem ht,norm_zero,one_mul]
        exact Finset.sum_nonneg (fun i _ => hn i))

/-- Actual time L1 follows from summable norms on uniformly finite
bands covering the complement of a finite head. This is precisely the
needed direction, with no decay or exponential-weight premise. -/
theorem integrable_of_restrict_L2_summable
    (f : T → E) (hf : MemLp f 2 eta)
    (U : ℕ → Set T) (hU : ∀ n, MeasurableSet (U n))
    (L : ℝ≥0∞) (hL : L < ⊤) (hUL : ∀ n, eta (U n) ≤ L)
    (hsum : Summable (fun n => lpNorm f 2 (eta.restrict (U n))))
    (W : Set T) (hW : MeasurableSet W) (hWfin : eta W < ⊤)
    (hcover : ∀ᵐ t ∂eta, t ∉ W → ∃ n, t ∈ U n) :
    Integrable f eta := by
  let g : ℕ → T → E := fun n => (U n).indicator f
  have hg (n : ℕ) : MemLp (g n) 2 eta := hf.indicator (hU n)
  have hgn (n : ℕ) : eLpNorm (g n) 2 eta = eLpNorm f 2 (eta.restrict (U n)) :=
    eLpNorm_indicator_eq_eLpNorm_restrict (hU n)
  have he (n : ℕ) : ENNReal.ofReal (lpNorm f 2 (eta.restrict (U n))) =
      eLpNorm (g n) 2 eta := by
    rw [hgn]
    exact ENNReal.ofReal_toReal (hf.restrict (U n)).eLpNorm_ne_top
  have hsumE : (∑' n, eLpNorm (g n) 2 eta) ≠ ⊤ := by
    simpa only [he] using hsum.tsum_ofReal_ne_top
  have hlocal (n : ℕ) : eLpNorm (g n) 1 eta ≤ eLpNorm (g n) 2 eta * L^((1 : ℝ)/2) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := (1 : ℝ≥0∞)) (q := 2)
      (μ := eta.restrict (U n)) (by norm_num) hf.aestronglyMeasurable.restrict
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hU n),hgn]
    norm_num only [Measure.restrict_apply MeasurableSet.univ,univ_inter,ENNReal.toReal_one,
      ENNReal.toReal_ofNat,div_one] at h
    exact h.trans (mul_le_mul_right
      (ENNReal.rpow_le_rpow (hUL n) (by norm_num : 0 ≤ (1 : ℝ)/2)) _)
  have hsumL1 : (∑' n, eLpNorm (g n) 1 eta) < ⊤ := by
    apply (ENNReal.tsum_le_tsum hlocal).trans_lt
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hsumE)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hL.ne)
  have hhead : IntegrableOn f W eta := by
    letI : IsFiniteMeasure (eta.restrict W) := ⟨by simpa using hWfin⟩
    exact memLp_one_iff_integrable.mp ((hf.restrict W).mono_exponent (by norm_num))
  have htail : IntegrableOn f Wᶜ eta := by
    refine ⟨hf.aestronglyMeasurable.restrict,hasFiniteIntegral_iff_enorm.mpr ?_⟩
    have hdom : (fun t => ‖f t‖ₑ) ≤ᵐ[eta.restrict Wᶜ]
        (fun t => ∑' n, ‖g n t‖ₑ) := by
      filter_upwards [ae_restrict_of_ae hcover,ae_restrict_mem hW.compl] with t ht htw
      obtain ⟨n,hn⟩ := ht htw
      have heq : g n t = f t := indicator_of_mem hn f
      rw [← heq]
      exact ENNReal.le_tsum (f := fun j : ℕ => ‖g j t‖ₑ) n
    calc
      _ ≤ ∫⁻ t, ∑' n, ‖g n t‖ₑ ∂eta.restrict Wᶜ := lintegral_mono_ae hdom
      _ ≤ ∫⁻ t, ∑' n, ‖g n t‖ₑ ∂eta := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∑' n, ∫⁻ t, ‖g n t‖ₑ ∂eta :=
        lintegral_tsum (fun n => (hg n).aestronglyMeasurable.enorm)
      _ ≤ ∑' n, eLpNorm (g n) 1 eta :=
        ENNReal.tsum_le_tsum (fun _ => lintegral_enorm_le_eLpNorm_one)
      _ < ⊤ := hsumL1
  simpa only [union_compl_self,integrableOn_univ] using hhead.union htail

#print axioms lpNorm_le_mul_sum_restrict
#print axioms lpNorm_smul_le_mul_sum_restrict
#print axioms lpNorm_restrict_le_sum
#print axioms integrable_of_restrict_L2_summable
end KnotHolonomy.ContractRevision20261030.FiniteBandLpBounds
end
