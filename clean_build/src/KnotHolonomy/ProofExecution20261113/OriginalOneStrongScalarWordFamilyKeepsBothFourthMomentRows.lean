import KnotHolonomy.ProofExecution20261113.OriginalTheSameInteriorCutControlsEveryScalarWeakFourthMoment
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import Mathlib.Data.Set.Finite.List

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball D)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalTheSameInteriorCutControlsEveryScalarWeakFourthMoment

namespace KnotHolonomy.ProofExecution20261113.OriginalOneStrongScalarWordFamilyKeepsBothFourthMomentRows

private abbrev Word := List (Fin 4)
private abbrev Row (O : Set E4) := Lp ℝ 2 (volume.restrict O)
private abbrev PairIndex := ℕ × ℕ

private theorem longer (l : Word) (hl : l.length ≤ 2) (i : Fin 4) :
    (i :: l).length ≤ 3 :=
  Nat.succ_le_succ hl

private theorem shorter (l : Word) (hl : l.length ≤ 2) : l.length ≤ 3 :=
  Nat.le_trans hl (by decide : 2 ≤ 3)

/- Take the finite maximum in an arbitrary normed group. This avoids
   constructing limits of the L² classes merely to bound their norms. -/
private theorem finite_bound {X : Type} [NormedAddCommGroup X] (a : ℕ → Word → X)
    (h : ∀ l : Word, l.length ≤ 3 → CauchySeq (fun n => a n l)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (l : Word), l.length ≤ 3 → ‖a n l‖ ≤ B := by
  classical
  let W := {l : Word // l.length ≤ 3}
  let _ : Finite W := List.finite_length_le (Fin 4) 3
  have hb (w : W) : ∃ b : ℝ, ∀ n, ‖a n w.val‖ ≤ b := by
    obtain ⟨R, _, hR⟩ := cauchySeq_bdd (h w.val w.property)
    refine ⟨R + ‖a 0 w.val‖, ?_⟩
    intro n
    have hd : dist (a n w.val) (a 0 w.val) ≤ R := (hR n 0).le
    rw [dist_eq_norm] at hd
    exact (norm_le_norm_sub_add (a n w.val) (a 0 w.val)).trans (add_le_add hd le_rfl)
  choose b hbound using hb
  obtain ⟨B, hB⟩ := (Set.finite_range b).bddAbove
  refine ⟨max B 0, le_max_right B 0, ?_⟩
  intro n l hl
  let w : W := ⟨l, hl⟩
  have hw : b w ≤ B := hB (Set.mem_range_self w)
  exact (hbound w n).trans (hw.trans (le_max_left B 0))

private theorem scalar_pair (x y : ℝ) : inner ℝ x y = y • x := by
  rw [Real.inner_apply, smul_eq_mul, mul_comm]

private theorem word_direction (O : Set E4) (a : Word → Row O)
    (h : OrderedWeakJets O 3 a) (l : Word) (hl : l.length ≤ 2) (i : Fin 4) :
    weakSixLocalDirection O (⇑(a l)) (⇑(a (i :: l))) i := by
  intro φ hφ hc hs
  have ht := h l i (Nat.lt_succ_of_le hl) φ hφ hc hs
  simp only [scalar_pair] at ht
  exact ht

private theorem test_sub (ν : Measure E4) (φ f u : E4 → ℝ)
    (hφ : MemLp φ 2 ν) (hf : MemLp f 2 ν) (hu : MemLp u 2 ν) :
    (∫ x, φ x • (f - u) x ∂ν) =
      (∫ x, φ x • f x ∂ν) - (∫ x, φ x • u x ∂ν) := by
  have h₁ : Integrable (fun x => φ x * f x) ν := hφ.integrable_mul hf
  have h₂ : Integrable (fun x => φ x * u x) ν := hφ.integrable_mul hu
  simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
  exact integral_sub h₁ h₂

private theorem sub_sign (a b : ℝ) : -a - -b = -(a - b) := by abel

private theorem subtract_direction (O : Set E4) (i : Fin 4) (f g u v : Row O)
    (h : weakSixLocalDirection O (⇑f) (⇑g) i)
    (k : weakSixLocalDirection O (⇑u) (⇑v) i) :
    weakSixLocalDirection O (⇑f - ⇑u) (⇑g - ⇑v) i := by
  intro φ hφ hc hs
  have hp : MemLp φ 2 (volume.restrict O) := hφ.continuous.memLp_of_hasCompactSupport hc
  have hd : ContDiff ℝ ∞ (D φ i) :=
    (ContinuousLinearMap.apply ℝ ℝ (S4StereographicMetric.basis i)).contDiff.comp
      (hφ.fderiv_right (by simp))
  have hdp : MemLp (D φ i) 2 (volume.restrict O) := hd.continuous.memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ (S4StereographicMetric.basis i))
  rw [test_sub (volume.restrict O) φ (⇑g) (⇑v) hp (Lp.memLp g) (Lp.memLp v),
    test_sub (volume.restrict O) (D φ i) (⇑f) (⇑u) hdp (Lp.memLp f) (Lp.memLp u),
    h φ hφ hc hs, k φ hφ hc hs, sub_sign]

private abbrev Estimate (O K : Set E4) (C : ℝ) : Prop :=
  ∀ (f : E4 → ℝ) (g : Fin 4 → E4 → ℝ),
    MemLp f 2 (volume.restrict O) →
    (∀ i, MemLp (g i) 2 (volume.restrict O) ∧ weakSixLocalDirection O f (g i) i) →
    MemLp f 4 (volume.restrict K) ∧
    (eLpNorm f 4 (volume.restrict K)).toReal ≤ C *
      ((eLpNorm f 2 (volume.restrict O)).toReal +
        ∑ i, (eLpNorm (g i) 2 (volume.restrict O)).toReal)

private theorem uniform_cost (B C x : ℝ) (y : Fin 4 → ℝ)
    (hC : 0 ≤ C) (hx : x ≤ B) (hy : ∀ i, y i ≤ B) :
    C * (x + ∑ i, y i) ≤ C * (B + ∑ _i : Fin 4, B) :=
  mul_le_mul_of_nonneg_left (add_le_add hx (Finset.sum_le_sum fun i _ => hy i)) hC

private theorem single_row (O K : Set E4) (B C : ℝ) (hC : 0 ≤ C) (est : Estimate O K C)
    (u : Word → Row O) (hu : OrderedWeakJets O 3 u)
    (hb : ∀ l : Word, l.length ≤ 3 → ‖u l‖ ≤ B) (l : Word) (hl : l.length ≤ 2) :
    MemLp (⇑(u l)) 4 (volume.restrict K) ∧
    (eLpNorm (⇑(u l)) 4 (volume.restrict K)).toReal ≤ C * (B + ∑ _i : Fin 4, B) ∧
    ∀ i, weakSixLocalDirection O (⇑(u l)) (⇑(u (i :: l))) i := by
  have hw := word_direction O u hu l hl
  obtain ⟨hm, he⟩ := est (⇑(u l)) (fun i => ⇑(u (i :: l))) (Lp.memLp (u l))
    (fun i => ⟨Lp.memLp (u (i :: l)), hw i⟩)
  have hb' (w : Word) (hw' : w.length ≤ 3) :
      (eLpNorm (⇑(u w)) 2 (volume.restrict O)).toReal ≤ B :=
    (Lp.norm_def (u w)).symm.le.trans (hb w hw')
  exact ⟨hm, he.trans (uniform_cost B C
    (eLpNorm (⇑(u l)) 2 (volume.restrict O)).toReal
    (fun i => (eLpNorm (⇑(u (i :: l))) 2 (volume.restrict O)).toReal)
    hC (hb' l (shorter l hl)) (fun i => hb' (i :: l) (longer l hl i))), hw⟩

private theorem difference_step (O K : Set E4) (C : ℝ) (est : Estimate O K C)
    (u v : Word → Row O) (hu : OrderedWeakJets O 3 u) (hv : OrderedWeakJets O 3 v)
    (l : Word) (hl : l.length ≤ 2) :
    eLpNorm (⇑(u l) - ⇑(v l)) 4 (volume.restrict K) ≠ (⊤ : ℝ≥0∞) ∧
    (eLpNorm (⇑(u l) - ⇑(v l)) 4 (volume.restrict K)).toReal ≤ C *
      (dist (u l) (v l) + ∑ i, dist (u (i :: l)) (v (i :: l))) := by
  have hm (w : Word) : MemLp (⇑(u w) - ⇑(v w)) 2 (volume.restrict O) :=
    (Lp.memLp (u w)).sub (Lp.memLp (v w))
  have hw (i : Fin 4) :
      weakSixLocalDirection O (⇑(u l) - ⇑(v l)) (⇑(u (i :: l)) - ⇑(v (i :: l))) i :=
    subtract_direction O i (u l) (u (i :: l)) (v l) (v (i :: l))
      (word_direction O u hu l hl i) (word_direction O v hv l hl i)
  obtain ⟨hm4, he⟩ := est (⇑(u l) - ⇑(v l)) (fun i => ⇑(u (i :: l)) - ⇑(v (i :: l)))
    (hm l) (fun i => ⟨hm (i :: l), hw i⟩)
  refine ⟨hm4.eLpNorm_ne_top, ?_⟩
  simp only [Lp.dist_def]
  exact he

private theorem fourth_limit (C : ℝ) (F : PairIndex → ℝ≥0∞)
    (x : PairIndex → ℝ) (y : Fin 4 → PairIndex → ℝ)
    (hs : ∀ p, F p ≠ (⊤ : ℝ≥0∞) ∧ (F p).toReal ≤ C * (x p + ∑ i, y i p))
    (hx : Tendsto x atTop (𝓝 0)) (hy : ∀ i, Tendsto (y i) atTop (𝓝 0)) :
    Tendsto F atTop (𝓝 0) := by
  have hsum : Tendsto (fun p => ∑ i, y i p) atTop (𝓝 0) := by
    have ht := tendsto_finsetSum (f := y) (a := fun _ => (0 : ℝ))
      Finset.univ (fun i _ => hy i)
    simpa only [Finset.sum_const_zero] using ht
  have hlim : Tendsto (fun p => C * (x p + ∑ i, y i p)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hx.add hsum).const_mul C
  refine (ENNReal.tendsto_toReal_zero_iff (f := F) (fun p => (hs p).1)).mp ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => ENNReal.toReal_nonneg) (fun p => (hs p).2)

private theorem family_limit (O K : Set E4) (C : ℝ) (est : Estimate O K C)
    (a : ℕ → Word → Row O) (ha : ∀ n, OrderedWeakJets O 3 (a n))
    (hseq : ∀ l : Word, l.length ≤ 3 → CauchySeq (fun n => a n l))
    (l : Word) (hl : l.length ≤ 2) :
    Tendsto (fun p : PairIndex =>
      eLpNorm (⇑(a p.1 l) - ⇑(a p.2 l)) 4 (volume.restrict K)) atTop (𝓝 0) := by
  have hdist (w : Word) (hw : w.length ≤ 3) :
      Tendsto (fun p : PairIndex => dist (a p.1 w) (a p.2 w)) atTop (𝓝 0) :=
    cauchySeq_iff_tendsto_dist_atTop_0.mp (hseq w hw)
  exact fourth_limit C
    (fun p => eLpNorm (⇑(a p.1 l) - ⇑(a p.2 l)) 4 (volume.restrict K))
    (fun p => dist (a p.1 l) (a p.2 l))
    (fun i p => dist (a p.1 (i :: l)) (a p.2 (i :: l)))
    (fun p => difference_step O K C est (a p.1) (a p.2) (ha p.1) (ha p.2) l hl)
    (hdist l (shorter l hl)) (fun i => hdist (i :: l) (longer l hl i))

theorem one_strong_scalar_word_family_keeps_both_fourth_moment_rows :
∀ (O K : Set E4), IsOpen O → O ⊆ Ball → IsCompact K → K ⊆ O →
  ∀ a : ℕ → List (Fin 4) → Lp ℝ 2 (volume.restrict O),
    (∀ n, OrderedWeakJets O 3 (a n)) →
    (∀ l : List (Fin 4), l.length ≤ 3 → CauchySeq (fun n => a n l)) →
    ∃ D : ℝ, 0 ≤ D ∧
      (∀ (n : ℕ) (l : List (Fin 4)), l.length ≤ 2 →
        MemLp (⇑(a n l)) 4 (volume.restrict K) ∧
        (eLpNorm (⇑(a n l)) 4 (volume.restrict K)).toReal ≤ D ∧
        ∀ i, weakSixLocalDirection O (⇑(a n l)) (⇑(a n (i :: l))) i) ∧
      ∀ l : List (Fin 4), l.length ≤ 2 →
        Tendsto (fun p : ℕ × ℕ =>
          eLpNorm (⇑(a p.1 l) - ⇑(a p.2 l)) 4 (volume.restrict K)) atTop (𝓝 0) := by
  intro O K hO hOB hK hKO a ha hseq
  obtain ⟨C, hC, localEstimate⟩ :=
    the_same_interior_cut_controls_every_scalar_weak_fourth_moment O K hO hOB hK hKO
  obtain ⟨B, hB, bound⟩ := finite_bound (X := Row O) a hseq
  have hsum : 0 ≤ ∑ _i : Fin 4, B := Finset.sum_nonneg (fun _ _ => hB)
  exact ⟨C * (B + ∑ _i : Fin 4, B), mul_nonneg hC (add_nonneg hB hsum),
    fun n => single_row O K B C hC localEstimate (a n) (ha n) (bound n),
    family_limit O K C localEstimate a ha hseq⟩

private theorem checkedExpected :
  ∀ (O K : Set E4), IsOpen O → O ⊆ Ball → IsCompact K → K ⊆ O →
  ∀ a : ℕ → List (Fin 4) → Lp ℝ 2 (volume.restrict O),
    (∀ n, OrderedWeakJets O 3 (a n)) →
    (∀ l : List (Fin 4), l.length ≤ 3 → CauchySeq (fun n => a n l)) →
    ∃ D : ℝ, 0 ≤ D ∧
      (∀ (n : ℕ) (l : List (Fin 4)), l.length ≤ 2 →
        MemLp (⇑(a n l)) 4 (volume.restrict K) ∧
        (eLpNorm (⇑(a n l)) 4 (volume.restrict K)).toReal ≤ D ∧
        ∀ i, weakSixLocalDirection O (⇑(a n l)) (⇑(a n (i :: l))) i) ∧
      ∀ l : List (Fin 4), l.length ≤ 2 →
        Tendsto (fun p : ℕ × ℕ =>
          eLpNorm (⇑(a p.1 l) - ⇑(a p.2 l)) 4 (volume.restrict K)) atTop (𝓝 0) := one_strong_scalar_word_family_keeps_both_fourth_moment_rows

end KnotHolonomy.ProofExecution20261113.OriginalOneStrongScalarWordFamilyKeepsBothFourthMomentRows
