import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped _root_.Topology ENNReal NNReal BigOperators
set_option maxHeartbeats 610000000
set_option maxRecDepth 129000
set_option synthInstance.maxHeartbeats 2500000
set_option synthInstance.maxSize 5600
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 3500000
set_option maxHeartbeats 840000000
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryDenseSmoothFrameEstimateControlsTheActualUnweightedNativeSlotOfTheCompletion

universe u

private theorem restrictedContinuous {Y : Type*} [MeasurableSpace Y]
    {G : Type} [NormedAddCommGroup G] {ρ : Measure Y} (S : Set Y) :
    Continuous (fun f : Lp G 2 ρ => eLpNorm f 2 (ρ.restrict S)) := by
  let B : Lp G 2 ρ → Lp G 2 (ρ.restrict S) := fun f =>
    ((Lp.memLp f).restrict S).toLp f
  have hB : LipschitzWith 1 B := by
    intro f g
    dsimp only [B]
    rw [Lp.edist_toLp_toLp, Lp.edist_def, ENNReal.coe_one, one_mul]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  simpa only [B, Lp.enorm_toLp] using hB.continuous.enorm

private theorem restrictedSub {Y : Type*} [MeasurableSpace Y]
    {G : Type} [NormedAddCommGroup G] {ρ : Measure Y} (S : Set Y)
    (f g : Lp G 2 ρ) :
    eLpNorm (f - g : Lp G 2 ρ) 2 (ρ.restrict S) =
    eLpNorm (fun y => f y - g y) 2 (ρ.restrict S) :=
  eLpNorm_congr_ae (ae_restrict_of_ae (Lp.coeFn_sub f g))

private theorem wordBound {V : Type} [MeasurableSpace V]
    {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {ι : Type} [Fintype ι] {ρ : Measure V} {D : ℝ} (hD : 0 ≤ D)
    (f : V → E) (r : ι → V → F) (hf : AEStronglyMeasurable f ρ)
    (hr : ∀ i, AEStronglyMeasurable (r i) ρ)
    (h : ∀ᵐ z ∂ρ, ‖f z‖ ≤ D * ∑ i, ‖r i z‖) :
    eLpNorm f 2 ρ ≤ ENNReal.ofReal D * ∑ i, eLpNorm (r i) 2 ρ := by
  let g : ι → V → ℝ := fun i z => ‖r i z‖
  calc
    _ ≤ eLpNorm (D • ∑ i, g i) 2 ρ := by
      apply eLpNorm_mono_ae_real hf
      simpa only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, g] using h
    _ = ENNReal.ofReal D * eLpNorm (∑ i, g i) 2 ρ := by
      rw [eLpNorm_const_smul, Real.enorm_of_nonneg hD]
    _ ≤ ENNReal.ofReal D * ∑ i, eLpNorm (g i) 2 ρ :=
      mul_le_mul_right (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)) _
    _ = _ := by
      congr 1
      exact Finset.sum_congr rfl fun i _ => eLpNorm_norm _ (hr i)

theorem the_literal_local_estimate_from_smooth_coordinate_words_passes_to_every_native_jet_without_changing_its_measure :
  ∀ {P X : Type u} [MeasurableSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : Type} [MeasurableSpace V] {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type} [Fintype ι] (μ : Measure P) (ν : Measure V)
    (U : Set P) (K : Set V) (q : V → P) (c : ℝ≥0∞) (D : ℝ)
    (A : X →L[ℝ] Lp E 2 μ) (R : ι → X →L[ℝ] Lp F 2 ν) (s : Set X),
    Dense s → MeasurableSet U → MeasurableSet K →
    AEMeasurable q (ν.restrict K) → c ≠ ⊤ → 0 ≤ D →
    μ.restrict U ≤ c • Measure.map q (ν.restrict K) →
    (∀ x ∈ s, ∀ᵐ z ∂(ν.restrict K), ‖A x (q z)‖ ≤ D * ∑ i, ‖R i x z‖) →
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ x : X, eLpNorm (A x) 2 (μ.restrict U) ≤
        ENNReal.ofReal L * ∑ i, eLpNorm (R i x) 2 (ν.restrict K)) ∧
      ∀ a : ℕ → X,
        (∀ i, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
          eLpNorm (fun z => R i (a m) z - R i (a n) z) 2 (ν.restrict K) < ENNReal.ofReal ε) →
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
          eLpNorm (fun p => A (a m) p - A (a n) p) 2 (μ.restrict U) < ENNReal.ofReal ε := by
  intro P X _ _ _ V _ E F _ _ _ _ ι _ μ ν U K q c D A R s hs _ _ hq hc hD hμ hcore
  let b : ℝ≥0∞ := c ^ (1 / (2 : ℝ≥0∞)).toReal
  have hb : b ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc
  let L := b.toReal * D
  have hL : 0 ≤ L := mul_nonneg ENNReal.toReal_nonneg hD
  have hest : ∀ x : X, eLpNorm (A x) 2 (μ.restrict U) ≤
      ENNReal.ofReal L * ∑ i, eLpNorm (R i x) 2 (ν.restrict K) := by
    refine hs.induction (P := fun x => eLpNorm (A x) 2 (μ.restrict U) ≤
      ENNReal.ofReal L * ∑ i, eLpNorm (R i x) 2 (ν.restrict K)) ?_ ?_
    · intro x hx
      have hmap : AEStronglyMeasurable (A x) (Measure.map q (ν.restrict K)) :=
        (Lp.stronglyMeasurable (A x)).aestronglyMeasurable
      calc
        _ ≤ b * eLpNorm (A x) 2 (Measure.map q (ν.restrict K)) :=
          eLpNorm_le_of_measure_le_smul hμ
        _ = b * eLpNorm (⇑(A x) ∘ q) 2 (ν.restrict K) := by
          rw [eLpNorm_map_measure hmap hq]
        _ ≤ b * (ENNReal.ofReal D * ∑ i, eLpNorm (R i x) 2 (ν.restrict K)) :=
          mul_le_mul_right (wordBound hD (⇑(A x) ∘ q) (fun i => ⇑(R i x))
            (hmap.comp_aemeasurable hq)
            (fun i => (Lp.stronglyMeasurable (R i x)).aestronglyMeasurable) (hcore x hx)) _
        _ = _ := by
          rw [← mul_assoc, show ENNReal.ofReal L = b * ENNReal.ofReal D by
            rw [show L = b.toReal * D from rfl, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal hb]]
    · exact isClosed_le ((restrictedContinuous (G := E) (ρ := μ) U).comp A.continuous)
        ((ENNReal.continuous_const_mul (a := ENNReal.ofReal L) ENNReal.ofReal_ne_top).comp
          (continuous_finsetSum Finset.univ fun i _ =>
            (restrictedContinuous (G := F) (ρ := ν) K).comp (R i).continuous))
  refine ⟨L, hL, hest, ?_⟩
  intro a ha ε hε
  let d := 1 + L * (Fintype.card ι : ℝ)
  have hd : 0 < d := by unfold d; positivity
  let δ := ε / d
  have hδ : 0 < δ := div_pos hε hd
  obtain ⟨N, hN⟩ := Classical.axiomOfChoice (fun i => ha i δ hδ)
  refine ⟨Finset.univ.sup N, ?_⟩
  intro m hm n hn
  have h := hest (a m - a n)
  rw [map_sub, restrictedSub] at h
  refine h.trans_lt ?_
  calc
    _ ≤ ENNReal.ofReal L * ∑ _i : ι, ENNReal.ofReal δ := by
      apply mul_le_mul_right
      refine Finset.sum_le_sum fun i hi => ?_
      rw [map_sub, restrictedSub]
      have hiN := Finset.le_sup (f := N) hi
      exact (hN i m (hiN.trans hm) n (hiN.trans hn)).le
    _ = ENNReal.ofReal (L * ((Fintype.card ι : ℝ) * δ)) := by
      rw [Finset.sum_const, Finset.card_univ, ← ENNReal.ofReal_nsmul,
        nsmul_eq_mul, ENNReal.ofReal_mul hL]
    _ < ENNReal.ofReal ε := by
      apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
      have he : d * δ = ε := mul_div_cancel₀ ε hd.ne'
      unfold d at he
      rw [add_mul, one_mul, mul_assoc] at he
      exact (lt_add_of_pos_left _ hδ).trans_eq he

end KnotHolonomy.ProofExecution20261113.OriginalEveryDenseSmoothFrameEstimateControlsTheActualUnweightedNativeSlotOfTheCompletion
