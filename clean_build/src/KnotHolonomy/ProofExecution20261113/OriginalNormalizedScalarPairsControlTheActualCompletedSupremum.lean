import KnotHolonomy.ProofExecution20261113.OriginalScalarHeightCutoffsControlTheActualSuperlevelMeasures
import KnotHolonomy.ProofExecution20261113.OriginalTwoLevelScalarTestControlsTheCompletedSupremum

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalScalarHeightCutoffsControlTheActualSuperlevelMeasures
open KnotHolonomy.ProofExecution20261113.OriginalTwoLevelScalarTestControlsTheCompletedSupremum

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedScalarPairsControlTheActualCompletedSupremum

universe u

private theorem restrictedSecondNorm {X : Type u} [MeasurableSpace X]
    (μ : Measure X) (E : Set X) (hE : MeasurableSet E)
    (b : X → ℝ) (hb : MemLp b 8 μ) (B : ℝ≥0)
    (hbB : eLpNorm b 8 μ ≤ (B : ℝ≥0∞)) :
    eLpNorm (E.indicator b) 2 μ ≤ (B : ℝ≥0∞) * (μ E) ^ (3 / 8 : ℝ) := by
  let p := ENNReal.ofReal (8 / 3)
  have hp : 0 < p := ENNReal.ofReal_pos.mpr (by norm_num)
  have hpt : p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpR : p.toReal = 8 / 3 := ENNReal.toReal_ofReal (by norm_num)
  have h8 : (8 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hi : p⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hp.ne'
  have h2 : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  let _ : ENNReal.HolderTriple 8 p 2 := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h8, hi⟩) h2).mp
    rw [ENNReal.toReal_add h8 hi, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_inv, hpR]
    norm_num
  let χ := E.indicator (fun _ => (1 : ℝ))
  have hχ : AEStronglyMeasurable χ μ := aestronglyMeasurable_const.indicator hE
  have hnorm : eLpNorm χ p μ = (μ E) ^ (3 / 8 : ℝ) := by
    unfold χ
    rw [eLpNorm_indicator_const hE.nullMeasurableSet hp.ne' hpt, hpR]
    norm_num
  have heq : E.indicator b = b • χ := by
    funext x
    change E.indicator b x = b x * E.indicator (fun _ => (1 : ℝ)) x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  rw [heq]
  have hh := eLpNorm_smul_le_mul_eLpNorm (p := 8) (q := p) (r := 2)
    hb.aestronglyMeasurable hχ
  rw [hnorm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hbB bot_le)

private theorem realLevelStep {X : Type u} [MeasurableSpace X]
    (μ : Measure X) (a b : X → ℝ) (ha : MemLp a 2 μ)
    (hb : MemLp b 8 μ) (C K B : ℝ≥0) (hbB : eLpNorm b 8 μ ≤ (B : ℝ≥0∞))
    (s t : ℝ) (hs : 0 < s) (hst : s < t)
    (hE : MeasurableSet {q | s ≤ ‖a q‖})
    (hcut : (μ {q | t ≤ ‖a q‖}) ^ (1 / 4 : ℝ) ≤ (C : ℝ≥0∞) *
      ((μ {q | s ≤ ‖a q‖}) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (2 * (K : ℝ) / (t - s)) *
          eLpNorm (({q | s ≤ ‖a q‖} : Set X).indicator b) 2 μ)) :
    (μ {q | t ≤ ‖a q‖}).toReal ^ (1 / 4 : ℝ) ≤
      (C : ℝ) * ((μ {q | s ≤ ‖a q‖}).toReal ^ (1 / 2 : ℝ) +
        ((2 * K * B : ℝ≥0) : ℝ) / (t - s) *
          (μ {q | s ≤ ‖a q‖}).toReal ^ (3 / 8 : ℝ)) := by
  let E : Set X := {q | s ≤ ‖a q‖}
  let c := 2 * (K : ℝ) / (t - s)
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (by norm_num) K.property) (sub_nonneg.mpr hst.le)
  have hs' : (⟨s, hs.le⟩ : ℝ≥0) ≠ 0 := by
    intro he
    exact hs.ne' (congrArg (fun z : ℝ≥0 => (z : ℝ)) he)
  have hfin : μ E ≠ ⊤ :=
    (ha.meas_ge_lt_top (by norm_num) (by simp) hs').ne
  have hhalf : (μ E) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin
  have heighth : (μ E) ^ (3 / 8 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin
  have hprod : ENNReal.ofReal c * ((B : ℝ≥0∞) * (μ E) ^ (3 / 8 : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top heighth)
  have hbound : (μ {q | t ≤ ‖a q‖}) ^ (1 / 4 : ℝ) ≤ (C : ℝ≥0∞) *
      ((μ E) ^ (1 / 2 : ℝ) + ENNReal.ofReal c * ((B : ℝ≥0∞) * (μ E) ^ (3 / 8 : ℝ))) := by
    refine hcut.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) bot_le)
    exact mul_le_mul_of_nonneg_left (restrictedSecondNorm μ E hE b hb B hbB) bot_le
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.mpr ⟨hhalf, hprod⟩)) hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hhalf hprod, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.coe_toReal, ENNReal.coe_toReal,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hr
  refine hr.trans_eq ?_
  push_cast
  dsimp only [c, E]
  ring

theorem normalized_scalar_pairs_control_the_actual_completed_supremum :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let g := S.metricData.metric;
  let μ := S.measure;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions →
  ∀ B : ℝ≥0, ∃ L : ℝ, 0 < L ∧
    let H := fun a b : P → ℝ =>
      Continuous a ∧ (∀ q, 0 ≤ b q) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => a q ^ 2) ∧
      (∀ q (v : TangentSpace (𝓡 4) q),
        ‖mvfderiv (𝓡 4) (fun x => a x ^ 2) q v‖ ≤
          2 * ‖a q‖ * b q * Real.sqrt (g.tensor q v v)) ∧
      MemLp a 2 μ ∧ MemLp b 2 μ ∧ eLpNorm a 2 μ ≤ 1 ∧
      MemLp b 8 μ ∧ eLpNorm b 8 μ ≤ (B : ℝ≥0∞);
    (∀ a b : P → ℝ, H a b →
      (∀ᵐ q ∂μ, ‖a q‖ ≤ L) ∧ eLpNorm a ∞ μ ≤ ENNReal.ofReal L) ∧
    (∀ a b : ℕ → P → ℝ, (∀ n, H (a n) (b n)) →
      ∀ (N : ℕ → ℝ) (N₀ : ℝ), Tendsto N atTop (𝓝 N₀) → (∀ n, 0 ≤ N n) →
      ∀ A : P → ℝ, (∀ᵐ q ∂μ, Tendsto (fun n => N n * a n q) atTop (𝓝 (A q))) →
        ∀ᵐ q ∂μ, ‖A q‖ ≤ L * N₀) := by
  intro K disk ν omega S G P g μ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro hGeom B
  obtain ⟨C, k, hcut⟩ := scalar_height_cutoffs_control_the_actual_superlevel_measures S hGeom
  let D : ℝ≥0 := 2 * k * B
  obtain ⟨L, hL, hbound, hlim⟩ :=
    two_level_scalar_test_controls_the_completed_supremum P μ C D
  refine ⟨L, hL, ?_⟩
  intro H
  have htest (a b : P → ℝ) (h : H a b) :
      AEMeasurable a μ ∧ MemLp a 2 μ ∧ eLpNorm a 2 μ ≤ 1 ∧
        (∀ s t : ℝ, 0 < s → s < t →
          (μ {q | t ≤ ‖a q‖}).toReal ^ (1 / 4 : ℝ) ≤
            (C : ℝ) * ((μ {q | s ≤ ‖a q‖}).toReal ^ (1 / 2 : ℝ) +
              (D : ℝ) / (t - s) * (μ {q | s ≤ ‖a q‖}).toReal ^ (3 / 8 : ℝ))) := by
    obtain ⟨ha, hb, hsq, hgrad, ha2, hb2, hn, hb8, hB⟩ := h
    refine ⟨ha2.aestronglyMeasurable.aemeasurable, ha2, hn, ?_⟩
    intro s t hs hst
    exact realLevelStep μ a b ha2 hb8 C k B hB s t hs hst
      (isClosed_le continuous_const ha.norm).measurableSet
      (hcut a b ha hb hsq hgrad ha2 hb2 s t hs hst)
  constructor
  · intro a b h
    exact hbound a (htest a b h)
  · intro a b h N N₀ hN hp A hA
    exact hlim a (fun n => htest (a n) (b n) (h n)) N N₀ hN hp A hA

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let g := S.metricData.metric;
  let μ := S.measure;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions →
  ∀ B : ℝ≥0, ∃ L : ℝ, 0 < L ∧
    let H := fun a b : P → ℝ =>
      Continuous a ∧ (∀ q, 0 ≤ b q) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => a q ^ 2) ∧
      (∀ q (v : TangentSpace (𝓡 4) q),
        ‖mvfderiv (𝓡 4) (fun x => a x ^ 2) q v‖ ≤
          2 * ‖a q‖ * b q * Real.sqrt (g.tensor q v v)) ∧
      MemLp a 2 μ ∧ MemLp b 2 μ ∧ eLpNorm a 2 μ ≤ 1 ∧
      MemLp b 8 μ ∧ eLpNorm b 8 μ ≤ (B : ℝ≥0∞);
    (∀ a b : P → ℝ, H a b →
      (∀ᵐ q ∂μ, ‖a q‖ ≤ L) ∧ eLpNorm a ∞ μ ≤ ENNReal.ofReal L) ∧
    (∀ a b : ℕ → P → ℝ, (∀ n, H (a n) (b n)) →
      ∀ (N : ℕ → ℝ) (N₀ : ℝ), Tendsto N atTop (𝓝 N₀) → (∀ n, 0 ≤ N n) →
      ∀ A : P → ℝ, (∀ᵐ q ∂μ, Tendsto (fun n => N n * a n q) atTop (𝓝 (A q))) →
        ∀ᵐ q ∂μ, ‖A q‖ ≤ L * N₀) := normalized_scalar_pairs_control_the_actual_completed_supremum.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNormalizedScalarPairsControlTheActualCompletedSupremum
