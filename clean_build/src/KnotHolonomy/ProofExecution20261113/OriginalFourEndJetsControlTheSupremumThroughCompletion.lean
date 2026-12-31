import KnotHolonomy.ProofExecution20261113.OriginalEndJetsSupplyTheFirstEighthNormAndSquaredKato
import KnotHolonomy.ProofExecution20261113.OriginalScalarPairsControlTheActualSupremumAtEveryScale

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
open KnotHolonomy.ProofExecution20261113.OriginalEndJetsSupplyTheFirstEighthNormAndSquaredKato
open KnotHolonomy.ProofExecution20261113.OriginalScalarPairsControlTheActualSupremumAtEveryScale

namespace KnotHolonomy.ProofExecution20261113.OriginalFourEndJetsControlTheSupremumThroughCompletion

universe u

private theorem four_jet_constant {B : ℝ≥0} {C N : ℝ}
    (hN : 0 ≤ N) :
    ENNReal.ofReal N * (B : ℝ≥0∞) ≤ ENNReal.ofReal (max C (B : ℝ) * N) := by
  calc
    _ = ENNReal.ofReal (N * (B : ℝ)) := by
      rw [ENNReal.ofReal_mul hN, ENNReal.ofReal_coe_nnreal]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      rw [mul_comm N]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hN)

private theorem strong_jet_norm_limit
    {X : Type u} [MeasurableSpace X] {μ : Measure X} {p j : ℕ}
    (a : ℕ → X → CovariantSobolev.JetValue (n := 4)
      (r := Module.finrank ℝ ASDWeightedGauge.EndModel) p j)
    (ha : ∀ n, MemLp (a n) 2 μ)
    (f : Lp (CovariantSobolev.JetValue (n := 4)
      (r := Module.finrank ℝ ASDWeightedGauge.EndModel) p j) 2 μ)
    (h : Tendsto (fun n => (ha n).toLp (a n)) atTop (𝓝 f)) :
    Tendsto (fun n => (eLpNorm (a n) 2 μ).toReal) atTop (𝓝 ‖f‖) := by
  exact h.norm.congr' (Eventually.of_forall fun n => Lp.norm_toLp (a n) (ha n))

private theorem first_jet_limit_bound
    {X : Type u} [MeasurableSpace X] {μ : Measure X} {p k : ℕ}
    (a : ℕ → X → CovariantSobolev.JetValue (n := 4)
      (r := Module.finrank ℝ ASDWeightedGauge.EndModel) p k)
    (ha : ∀ n, MemLp (a n) 2 μ)
    (f : Lp (CovariantSobolev.JetValue (n := 4)
      (r := Module.finrank ℝ ASDWeightedGauge.EndModel) p k) 2 μ)
    (h : Tendsto (fun n => (ha n).toLp (a n)) atTop (𝓝 f))
    (L : ℝ) (N : ℕ → ℝ) (N₀ : ℝ)
    (hN : Tendsto N atTop (𝓝 N₀))
    (hb : ∀ n, ∀ᵐ q ∂μ, ‖a n q‖ ≤ L * N n) :
    (∀ᵐ q ∂μ, ‖f q‖ ≤ L * N₀) ∧
    eLpNorm (⇑f) ∞ μ ≤ ENNReal.ofReal (L * N₀) := by
  obtain ⟨σ, hσ, hconv⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  have hbound : ∀ᵐ q ∂μ, ∀ n, ‖(ha n).toLp (a n) q‖ ≤ L * N n := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [(ha n).coeFn_toLp, hb n] with q he hq
    exact (congrArg norm he).le.trans hq
  have hright : Tendsto (fun n => L * N (σ n)) atTop (𝓝 (L * N₀)) :=
    tendsto_const_nhds.mul (hN.comp hσ.tendsto_atTop)
  have hlim : ∀ᵐ q ∂μ, ‖f q‖ ≤ L * N₀ := by
    filter_upwards [hconv, hbound] with q hq hbq
    exact le_of_tendsto_of_tendsto' hq.norm hright (fun n => hbq (σ n))
  refine ⟨hlim, ?_⟩
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  exact eLpNormEssSup_le_of_ae_bound hlim

theorem original_four_end_jets_control_the_supremum_through_completion :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let H := S.endGeometry
  let g := S.metricData.metric
  let D := S.nativeEnd
  let μ := S.measure
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V)
  let RE := fun {p : ℕ} (T : Tensor p) (k : ℕ) =>
    CovariantSobolev.weightedJet F g D.val ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T k;
  let J := CovariantSobolev.JetValue (n := 4) (r := Module.finrank ℝ F)
  S.GeometryConditions →
  ∃ L : ℝ, 0 < L ∧
    ∀ p k : ℕ,
    (∀ (T : Tensor p), CovariantSobolev.SmoothTensor F T →
      MemLp (RE T k) 2 μ → MemLp (RE T (k + 1)) 2 μ →
      MemLp (RE T (k + 2)) 2 μ → MemLp (RE T (k + 3)) 2 μ →
      let N := (eLpNorm (RE T k) 2 μ).toReal + (eLpNorm (RE T (k + 1)) 2 μ).toReal +
        (eLpNorm (RE T (k + 2)) 2 μ).toReal + (eLpNorm (RE T (k + 3)) 2 μ).toReal;
      (∀ᵐ q ∂μ, ‖RE T k q‖ ≤ L * N) ∧
      eLpNorm (RE T k) ∞ μ ≤ ENNReal.ofReal (L * N) ∧
      MemLp (RE T (k + 1)) 8 μ ∧
      eLpNorm (RE T (k + 1)) 8 μ ≤ ENNReal.ofReal (L * N)) ∧
    (∀ (T : ℕ → Tensor p), (∀ n, CovariantSobolev.SmoothTensor F (T n)) →
      ∀ (h₀ : ∀ n, MemLp (RE (T n) k) 2 μ)
        (h₁ : ∀ n, MemLp (RE (T n) (k + 1)) 2 μ)
        (h₂ : ∀ n, MemLp (RE (T n) (k + 2)) 2 μ)
        (h₃ : ∀ n, MemLp (RE (T n) (k + 3)) 2 μ)
        (f₀ : Lp (J p k) 2 μ) (f₁ : Lp (J p (k + 1)) 2 μ)
        (f₂ : Lp (J p (k + 2)) 2 μ) (f₃ : Lp (J p (k + 3)) 2 μ),
      Tendsto (fun n => (h₀ n).toLp (RE (T n) k)) atTop (𝓝 f₀) →
      Tendsto (fun n => (h₁ n).toLp (RE (T n) (k + 1))) atTop (𝓝 f₁) →
      Tendsto (fun n => (h₂ n).toLp (RE (T n) (k + 2))) atTop (𝓝 f₂) →
      Tendsto (fun n => (h₃ n).toLp (RE (T n) (k + 3))) atTop (𝓝 f₃) →
      let N₀ := ‖f₀‖ + ‖f₁‖ + ‖f₂‖ + ‖f₃‖;
      (∀ᵐ q ∂μ, ‖f₀ q‖ ≤ L * N₀) ∧
      eLpNorm (⇑f₀) ∞ μ ≤ ENNReal.ofReal (L * N₀)) := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro E H g D μ
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro F V Tensor RE J hGeom
  obtain ⟨B, hKato⟩ :=
    original_end_jets_supply_the_first_eighth_norm_and_squared_kato S hGeom
  obtain ⟨C, hC, hscalar⟩ :=
    scalar_pairs_control_the_actual_supremum_at_every_scale S hGeom B
  let L := max C (B : ℝ)
  refine ⟨L, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
  intro p k
  have hsmooth : ∀ (T : Tensor p), CovariantSobolev.SmoothTensor F T →
      MemLp (RE T k) 2 μ → MemLp (RE T (k + 1)) 2 μ →
      MemLp (RE T (k + 2)) 2 μ → MemLp (RE T (k + 3)) 2 μ →
      let N := (eLpNorm (RE T k) 2 μ).toReal + (eLpNorm (RE T (k + 1)) 2 μ).toReal +
        (eLpNorm (RE T (k + 2)) 2 μ).toReal + (eLpNorm (RE T (k + 3)) 2 μ).toReal;
      (∀ᵐ q ∂μ, ‖RE T k q‖ ≤ L * N) ∧
      eLpNorm (RE T k) ∞ μ ≤ ENNReal.ofReal (L * N) ∧
      MemLp (RE T (k + 1)) 8 μ ∧
      eLpNorm (RE T (k + 1)) 8 μ ≤ ENNReal.ofReal (L * N) := by
    intro T hT h₀ h₁ h₂ h₃ N
    let a := fun q => ‖RE T k q‖
    let b := fun q => ‖RE T (k + 1) q‖
    let c := fun q => ‖RE T (k + 2) q‖
    let d := fun q => ‖RE T (k + 3) q‖
    have hsum : (eLpNorm a 2 μ).toReal + (eLpNorm b 2 μ).toReal +
        (eLpNorm c 2 μ).toReal + (eLpNorm d 2 μ).toReal = N := by
      unfold a b c d
      rw [eLpNorm_norm _ h₀.aestronglyMeasurable,
        eLpNorm_norm _ h₁.aestronglyMeasurable,
        eLpNorm_norm _ h₂.aestronglyMeasurable,
        eLpNorm_norm _ h₃.aestronglyMeasurable]
    have hN : 0 ≤ N := by
      rw [← hsum]
      exact add_nonneg (add_nonneg (add_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    have ha2 : MemLp a 2 μ := h₀.norm
    have hb2 : MemLp b 2 μ := h₁.norm
    have hbase : eLpNorm a 2 μ ≤ ENNReal.ofReal N := by
      have hle : (eLpNorm a 2 μ).toReal ≤ N := by
        rw [← hsum]
        exact ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans
          (le_add_of_nonneg_right ENNReal.toReal_nonneg)).trans
          (le_add_of_nonneg_right ENNReal.toReal_nonneg)
      exact (ENNReal.ofReal_toReal ha2.eLpNorm_ne_top).symm.le.trans
        (ENNReal.ofReal_le_ofReal hle)
    obtain ⟨hb8, h8, ha, hsq, hgrad⟩ := hKato p k T hT h₀ h₁ h₂ h₃
    have h8' : eLpNorm b 8 μ ≤ ENNReal.ofReal N * (B : ℝ≥0∞) := by
      rw [← hsum]
      exact h8
    have hscalarAE := hscalar a b ha (fun _ => norm_nonneg _) hsq hgrad
      ha2 hb2 hb8 N hN hbase h8'
    have hAE : ∀ᵐ q ∂μ, ‖RE T k q‖ ≤ L * N := by
      filter_upwards [hscalarAE] with q hq
      exact (norm_norm (RE T k q)).symm.le.trans
        (hq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN))
    refine ⟨hAE, ?_, (memLp_norm_iff h₁.aestronglyMeasurable).mp hb8, ?_⟩
    · rw [eLpNorm_exponent_top h₀.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound hAE
    · rw [← eLpNorm_norm _ h₁.aestronglyMeasurable]
      exact h8'.trans (four_jet_constant (C := C) hN)
  refine ⟨hsmooth, ?_⟩
  intro T hT h₀ h₁ h₂ h₃ f₀ f₁ f₂ f₃ t₀ t₁ t₂ t₃ N₀
  let N := fun n => (eLpNorm (RE (T n) k) 2 μ).toReal +
    (eLpNorm (RE (T n) (k + 1)) 2 μ).toReal +
    (eLpNorm (RE (T n) (k + 2)) 2 μ).toReal +
    (eLpNorm (RE (T n) (k + 3)) 2 μ).toReal
  have n₀ := strong_jet_norm_limit (p := p) (j := k)
    (fun n => RE (T n) k) h₀ f₀ t₀
  have n₁ := strong_jet_norm_limit (p := p) (j := k + 1)
    (fun n => RE (T n) (k + 1)) h₁ f₁ t₁
  have n₂ := strong_jet_norm_limit (p := p) (j := k + 2)
    (fun n => RE (T n) (k + 2)) h₂ f₂ t₂
  have n₃ := strong_jet_norm_limit (p := p) (j := k + 3)
    (fun n => RE (T n) (k + 3)) h₃ f₃ t₃
  have hN : Tendsto N atTop (𝓝 N₀) := ((n₀.add n₁).add n₂).add n₃
  refine first_jet_limit_bound (p := p) (k := k) (fun n => RE (T n) k)
    h₀ f₀ t₀ L N N₀ hN ?_
  intro n
  exact (hsmooth (T n) (hT n) (h₀ n) (h₁ n) (h₂ n) (h₃ n)).1

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let H := S.endGeometry
  let g := S.metricData.metric
  let D := S.nativeEnd
  let μ := S.measure
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := V)
  let RE := fun {p : ℕ} (T : Tensor p) (k : ℕ) =>
    CovariantSobolev.weightedJet F g D.val ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T k;
  let J := CovariantSobolev.JetValue (n := 4) (r := Module.finrank ℝ F)
  S.GeometryConditions →
  ∃ L : ℝ, 0 < L ∧
    ∀ p k : ℕ,
    (∀ (T : Tensor p), CovariantSobolev.SmoothTensor F T →
      MemLp (RE T k) 2 μ → MemLp (RE T (k + 1)) 2 μ →
      MemLp (RE T (k + 2)) 2 μ → MemLp (RE T (k + 3)) 2 μ →
      let N := (eLpNorm (RE T k) 2 μ).toReal + (eLpNorm (RE T (k + 1)) 2 μ).toReal +
        (eLpNorm (RE T (k + 2)) 2 μ).toReal + (eLpNorm (RE T (k + 3)) 2 μ).toReal;
      (∀ᵐ q ∂μ, ‖RE T k q‖ ≤ L * N) ∧
      eLpNorm (RE T k) ∞ μ ≤ ENNReal.ofReal (L * N) ∧
      MemLp (RE T (k + 1)) 8 μ ∧
      eLpNorm (RE T (k + 1)) 8 μ ≤ ENNReal.ofReal (L * N)) ∧
    (∀ (T : ℕ → Tensor p), (∀ n, CovariantSobolev.SmoothTensor F (T n)) →
      ∀ (h₀ : ∀ n, MemLp (RE (T n) k) 2 μ)
        (h₁ : ∀ n, MemLp (RE (T n) (k + 1)) 2 μ)
        (h₂ : ∀ n, MemLp (RE (T n) (k + 2)) 2 μ)
        (h₃ : ∀ n, MemLp (RE (T n) (k + 3)) 2 μ)
        (f₀ : Lp (J p k) 2 μ) (f₁ : Lp (J p (k + 1)) 2 μ)
        (f₂ : Lp (J p (k + 2)) 2 μ) (f₃ : Lp (J p (k + 3)) 2 μ),
      Tendsto (fun n => (h₀ n).toLp (RE (T n) k)) atTop (𝓝 f₀) →
      Tendsto (fun n => (h₁ n).toLp (RE (T n) (k + 1))) atTop (𝓝 f₁) →
      Tendsto (fun n => (h₂ n).toLp (RE (T n) (k + 2))) atTop (𝓝 f₂) →
      Tendsto (fun n => (h₃ n).toLp (RE (T n) (k + 3))) atTop (𝓝 f₃) →
      let N₀ := ‖f₀‖ + ‖f₁‖ + ‖f₂‖ + ‖f₃‖;
      (∀ᵐ q ∂μ, ‖f₀ q‖ ≤ L * N₀) ∧
      eLpNorm (⇑f₀) ∞ μ ≤ ENNReal.ofReal (L * N₀)) := original_four_end_jets_control_the_supremum_through_completion.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFourEndJetsControlTheSupremumThroughCompletion
