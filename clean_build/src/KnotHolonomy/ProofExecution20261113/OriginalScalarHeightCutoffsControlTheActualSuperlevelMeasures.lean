import KnotHolonomy.ProofExecution20261113.OriginalSmoothHeightCutoffsSatisfyTheActualScalarEstimate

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
open KnotHolonomy.ProofExecution20261113.OriginalSmoothHeightCutoffsSatisfyTheActualScalarEstimate

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarHeightCutoffsControlTheActualSuperlevelMeasures

universe u

theorem scalar_height_cutoffs_control_the_actual_superlevel_measures :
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
  ∃ C L : ℝ≥0, ∀ a b : P → ℝ, Continuous a → (∀ q, 0 ≤ b q) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => a q ^ 2) →
    (∀ q (v : TangentSpace (𝓡 4) q),
      ‖mvfderiv (𝓡 4) (fun x => a x ^ 2) q v‖ ≤
        2 * ‖a q‖ * b q * Real.sqrt (g.tensor q v v)) →
    MemLp a 2 μ → MemLp b 2 μ →
    ∀ s t : ℝ, 0 < s → s < t →
    let E := fun r : ℝ => {q | r ≤ ‖a q‖};
    (μ (E t)) ^ (1 / 4 : ℝ) ≤ (C : ℝ≥0∞) *
      ((μ (E s)) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (2 * (L : ℝ) / (t - s)) * eLpNorm ((E s).indicator b) 2 μ) := by
  intro K disk ν omega S G P g μ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro hGeom
  obtain ⟨C, L, hcut⟩ := smooth_height_cutoffs_satisfy_the_actual_scalar_estimate S hGeom
  refine ⟨C, L, ?_⟩
  intro a b ha hb hsq hgrad ha2 hb2 s t hs hst E
  let c := 2 * (L : ℝ) / (t - s)
  let f := fun q => Real.smoothTransition ((a q ^ 2 - s ^ 2) / (t ^ 2 - s ^ 2))
  let h := fun q => c * (E s).indicator b q
  obtain ⟨hf, _, hbounds, hSob⟩ := hcut a b ha hb hsq hgrad ha2 hb2 s t hs hst
  have hE (r : ℝ) : MeasurableSet (E r) :=
    (isClosed_le continuous_const ha.norm).measurableSet
  have hI : AEStronglyMeasurable ((E t).indicator (fun _ => (1 : ℝ))) μ :=
    aestronglyMeasurable_const.indicator (hE t)
  have hlower : eLpNorm ((E t).indicator (fun _ => (1 : ℝ))) 4 μ ≤ eLpNorm f 4 μ := by
    apply eLpNorm_mono_real hI
    intro q
    have hnn : 0 ≤ (E t).indicator (fun _ => (1 : ℝ)) q := by
      by_cases hq : q ∈ E t
      · rw [Set.indicator_of_mem hq]
        exact zero_le_one
      · rw [Set.indicator_of_notMem hq]
    rw [Real.norm_of_nonneg hnn]
    exact (hbounds q).1
  have hupper : eLpNorm f 2 μ ≤ eLpNorm ((E s).indicator (fun _ => (1 : ℝ))) 2 μ := by
    apply eLpNorm_mono_real hf.aestronglyMeasurable
    intro q
    have hnn : 0 ≤ f q := Real.smoothTransition.nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact (hbounds q).2
  have hfour : eLpNorm ((E t).indicator (fun _ => (1 : ℝ))) 4 μ =
      (μ (E t)) ^ (1 / 4 : ℝ) := by
    rw [eLpNorm_indicator_const (p := 4) (hE t).nullMeasurableSet (by norm_num) (by simp)]
    rw [enorm_one, one_mul, ENNReal.toReal_ofNat 4]
  have htwo : eLpNorm ((E s).indicator (fun _ => (1 : ℝ))) 2 μ =
      (μ (E s)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_indicator_const (p := 2) (hE s).nullMeasurableSet (by norm_num) (by simp)]
    rw [enorm_one, one_mul, ENNReal.toReal_ofNat 2]
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (by norm_num) L.property) (sub_nonneg.mpr hst.le)
  have hscale : eLpNorm h 2 μ = ENNReal.ofReal c * eLpNorm ((E s).indicator b) 2 μ := by
    change eLpNorm (c • ((E s).indicator b)) 2 μ = _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hc]
  rw [hfour] at hlower
  rw [htwo] at hupper
  exact hlower.trans (hSob.trans
    (mul_le_mul_of_nonneg_left (add_le_add hupper hscale.le) (bot_le : (0 : ℝ≥0∞) ≤ (C : ℝ≥0∞))))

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
  ∃ C L : ℝ≥0, ∀ a b : P → ℝ, Continuous a → (∀ q, 0 ≤ b q) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => a q ^ 2) →
    (∀ q (v : TangentSpace (𝓡 4) q),
      ‖mvfderiv (𝓡 4) (fun x => a x ^ 2) q v‖ ≤
        2 * ‖a q‖ * b q * Real.sqrt (g.tensor q v v)) →
    MemLp a 2 μ → MemLp b 2 μ →
    ∀ s t : ℝ, 0 < s → s < t →
    let E := fun r : ℝ => {q | r ≤ ‖a q‖};
    (μ (E t)) ^ (1 / 4 : ℝ) ≤ (C : ℝ≥0∞) *
      ((μ (E s)) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (2 * (L : ℝ) / (t - s)) * eLpNorm ((E s).indicator b) 2 μ) := scalar_height_cutoffs_control_the_actual_superlevel_measures.{u}

end KnotHolonomy.ProofExecution20261113.OriginalScalarHeightCutoffsControlTheActualSuperlevelMeasures
