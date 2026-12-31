import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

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
open private ScalarRegionalEstimate same_original_scalar_regional_windows_glue
  original_scalar_compact_chart_estimate from KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothHeightCutoffsSatisfyTheActualScalarEstimate

universe u

private theorem flatOutsideUnitInterval (x : ℝ) (hx : x < 0 ∨ 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  rcases hx with hx | hx
  · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [he.deriv_eq]
    simp
  · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [he.deriv_eq]
    simp

private theorem boundedTransitionDerivative :
    ∃ L : ℝ≥0, ∀ x : ℝ, ‖deriv Real.smoothTransition x‖ ≤ (L : ℝ) := by
  have h : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (h.continuous_deriv le_rfl).continuousOn
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨⟨D, hD0⟩, ?_⟩
  intro x
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · exact hD x hx
  have hout : x < 0 ∨ 1 < x := by
    by_cases h0 : 0 ≤ x
    · exact Or.inr (lt_of_not_ge fun h1 => hx ⟨h0, h1⟩)
    · exact Or.inl (lt_of_not_ge h0)
  rw [flatOutsideUnitInterval x hout, norm_zero]
  exact hD0

private def profile (s t y : ℝ) : ℝ :=
  Real.smoothTransition ((y - s ^ 2) / (t ^ 2 - s ^ 2))

private theorem profileSmooth (s t : ℝ) : ContDiff ℝ ∞ (profile s t) := by
  have h : ContDiff ℝ ∞ (fun y : ℝ => (y - s ^ 2) / (t ^ 2 - s ^ 2)) :=
    (contDiff_id.sub contDiff_const).div_const _
  exact Real.smoothTransition.contDiff.comp h

private theorem profileDerivative (s t y : ℝ) :
    deriv (profile s t) y =
      deriv Real.smoothTransition ((y - s ^ 2) / (t ^ 2 - s ^ 2)) *
        (1 / (t ^ 2 - s ^ 2)) := by
  let T := fun z : ℝ => (z - s ^ 2) / (t ^ 2 - s ^ 2)
  have hT : HasDerivAt T (1 / (t ^ 2 - s ^ 2)) y :=
    ((hasDerivAt_id' y).sub_const (s ^ 2)).div_const _
  have hθ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  exact (((hθ.differentiable one_ne_zero) (T y)).hasDerivAt.comp y hT).deriv

private theorem cutoffSlope (L : ℝ≥0)
    (hL : ∀ x : ℝ, ‖deriv Real.smoothTransition x‖ ≤ (L : ℝ))
    (s t : ℝ) (hs : 0 < s) (hst : s < t) (x b r : ℝ)
    (hb : 0 ≤ b) (hr : 0 ≤ r) :
    ‖deriv (profile s t) (x ^ 2)‖ * (2 * ‖x‖ * b * r) ≤
      (2 * (L : ℝ) / (t - s)) * (if s ≤ ‖x‖ then b else 0) * r := by
  have ht := hs.trans hst
  have hd : 0 < t ^ 2 - s ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hs.le ht.le).mpr hst)
  have hδ := sub_pos.mpr hst
  have hx : ‖x‖ ^ 2 = x ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  have hx0 := norm_nonneg x
  let z := (x ^ 2 - s ^ 2) / (t ^ 2 - s ^ 2)
  rw [profileDerivative]
  by_cases hxs : s ≤ ‖x‖
  · rw [ite_eq_left hxs]
    by_cases hxt : ‖x‖ ≤ t
    · have hratio : ‖x‖ / (t ^ 2 - s ^ 2) ≤ 1 / (t - s) := by
        rw [div_le_div_iff₀ hd hδ]
        calc
          _ ≤ t * (t - s) := mul_le_mul_of_nonneg_right hxt hδ.le
          _ ≤ _ := by nlinarith [mul_nonneg hs.le hδ.le]
      have hnorm : ‖(1 : ℝ) / (t ^ 2 - s ^ 2)‖ = 1 / (t ^ 2 - s ^ 2) :=
        Real.norm_of_nonneg (by positivity)
      rw [norm_mul, hnorm]
      calc
        _ ≤ ((L : ℝ) * (1 / (t ^ 2 - s ^ 2))) * (2 * ‖x‖ * b * r) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hL z) (by positivity)) (by positivity)
        _ = (2 * (L : ℝ) * b * r) * (‖x‖ / (t ^ 2 - s ^ 2)) := by ring
        _ ≤ (2 * (L : ℝ) * b * r) * (1 / (t - s)) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = _ := by ring
    · have hz : 1 < z := by
        apply (lt_div_iff₀ hd).mpr
        rw [one_mul, ← hx]
        exact (sub_lt_sub_iff_right _).mpr ((sq_lt_sq₀ ht.le hx0).mpr (lt_of_not_ge hxt))
      rw [flatOutsideUnitInterval z (Or.inr hz), zero_mul, norm_zero, zero_mul]
      positivity
  · have hz : z < 0 := by
      apply div_neg_of_neg_of_pos _ hd
      rw [← hx]
      exact sub_neg.mpr ((sq_lt_sq₀ hx0 hs.le).mpr (lt_of_not_ge hxs))
    rw [ite_eq_right hxs, flatOutsideUnitInterval z (Or.inl hz)]
    simp

theorem smooth_height_cutoffs_satisfy_the_actual_scalar_estimate :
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
    let f := fun q => Real.smoothTransition ((a q ^ 2 - s ^ 2) / (t ^ 2 - s ^ 2));
    let h := fun q => (2 * (L : ℝ) / (t - s)) * (E s).indicator b q;
    MemLp f 2 μ ∧ MemLp h 2 μ ∧
      (∀ q, (E t).indicator (fun _ => (1 : ℝ)) q ≤ f q ∧
        f q ≤ (E s).indicator (fun _ => (1 : ℝ)) q) ∧
      eLpNorm f 4 μ ≤ (C : ℝ≥0∞) * (eLpNorm f 2 μ + eLpNorm h 2 μ) := by
  intro K disk ν omega S G P g μ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro hGeom
  have hScalar := same_original_scalar_regional_windows_glue S hGeom
    (original_scalar_compact_chart_estimate S hGeom)
  unfold ScalarRegionalEstimate at hScalar
  obtain ⟨C, hC, hSob⟩ := hScalar
  simp only [Measure.restrict_univ] at hSob
  obtain ⟨L, hL⟩ := boundedTransitionDerivative
  refine ⟨C.toNNReal, L, ?_⟩
  intro a b ha hb hsq hgrad ha2 hb2 s t hs hst E f h
  have ht := hs.trans hst
  have hd : 0 < t ^ 2 - s ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hs.le ht.le).mpr hst)
  have hE (r : ℝ) : MeasurableSet (E r) :=
    (isClosed_le continuous_const ha.norm).measurableSet
  have hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f :=
    (profileSmooth s t).contMDiff.comp hsq
  have hpos (q : P) : 0 ≤ f q := Real.smoothTransition.nonneg _
  have hlow (q : P) (hq : q ∉ E s) : f q = 0 := by
    have hlt : ‖a q‖ < s := lt_of_not_ge hq
    have hx : ‖a q‖ ^ 2 = a q ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hd.le
    rw [← hx]
    exact sub_nonpos.mpr ((sq_le_sq₀ (norm_nonneg _) hs.le).mpr hlt.le)
  have hhigh (q : P) (hq : q ∈ E t) : f q = 1 := by
    have hle : t ≤ ‖a q‖ := hq
    have hx : ‖a q‖ ^ 2 = a q ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    apply Real.smoothTransition.one_of_one_le
    apply (le_div_iff₀ hd).mpr
    rw [one_mul, ← hx]
    exact sub_le_sub ((sq_le_sq₀ ht.le (norm_nonneg _)).mpr hle) le_rfl
  have hbounds (q : P) :
      (E t).indicator (fun _ => (1 : ℝ)) q ≤ f q ∧
      f q ≤ (E s).indicator (fun _ => (1 : ℝ)) q := by
    constructor
    · by_cases hq : q ∈ E t
      · rw [Set.indicator_of_mem hq, hhigh q hq]
      · rw [Set.indicator_of_notMem hq]
        exact hpos q
    · by_cases hq : q ∈ E s
      · rw [Set.indicator_of_mem hq]
        exact Real.smoothTransition.le_one _
      · rw [Set.indicator_of_notMem hq, hlow q hq]
  have hf2 : MemLp f 2 μ := by
    apply (ha2.norm.const_mul s⁻¹).mono' hf.continuous.aestronglyMeasurable
    refine Eventually.of_forall fun q => ?_
    rw [Real.norm_of_nonneg (hpos q)]
    by_cases hq : q ∈ E s
    · have hle : s ≤ ‖a q‖ := hq
      refine (show f q ≤ 1 from Real.smoothTransition.le_one _).trans ?_
      rw [← div_eq_inv_mul]
      exact (one_le_div hs).mpr hle
    · rw [hlow q hq]
      exact mul_nonneg (inv_nonneg.mpr hs.le) (norm_nonneg _)
  have hh2 : MemLp h 2 μ :=
    (hb2.indicator (hE s)).const_mul (2 * (L : ℝ) / (t - s))
  refine ⟨hf2, hh2, hbounds, ?_⟩
  rw [ENNReal.coe_toNNReal hC]
  apply hSob f h hf.contMDiffOn hf2 hh2
  intro q _ v
  let A := fun x : P => a x ^ 2
  have hdQ : DifferentiableAt ℝ (profile s t) (A q) :=
    (profileSmooth s t).differentiable (by simp) (A q)
  have hdA : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) A q :=
    hsq.mdifferentiable (by simp) q
  have hchain := mvfderiv_comp_apply (f := A) (g := profile s t) q
    hdQ.mdifferentiableAt hdA v
  rw [mvfderiv_eq_fderiv] at hchain
  change mvfderiv (𝓡 4) f q v =
    fderiv ℝ (profile s t) (A q) (mvfderiv (𝓡 4) A q v) at hchain
  rw [hchain, fderiv_eq_deriv_mul, norm_mul]
  apply (mul_le_mul_of_nonneg_left (hgrad q v) (norm_nonneg (deriv (profile s t) (A q)))).trans
  have hcut := cutoffSlope L hL s t hs hst (a q) (b q)
    (Real.sqrt (g.tensor q v v)) (hb q) (Real.sqrt_nonneg _)
  by_cases hq : q ∈ E s
  · have hle : s ≤ ‖a q‖ := hq
    rw [ite_eq_left hle] at hcut
    dsimp only [h]
    rw [Set.indicator_of_mem hq]
    exact hcut
  · have hle : ¬s ≤ ‖a q‖ := hq
    rw [ite_eq_right hle] at hcut
    dsimp only [h]
    rw [Set.indicator_of_notMem hq]
    exact hcut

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
    let f := fun q => Real.smoothTransition ((a q ^ 2 - s ^ 2) / (t ^ 2 - s ^ 2));
    let h := fun q => (2 * (L : ℝ) / (t - s)) * (E s).indicator b q;
    MemLp f 2 μ ∧ MemLp h 2 μ ∧
      (∀ q, (E t).indicator (fun _ => (1 : ℝ)) q ≤ f q ∧
        f q ≤ (E s).indicator (fun _ => (1 : ℝ)) q) ∧
      eLpNorm f 4 μ ≤ (C : ℝ≥0∞) * (eLpNorm f 2 μ + eLpNorm h 2 μ) := smooth_height_cutoffs_satisfy_the_actual_scalar_estimate.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSmoothHeightCutoffsSatisfyTheActualScalarEstimate
