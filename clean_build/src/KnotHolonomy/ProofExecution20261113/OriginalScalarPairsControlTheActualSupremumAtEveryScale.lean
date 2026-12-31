import KnotHolonomy.ProofExecution20261113.OriginalNormalizedScalarPairsControlTheActualCompletedSupremum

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
open KnotHolonomy.ProofExecution20261113.OriginalNormalizedScalarPairsControlTheActualCompletedSupremum

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarPairsControlTheActualSupremumAtEveryScale

universe u

theorem scalar_pairs_control_the_actual_supremum_at_every_scale :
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
    ∀ a b : P → ℝ, Continuous a → (∀ q, 0 ≤ b q) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => a q ^ 2) →
    (∀ q (v : TangentSpace (𝓡 4) q),
      ‖mvfderiv (𝓡 4) (fun x => a x ^ 2) q v‖ ≤
        2 * ‖a q‖ * b q * Real.sqrt (g.tensor q v v)) →
    MemLp a 2 μ → MemLp b 2 μ → MemLp b 8 μ →
    ∀ N : ℝ, 0 ≤ N → eLpNorm a 2 μ ≤ ENNReal.ofReal N →
      eLpNorm b 8 μ ≤ ENNReal.ofReal N * (B : ℝ≥0∞) →
      ∀ᵐ q ∂μ, ‖a q‖ ≤ L * N := by
  intro K disk ν omega S G P g μ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hGeom B
  obtain ⟨L, hL, hnorm, _⟩ :=
    normalized_scalar_pairs_control_the_actual_completed_supremum S hGeom B
  refine ⟨L, hL, ?_⟩
  intro a b ha hb hsq hgrad ha2 hb2 hb8 N hN hn hB
  rcases hN.eq_or_lt with hz | hp
  · subst N
    have hn0 : eLpNorm a 2 μ = 0 := le_antisymm (by simpa using hn) bot_le
    have hzero : a =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hn0
    filter_upwards [hzero] with q hq
    change a q = 0 at hq
    simp [hq]
  let c := N⁻¹
  have hc : 0 ≤ c := (inv_pos.mpr hp).le
  have hcancel : ENNReal.ofReal c * ENNReal.ofReal N = 1 := by
    rw [← ENNReal.ofReal_mul hc, show c * N = 1 from inv_mul_cancel₀ hp.ne',
      ENNReal.ofReal_one]
  have hn' : eLpNorm (c • a) 2 μ ≤ 1 := by
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hc]
    exact (mul_le_mul_of_nonneg_left hn (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal c)).trans_eq hcancel
  have hB' : eLpNorm (c • b) 8 μ ≤ (B : ℝ≥0∞) := by
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hc]
    refine (mul_le_mul_of_nonneg_left hB (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal c)).trans_eq ?_
    rw [← mul_assoc, hcancel, one_mul]
  have heq : (fun q => (c • a) q ^ 2) =
      (fun _ : P => c ^ 2) * (fun q => a q ^ 2) := by
    funext q
    exact mul_pow c (a q) 2
  have hconst : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun _ : P => c ^ 2) := contMDiff_const
  have hsq' : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (c • a) q ^ 2) := by
    rw [heq]
    exact hconst.mul hsq
  have hgrad' (q : P) (v : TangentSpace (𝓡 4) q) :
      ‖mvfderiv (𝓡 4) (fun x => (c • a) x ^ 2) q v‖ ≤
        2 * ‖(c • a) q‖ * (c • b) q * Real.sqrt (g.tensor q v v) := by
    rw [heq, mvfderiv_mul (hconst.mdifferentiableAt (x := q) (by simp))
      (hsq.mdifferentiableAt (x := q) (by simp)), mvfderiv_const, smul_zero, add_zero]
    change ‖c ^ 2 * mvfderiv (𝓡 4) (fun x => a x ^ 2) q v‖ ≤
      2 * ‖c * a q‖ * (c * b q) * Real.sqrt (g.tensor q v v)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg c), norm_mul c, Real.norm_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left (hgrad q v) (sq_nonneg c)).trans_eq (by ring)
  have hcc : Continuous (fun _ : P => c) := continuous_const
  have hcont : Continuous (c • a) := hcc.mul ha
  have hpos : ∀ q, 0 ≤ (c • b) q := fun q => mul_nonneg hc (hb q)
  have hl := (hnorm (c • a) (c • b)
    ⟨hcont, hpos, hsq', hgrad', ha2.const_smul c, hb2.const_smul c, hn',
      hb8.const_smul c, hB'⟩).1
  filter_upwards [hl] with q hq
  change ‖c * a q‖ ≤ L at hq
  rw [norm_mul, Real.norm_of_nonneg hc] at hq
  calc
    ‖a q‖ = c * ‖a q‖ * N := by
      rw [mul_comm c, mul_assoc, show c * N = 1 from inv_mul_cancel₀ hp.ne', mul_one]
    _ ≤ L * N := mul_le_mul_of_nonneg_right hq hp.le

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
    ∀ a b : P → ℝ, Continuous a → (∀ q, 0 ≤ b q) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => a q ^ 2) →
    (∀ q (v : TangentSpace (𝓡 4) q),
      ‖mvfderiv (𝓡 4) (fun x => a x ^ 2) q v‖ ≤
        2 * ‖a q‖ * b q * Real.sqrt (g.tensor q v v)) →
    MemLp a 2 μ → MemLp b 2 μ → MemLp b 8 μ →
    ∀ N : ℝ, 0 ≤ N → eLpNorm a 2 μ ≤ ENNReal.ofReal N →
      eLpNorm b 8 μ ≤ ENNReal.ofReal N * (B : ℝ≥0∞) →
      ∀ᵐ q ∂μ, ‖a q‖ ≤ L * N := scalar_pairs_control_the_actual_supremum_at_every_scale.{u}

end KnotHolonomy.ProofExecution20261113.OriginalScalarPairsControlTheActualSupremumAtEveryScale
