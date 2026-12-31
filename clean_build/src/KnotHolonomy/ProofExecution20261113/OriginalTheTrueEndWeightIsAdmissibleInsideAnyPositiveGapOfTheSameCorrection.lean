import KnotHolonomy.ProofExecution20261113.OriginalOneCommonAmbientClockBuildsEveryTrueWeightAndBoundedReciprocal

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 32000000

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTrueEndWeightIsAdmissibleInsideAnyPositiveGapOfTheSameCorrection

universe u

private theorem smallRate (C c₀ ε : ℝ) (hC : 0 < C) (hc : 0 < c₀) (hε : 0 < ε) :
    ∃ l : ℝ, 0 < l ∧ l < ε ∧ 0 ≤ l * C ∧ 24576 * (l * C) ^ 2 ≤ c₀ / 4 := by
  let r := Real.sqrt (c₀ / 4 / 24576)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let l := min (ε / 2) (r / C)
  have hl : 0 < l := lt_min (half_pos hε) (div_pos hr hC)
  have hlt : l < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hlC : 0 ≤ l * C := (mul_pos hl hC).le
  have hle : l * C ≤ r := (le_div_iff₀ hC).mp (min_le_right _ _)
  refine ⟨l, hl, hlt, hlC, ?_⟩
  rw [mul_comm (24576 : ℝ)]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 24576)).mp
  calc
    _ ≤ r ^ 2 := pow_le_pow_left₀ hlC hle 2
    _ = c₀ / 4 / 24576 := Real.sq_sqrt (by positivity)

/-- The same clock works after fixing both the correction constant and
an arbitrary positive upper gap for the common rate. -/
theorem the_true_end_weight_is_admissible_inside_any_positive_gap_of_the_same_correction :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  0 < ν → S.GeometryConditions →
  ∃ (t : M → ℝ) (C : ℝ), 0 < C ∧ Continuous t ∧ (∀ x, 0 ≤ t x) ∧
    (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      t (ASDGeometry.openEndMap (d := disk) side p) = p.2.val) ∧
    ∀ c₀ ε : ℝ, 0 < c₀ → 0 < ε →
    ∃ l : ℝ, 0 < l ∧ l < ε ∧ 0 ≤ l * C ∧ 24576 * (l * C) ^ 2 ≤ c₀ / 4 ∧
      let Φ := fun x => Real.exp (-(l * t x));
      let φ := fun q : P => Φ q.val;
      let S' := EndpointIndexContracts.withWeight S (fun _ => l) φ;
      let χ := fun (n : ℕ) (x : M) => (1 + ((n : ℝ) + 1) * Φ x)⁻¹;
      (KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
        S' (fun _ => True) ∧
      S'.EndWeightConditions (fun _ => True) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => (φ q)⁻¹) ∧
      Measurable φ ∧ (∀ q, 0 < φ q) ∧
      (∀ q i, |mvfderiv (𝓡 4) φ q (e q i)| ≤ l * C * φ q) ∧
      ∀ n : ℕ,
        let χP := fun q : P => χ n q.val;
        let dχ := fun (q : P) (j : Fin 4) => mvfderiv (𝓡 4) χP q (e q j);
        (∀ q : P, 0 ≤ χP q ∧ χP q ≤ 1) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χP ∧
        (∀ s : Completion.Surface disk,
          let chart := (S.atlas.charts s).chart;
          ContDiffOn ℝ ∞ (χ n ∘ ASDGeometry.uniformizingMap G ν chart)
            (ASDGeometry.uniformizingSource G ν chart)) ∧
        (∀ (q : P) (j : Fin 4), |dχ q j| ≤ l * C * χP q)) ∧
      ∀ (n : ℕ) (q : P), ((n : ℝ) + 1) * φ q * χ n q.val ≤ 1 := by
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g e hν hG
  obtain ⟨t, C, hC, ht, ht₀, hend, hall⟩ :=
    OriginalOneCommonAmbientClockBuildsEveryTrueWeightAndBoundedReciprocal.one_common_ambient_clock_builds_every_true_weight_and_bounded_reciprocal
      S hν hG
  refine ⟨t, C, hC, ht, ht₀, hend, ?_⟩
  intro c₀ ε hc hε
  obtain ⟨l, hl, hlt, hnn, hs⟩ := smallRate C c₀ ε hC hc hε
  refine ⟨l, hl, hlt, hnn, hs, ?_⟩
  intro Φ φ S' χ
  refine ⟨hall l hl, ?_⟩
  intro n q
  let a := ((n : ℝ) + 1) * φ q
  have hp : 0 < φ q := Real.exp_pos _
  have ha : 0 < a := mul_pos (by positivity) hp
  change a * (1 + a)⁻¹ ≤ 1
  rw [← div_eq_mul_inv]
  exact (div_le_one (add_pos one_pos ha)).mpr (le_add_of_nonneg_left zero_le_one)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  0 < ν → S.GeometryConditions →
  ∃ (t : M → ℝ) (C : ℝ), 0 < C ∧ Continuous t ∧ (∀ x, 0 ≤ t x) ∧
    (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      t (ASDGeometry.openEndMap (d := disk) side p) = p.2.val) ∧
    ∀ c₀ ε : ℝ, 0 < c₀ → 0 < ε →
    ∃ l : ℝ, 0 < l ∧ l < ε ∧ 0 ≤ l * C ∧ 24576 * (l * C) ^ 2 ≤ c₀ / 4 ∧
      let Φ := fun x => Real.exp (-(l * t x));
      let φ := fun q : P => Φ q.val;
      let S' := EndpointIndexContracts.withWeight S (fun _ => l) φ;
      let χ := fun (n : ℕ) (x : M) => (1 + ((n : ℝ) + 1) * Φ x)⁻¹;
      (KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
        S' (fun _ => True) ∧
      S'.EndWeightConditions (fun _ => True) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => (φ q)⁻¹) ∧
      Measurable φ ∧ (∀ q, 0 < φ q) ∧
      (∀ q i, |mvfderiv (𝓡 4) φ q (e q i)| ≤ l * C * φ q) ∧
      ∀ n : ℕ,
        let χP := fun q : P => χ n q.val;
        let dχ := fun (q : P) (j : Fin 4) => mvfderiv (𝓡 4) χP q (e q j);
        (∀ q : P, 0 ≤ χP q ∧ χP q ≤ 1) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χP ∧
        (∀ s : Completion.Surface disk,
          let chart := (S.atlas.charts s).chart;
          ContDiffOn ℝ ∞ (χ n ∘ ASDGeometry.uniformizingMap G ν chart)
            (ASDGeometry.uniformizingSource G ν chart)) ∧
        (∀ (q : P) (j : Fin 4), |dχ q j| ≤ l * C * χP q)) ∧
      ∀ (n : ℕ) (q : P), ((n : ℝ) + 1) * φ q * χ n q.val ≤ 1 := the_true_end_weight_is_admissible_inside_any_positive_gap_of_the_same_correction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTrueEndWeightIsAdmissibleInsideAnyPositiveGapOfTheSameCorrection
