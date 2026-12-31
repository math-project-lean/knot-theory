import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients
import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalCoulombNormalization
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Matrix.MeasurableSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateOriginalRescaledCoefficientsConverge

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.FullContracts20261013
open MeasureTheory Set Filter
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise
  BoundedContinuousFunction

private abbrev Gram := Matrix (Fin 4) (Fin 4) ℝ

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B465:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "ACTUAL_HODGE_COEFFICIENT_MEASURABILITY_START"

private theorem actual_hodge_coefficient_aestronglyMeasurable
    (ν : Measure E4) (g : E4 → Gram) (hg : Measurable g)
    (hInverse : ∀ k l : Fin 4,
      AEStronglyMeasurable (fun x : E4 => (g x)⁻¹ k l) ν)
    (i j : Fin 6) :
    AEStronglyMeasurable (fun x : E4 =>
      FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (g x) i j) ν := by
  have hSqrt : Continuous (fun p : Gram => Real.sqrt p.det) :=
    Real.continuous_sqrt.comp continuous_id.matrix_det
  have hRoot : AEStronglyMeasurable (fun x : E4 => Real.sqrt (g x).det) ν :=
    (hSqrt.measurable.comp hg).aestronglyMeasurable
  simp_rw [FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.1]
  apply hRoot.mul
  apply Finset.aestronglyMeasurable_fun_sum Finset.univ
  intro k _
  apply Finset.aestronglyMeasurable_fun_sum Finset.univ
  intro l _
  exact ((hInverse (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i)) k).mul
    (hInverse (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) l)).mul_const _

run_cmd recordBoundary "ACTUAL_HODGE_COEFFICIENT_MEASURABILITY_END"
run_cmd recordBoundary "ACTUAL_CHRISTOFFEL_TRACE_BOUND_START"

private theorem actual_christoffel_trace_norm_le
    (G : Gram) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (i : Fin 4) (ε : ℝ)
    (hInverse : ∀ k j : Fin 4, ‖G⁻¹ k j - (1 : Gram) k j‖ ≤ 1)
    (hGamma : ∀ k j l : Fin 4, ‖Γ k j l‖ ≤ ε / 32) :
    ‖-(∑ k : Fin 4, ∑ j : Fin 4, G⁻¹ k j * Γ k j i)‖ ≤ ε := by
  have hInvBound (k j : Fin 4) : ‖G⁻¹ k j‖ ≤ 2 := by
    have hOne : ‖(1 : Gram) k j‖ ≤ 1 := by
      by_cases h : k = j <;> simp [Matrix.one_apply, h]
    calc
      _ ≤ ‖G⁻¹ k j - (1 : Gram) k j‖ + ‖(1 : Gram) k j‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (G⁻¹ k j - (1 : Gram) k j) ((1 : Gram) k j)
      _ ≤ (1 : ℝ) + 1 := add_le_add (hInverse k j) hOne
      _ = _ := by norm_num
  rw [norm_neg]
  calc
    _ ≤ ∑ k : Fin 4, ‖∑ j : Fin 4, G⁻¹ k j * Γ k j i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, (2 : ℝ) * (ε / 32) := by
      apply Finset.sum_le_sum
      intro k _
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (hInvBound k j) (hGamma k j i) (norm_nonneg _) (by norm_num)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

run_cmd recordBoundary "ACTUAL_CHRISTOFFEL_TRACE_BOUND_END"
run_cmd recordBoundary "PUBLIC_EXACT_COEFFICIENT_LIMIT_START"

theorem original_normalized_rescaled_physical_coefficients_flat_limits :
let μ : Measure E4 := volume;
  let G4 := Matrix (Fin 4) (Fin 4) ℝ;
  let S := fun (ξ : Fin 4 → ℝ) =>
    (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
       -ξ 1,  ξ 0, -ξ 3,  ξ 2;
       -ξ 2,  ξ 3,  ξ 0, -ξ 1;
       -ξ 3, -ξ 2,  ξ 1,  ξ 0] : G4);
  let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
  let b := fun i : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) i : Fin 6);
  let h := fun (g : G4) (a : Fin 3) (k : Fin 6) =>
    (if k = b a then 1 else 0) +
      FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (b a) k;
  let P := fun (g : G4) (a j i : Fin 4) =>
    Fin.cases (-(g⁻¹ j i)) (fun r : Fin 3 =>
      ∑ k : Fin 6, h g r k *
        ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
         (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) a;
  let E := fun (g : G4) (a j i : Fin 4) => A j a i - P g a j i;
  ∀ (m : ℕ) (κ : Fin m → Fin m → Fin m → ℝ),
  let q := fun (g : G4) (c : Fin m) (a : Fin 4) (d : Fin m) (j : Fin 4)
      (e : Fin m) (i : Fin 4) =>
    Fin.cases (motive := fun _ => ℝ) (0 : ℝ) (fun r : Fin 3 =>
      ∑ k : Fin 6, h g r k *
        (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then κ c d e else 0)) a;
  ∀ (K : Set E4) (g : ℕ → E4 → G4) (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
    (∀ n, Measurable (g n)) →
    (∀ n j i, AEStronglyMeasurable (fun x : E4 => (g n x)⁻¹ j i) (μ.restrict K)) →
    (∀ n j i k, AEStronglyMeasurable (fun x : E4 => Γ n x j i k) (μ.restrict K)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ‖g n x - 1‖ ≤ ε) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i : Fin 4,
      ‖(g n x)⁻¹ j i - (1 : G4) j i‖ ≤ ε) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i k : Fin 4, ‖Γ n x j i k‖ ≤ ε) →
    let e := fun n (c : Fin m) (a : Fin 4) (d : Fin m) (j i : Fin 4) (x : E4) =>
      if d = c then E (g n x) a j i else 0;
    let z := fun n (c : Fin m) (a : Fin 4) (d : Fin m) (i : Fin 4) (x : E4) =>
      Fin.cases (motive := fun _ => ℝ) (if c = d then -(∑ k : Fin 4, ∑ j : Fin 4, (g n x)⁻¹ k j * Γ n x k j i) else 0)
        (fun _ : Fin 3 => 0) a;
    (∀ n c a d j i, AEStronglyMeasurable (e n c a d j i) (μ.restrict K)) ∧
    (∀ n c a d i, AEStronglyMeasurable (z n c a d i) (μ.restrict K)) ∧
    (∀ n c a d j e i, AEStronglyMeasurable (fun x : E4 => q (g n x) c a d j e i) (μ.restrict K)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K,
      (∀ c a d j i, ‖e n c a d j i x‖ ≤ ε) ∧
      (∀ c a d i, ‖z n c a d i x‖ ≤ ε) ∧
      (∀ c a d j e i, ‖q (g n x) c a d j e i - q (1 : G4) c a d j e i‖ ≤ ε) := by
  intro μ G4 S A b h P E m κ q K g Γ hg hInv hΓ hGramLimit hInvLimit hΓLimit e z
  let ν : Measure E4 := μ.restrict K
  obtain ⟨hFlat, hContE₀, hContQ₀, _, _⟩ :=
    FourCoordinatePhysicalCoulombNormalization.original_metric_coulomb_principal_and_normalized_weak_rows m κ
  have hContE (a j i : Fin 4) : ContinuousAt (fun p : G4 => E p a j i) (1 : G4) :=
    hContE₀ a j i
  have hContQ (c : Fin m) (a : Fin 4) (d : Fin m) (j : Fin 4) (f : Fin m) (i : Fin 4) :
      ContinuousAt (fun p : G4 => q p c a d j f i) (1 : G4) :=
    hContQ₀ c a d j f i
  have hEZero (a j i : Fin 4) : E (1 : G4) a j i = 0 := by
    change A j a i - P (1 : G4) a j i = 0
    exact sub_eq_zero.mpr (hFlat a j i).symm
  have hHodgeRow (n : ℕ) (r : Fin 3) (k : Fin 6) :
      AEStronglyMeasurable (fun x : E4 => h (g n x) r k) ν := by
    change AEStronglyMeasurable
      (fun x : E4 => (if k = b r then 1 else 0) +
        FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (g n x) (b r) k) ν
    exact (actual_hodge_coefficient_aestronglyMeasurable ν (g n) (hg n) (hInv n) (b r) k).const_add _
  have hPrincipal (n : ℕ) (a j i : Fin 4) :
      AEStronglyMeasurable (fun x : E4 => P (g n x) a j i) ν := by
    refine Fin.cases ?_ (fun r => ?_) a
    · change AEStronglyMeasurable (fun x : E4 => -((g n x)⁻¹ j i)) ν
      exact (hInv n j i).neg
    · change AEStronglyMeasurable (fun x : E4 =>
        ∑ k : Fin 6, h (g n x) r k *
          ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
           (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) ν
      apply Finset.aestronglyMeasurable_fun_sum Finset.univ
      intro k _
      exact (hHodgeRow n r k).mul_const _
  have heMeas (n : ℕ) (c : Fin m) (a : Fin 4) (d : Fin m) (j i : Fin 4) :
      AEStronglyMeasurable (e n c a d j i) ν := by
    by_cases hd : d = c
    · simp only [e, hd, ite_true]
      change AEStronglyMeasurable
        ((fun _ : E4 => (A j a i : ℝ)) - fun x : E4 => P (g n x) a j i) ν
      exact aestronglyMeasurable_const.sub (hPrincipal n a j i)
    · simp only [e, hd, ite_false]
      exact aestronglyMeasurable_const
  have hzMeas (n : ℕ) (c : Fin m) (a : Fin 4) (d : Fin m) (i : Fin 4) :
      AEStronglyMeasurable (z n c a d i) ν := by
    refine Fin.cases ?_ (fun r => ?_) a
    · by_cases hd : c = d
      · have hSum : AEStronglyMeasurable (fun x : E4 =>
            ∑ k : Fin 4, ∑ j : Fin 4, (g n x)⁻¹ k j * Γ n x k j i) ν := by
          apply Finset.aestronglyMeasurable_fun_sum Finset.univ
          intro k _
          apply Finset.aestronglyMeasurable_fun_sum Finset.univ
          intro j _
          exact (hInv n k j).mul (hΓ n k j i)
        simp only [z, Fin.cases_zero, hd, ite_true]
        exact hSum.neg
      · simp only [z, Fin.cases_zero, hd, ite_false]
        exact aestronglyMeasurable_const
    · change AEStronglyMeasurable (fun _ : E4 => (0 : ℝ)) ν
      exact aestronglyMeasurable_const
  have hqMeas (n : ℕ) (c : Fin m) (a : Fin 4) (d : Fin m) (j : Fin 4) (f : Fin m) (i : Fin 4) :
      AEStronglyMeasurable (fun x : E4 => q (g n x) c a d j f i) ν := by
    refine Fin.cases ?_ (fun r => ?_) a
    · change AEStronglyMeasurable (fun _ : E4 => (0 : ℝ)) ν
      exact aestronglyMeasurable_const
    · change AEStronglyMeasurable (fun x : E4 =>
          ∑ k : Fin 6, h (g n x) r k *
            (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then κ c d f else 0)) ν
      apply Finset.aestronglyMeasurable_fun_sum Finset.univ
      intro k _
      exact (hHodgeRow n r k).mul_const _
  refine ⟨heMeas, hzMeas, hqMeas, ?_⟩
  intro ε hε
  have hNearE : ∀ᶠ G : G4 in 𝓝 (1 : G4), ∀ a j i, ‖E G a j i‖ ≤ ε := by
    simp only [Filter.eventually_all]
    intro a j i
    have hNear : ∀ᶠ G : G4 in 𝓝 (1 : G4), dist (E G a j i) (E 1 a j i) < ε :=
      (Metric.tendsto_nhds.1 (hContE a j i)) ε hε
    filter_upwards [hNear] with G hG
    rw [dist_eq_norm, hEZero a j i, sub_zero] at hG
    exact hG.le
  have hNearQ : ∀ᶠ G : G4 in 𝓝 (1 : G4), ∀ c a d j f i,
      ‖q G c a d j f i - q (1 : G4) c a d j f i‖ ≤ ε := by
    simp only [Filter.eventually_all]
    intro c a d j f i
    have hNear : ∀ᶠ G : G4 in 𝓝 (1 : G4),
        dist (q G c a d j f i) (q 1 c a d j f i) < ε :=
      (Metric.tendsto_nhds.1 (hContQ c a d j f i)) ε hε
    filter_upwards [hNear] with G hG
    rw [dist_eq_norm] at hG
    exact hG.le
  obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff_ball.mp (hNearE.and hNearQ)
  filter_upwards [hGramLimit (δ / 2) (half_pos hδ), hInvLimit 1 zero_lt_one,
    hΓLimit (ε / 32) (by positivity)] with n hGramN hInvN hΓN
  intro x hx
  have hClose : g n x ∈ Metric.ball (1 : G4) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hGramN x hx).trans_lt (half_lt_self hδ)
  obtain ⟨hBoundE, hBoundQ⟩ := hBall (g n x) hClose
  refine ⟨?_, ?_, hBoundQ⟩
  · intro c a d j i
    by_cases hd : d = c
    · simpa only [e, hd, ite_true] using hBoundE a j i
    · simpa only [e, hd, ite_false, norm_zero] using hε.le
  · intro c a d i
    refine Fin.cases ?_ (fun r => ?_) a
    · by_cases hd : c = d
      · simpa only [z, Fin.cases_zero, hd, ite_true] using
          actual_christoffel_trace_norm_le (g n x) (Γ n x) i ε (hInvN x hx) (hΓN x hx)
      · simpa only [z, Fin.cases_zero, hd, ite_false, norm_zero] using hε.le
    · simpa only [z, Fin.cases_succ, norm_zero] using hε.le

run_cmd recordBoundary "PUBLIC_EXACT_COEFFICIENT_LIMIT_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateOriginalRescaledCoefficientsConverge
