import KnotHolonomy.FullContracts20261013.ASDGeometry
import KnotHolonomy.Dots.Development.ImmersedCobordism.RealCovectorWedge
import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

open Set Filter Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Analysis.SU2AngularConnection
open scoped Topology Manifold Matrix Matrix.Norms.Elementwise BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalCoulombNormalization

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B404:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ac5b98522e6b_B404_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B404" then
    IO.FS.withFile "B404_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"


private abbrev Gram := Matrix (Fin 4) (Fin 4) ℝ

private def flatSymbol (j a i : Fin 4) : ℝ :=
  let ξ : Fin 4 → ℝ := Pi.single j 1
  (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
      -ξ 1,  ξ 0, -ξ 3,  ξ 2;
      -ξ 2,  ξ 3,  ξ 0, -ξ 1;
      -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Gram) a i

private def positivePair (r : Fin 3) : Fin 6 := Fin.castLE (by decide : 3 ≤ 6) r

private def hodgeRow (g : Gram) (r : Fin 3) (k : Fin 6) : ℝ :=
  (if k = positivePair r then 1 else 0) +
    FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (positivePair r) k

private def pairSign (k : Fin 6) (j i : Fin 4) : ℝ :=
  (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
  (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0)

private def principal (g : Gram) (a j i : Fin 4) : ℝ :=
  Fin.cases (-(g⁻¹ j i)) (fun r : Fin 3 =>
    ∑ k : Fin 6, hodgeRow g r k * pairSign k j i) a

private def metricError (g : Gram) (a j i : Fin 4) : ℝ :=
  flatSymbol j a i - principal g a j i

private def quadraticCoefficient {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ)
    (g : Gram) (c : Fin m) (a : Fin 4) (d : Fin m) (j : Fin 4) (e : Fin m) (i : Fin 4) : ℝ :=
  Fin.cases 0 (fun r : Fin 3 =>
    ∑ k : Fin 6, hodgeRow g r k *
      (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then κ c d e else 0)) a

private theorem hodgeRow_at_one (r : Fin 3) (k : Fin 6) :
    hodgeRow 1 r k = (if k = positivePair r then 1 else 0) +
      (if k = ASDGeometry.complementaryPair (positivePair r) then 1 else 0) := by
  rw [hodgeRow, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.2.1]

private theorem principal_at_one (a j i : Fin 4) :
    principal 1 a j i = flatSymbol j a i := by
  refine Fin.cases ?_ (fun r => ?_) a
  · fin_cases j <;> fin_cases i <;>
      norm_num [principal, flatSymbol, Matrix.one_apply, Matrix.of_apply, Pi.single_apply]
  · simp only [principal, Fin.cases_succ]
    fin_cases r <;> fin_cases j <;> fin_cases i <;>
      norm_num [hodgeRow_at_one, flatSymbol, positivePair, pairSign, Fin.castLE,
        ASDGeometry.pairFirst, ASDGeometry.pairSecond, ASDGeometry.complementaryPair,
        Fin.sum_univ_succ, Matrix.of_apply, Pi.single_apply]

private theorem inverse_entry_continuous (j i : Fin 4) :
    ContinuousAt (fun g : Gram => g⁻¹ j i) (1 : Gram) := by
  have hInvReal : ContinuousAt (Ring.inverse : ℝ → ℝ) (1 : ℝ) := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have hInv : ContinuousAt (Inv.inv : Gram → Gram) (1 : Gram) :=
    continuousAt_matrix_inv (1 : Gram) (by simpa only [Matrix.det_one] using hInvReal)
  have hEval : Continuous (fun g : Gram => g j i) := continuous_id.matrix_elem j i
  exact hEval.continuousAt.comp hInv

private theorem hodgeRow_continuous (r : Fin 3) (k : Fin 6) :
    ContinuousAt (fun g : Gram => hodgeRow g r k) (1 : Gram) := by
  have hEval : Continuous (fun H : Matrix (Fin 6) (Fin 6) ℝ => H (positivePair r) k) :=
    continuous_id.matrix_elem (positivePair r) k
  exact continuousAt_const.add (hEval.continuousAt.comp
    FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.2.2)

private theorem principal_continuous (a j i : Fin 4) :
    ContinuousAt (fun g : Gram => principal g a j i) (1 : Gram) := by
  refine Fin.cases ?_ (fun r => ?_) a
  · exact (inverse_entry_continuous j i).neg
  · change ContinuousAt (fun g : Gram => ∑ k : Fin 6, hodgeRow g r k * pairSign k j i) (1 : Gram)
    apply tendsto_finsetSum Finset.univ
    intro k _
    exact (hodgeRow_continuous r k).mul continuousAt_const

private theorem metricError_continuous (a j i : Fin 4) :
    ContinuousAt (fun g : Gram => metricError g a j i) (1 : Gram) :=
  continuousAt_const.sub (principal_continuous a j i)

private theorem quadraticCoefficient_continuous {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ)
    (c : Fin m) (a : Fin 4) (d : Fin m) (j : Fin 4) (e : Fin m) (i : Fin 4) :
    ContinuousAt (fun g : Gram => quadraticCoefficient κ g c a d j e i) (1 : Gram) := by
  refine Fin.cases ?_ (fun r => ?_) a
  · exact continuousAt_const
  · change ContinuousAt (fun g : Gram => ∑ k : Fin 6, hodgeRow g r k *
      (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then κ c d e else 0)) (1 : Gram)
    apply tendsto_finsetSum Finset.univ
    intro k _
    exact (hodgeRow_continuous r k).mul continuousAt_const

private theorem simultaneous_coefficient_bounds {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ Mq : ℝ, 0 < δ ∧ 0 ≤ Mq ∧
      ∀ g : Gram, ‖g - 1‖ < δ →
        (∀ a j i, |metricError g a j i| ≤ ε) ∧
        (∀ c a d j e i, |quadraticCoefficient κ g c a d j e i| ≤ Mq) := by
  let QuadIndex := Fin m × Fin 4 × Fin m × Fin 4 × Fin m × Fin 4
  let quadOne (x : QuadIndex) :=
    |quadraticCoefficient κ 1 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2|
  obtain ⟨M, hM⟩ : BddAbove (Set.range quadOne) := (Set.finite_range quadOne).bddAbove
  have hE : ∀ᶠ g : Gram in 𝓝 1, ∀ a j i, |metricError g a j i| ≤ ε := by
    simp only [Filter.eventually_all]
    intro a j i
    have hzero : metricError 1 a j i = 0 := sub_eq_zero.mpr (principal_at_one a j i).symm
    have h := (Metric.tendsto_nhds.1 (metricError_continuous a j i)) ε hε
    filter_upwards [h] with g hg
    exact le_of_lt (by simpa only [Real.dist_eq, hzero, sub_zero] using hg)
  have hQ : ∀ᶠ g : Gram in 𝓝 1, ∀ c a d j e i,
      |quadraticCoefficient κ g c a d j e i| ≤ 1 + max M 0 := by
    simp only [Filter.eventually_all]
    intro c a d j e i
    have h := (Metric.tendsto_nhds.1 (quadraticCoefficient_continuous κ c a d j e i))
      1 (by norm_num)
    filter_upwards [h] with g hg
    have hnear : |quadraticCoefficient κ g c a d j e i -
        quadraticCoefficient κ 1 c a d j e i| ≤ 1 := le_of_lt (by simpa only [Real.dist_eq] using hg)
    have hbound : |quadraticCoefficient κ 1 c a d j e i| ≤ max M 0 :=
      (hM ⟨(c, a, d, j, e, i), rfl⟩).trans (le_max_left _ _)
    calc
      _ ≤ |quadraticCoefficient κ g c a d j e i -
            quadraticCoefficient κ 1 c a d j e i| +
          |quadraticCoefficient κ 1 c a d j e i| := by
        simpa only [sub_add_cancel] using
          abs_add_le (quadraticCoefficient κ g c a d j e i -
            quadraticCoefficient κ 1 c a d j e i) (quadraticCoefficient κ 1 c a d j e i)
      _ ≤ 1 + max M 0 := add_le_add hnear hbound
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hE.and hQ)
  refine ⟨δ, 1 + max M 0, hδ, add_nonneg (by norm_num) (le_max_right _ _), fun g hg => hball g ?_⟩
  simpa only [Metric.mem_ball, dist_eq_norm] using hg

run_cmd recordBoundary "IDENTITY_AND_SIMULTANEOUS_COEFFICIENT_BOUNDS_END"

private theorem select_ordered_entry (r s : Fin 4) (t : ℝ) (v : Fin 4 → Fin 4 → ℝ) :
    (∑ j : Fin 4, ∑ i : Fin 4, (if j = r ∧ i = s then t else 0) * v j i) =
      t * v r s := by
  calc
    _ = ∑ j : Fin 4, ∑ i : Fin 4, if j = r then (if i = s then t * v j i else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      by_cases hj : j = r <;> by_cases hi : i = s <;> simp [hj, hi]
    _ = _ := by simp

private theorem contract_oriented_pair (k : Fin 6) (v : Fin 4 → Fin 4 → ℝ) :
    (∑ j : Fin 4, ∑ i : Fin 4, pairSign k j i * v j i) =
      v (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) -
      v (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k) := by
  simp only [pairSign, sub_mul, Finset.sum_sub_distrib, select_ordered_entry, one_mul]

private theorem weight_then_contract (H : Fin 6 → ℝ)
    (p : Fin 6 → Fin 4 → Fin 4 → ℝ) (v : Fin 4 → Fin 4 → ℝ) :
    (∑ j : Fin 4, ∑ i : Fin 4, (∑ k : Fin 6, H k * p k j i) * v j i) =
      ∑ k : Fin 6, H k * (∑ j : Fin 4, ∑ i : Fin 4, p k j i * v j i) := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  calc
    _ = ∑ j : Fin 4, ∑ k : Fin 6, ∑ i : Fin 4, H k * (p k j i * v j i) := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

private theorem contract_metric_error {m : ℕ} (g : Gram) (a : Fin 4) (c : Fin m)
    (J : Fin m → Fin 4 → Fin 4 → ℝ) :
    (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, (if d = c then metricError g a j i else 0) * J d j i) =
      ∑ j : Fin 4, ∑ i : Fin 4, metricError g a j i * J c j i := by
  calc
    _ = ∑ d : Fin m, if d = c then (∑ j : Fin 4, ∑ i : Fin 4, metricError g a j i * J d j i) else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d = c <;> simp [hd]
    _ = _ := by simp

private theorem flat_as_principal_plus_error (g : Gram) (a : Fin 4) (v : Fin 4 → Fin 4 → ℝ) :
    (∑ j : Fin 4, ∑ i : Fin 4, flatSymbol j a i * v j i) =
      (∑ j : Fin 4, ∑ i : Fin 4, principal g a j i * v j i) +
      (∑ j : Fin 4, ∑ i : Fin 4, metricError g a j i * v j i) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold metricError
  ring

private def lowerCoefficient {m : ℕ} (g : Gram) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (c : Fin m) (a : Fin 4) (d : Fin m) (i : Fin 4) : ℝ :=
  Fin.cases (if c = d then -(∑ k : Fin 4, ∑ j : Fin 4, g⁻¹ k j * Γ k j i) else 0)
    (fun _ : Fin 3 => 0) a

private theorem contract_trace_lower {m : ℕ} (g : Gram) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (c : Fin m) (u : Fin m → Fin 4 → ℝ) :
    (∑ d : Fin m, ∑ i : Fin 4, lowerCoefficient g Γ c 0 d i * u d i) =
      -(∑ k : Fin 4, (∑ j : Fin 4, ∑ i : Fin 4, g⁻¹ j i * Γ j i k) * u c k) := by
  calc
    _ = ∑ d : Fin m, if d = c then -(∑ k : Fin 4,
          (∑ j : Fin 4, ∑ i : Fin 4, g⁻¹ j i * Γ j i k) * u d k) else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d = c
      · subst d
        simp [lowerCoefficient, neg_mul, Finset.sum_neg_distrib]
      · simp [lowerCoefficient, hd, Ne.symm hd]
    _ = _ := by simp

private theorem negative_covariant_trace (g : Gram) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (u : Fin 4 → ℝ) (J : Fin 4 → Fin 4 → ℝ)
    (h : -(∑ j : Fin 4, ∑ i : Fin 4,
      g⁻¹ j i * (J j i - ∑ k : Fin 4, Γ j i k * u k)) = 0) :
    (∑ j : Fin 4, ∑ i : Fin 4, -(g⁻¹ j i) * J j i) =
      -(∑ k : Fin 4, (∑ j : Fin 4, ∑ i : Fin 4, g⁻¹ j i * Γ j i k) * u k) := by
  simp only [mul_sub, Finset.sum_sub_distrib, neg_eq_zero, sub_eq_zero] at h
  have hΓ : (∑ j : Fin 4, ∑ i : Fin 4, g⁻¹ j i * (∑ k : Fin 4, Γ j i k * u k)) =
      ∑ k : Fin 4, (∑ j : Fin 4, ∑ i : Fin 4, g⁻¹ j i * Γ j i k) * u k := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    calc
      _ = ∑ j : Fin 4, ∑ k : Fin 4, ∑ i : Fin 4, g⁻¹ j i * (Γ j i k * u k) := by
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  simp only [neg_mul, Finset.sum_neg_distrib]
  rw [h, hΓ]

private def rawCurvature {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ)
    (u : Fin m → Fin 4 → ℝ) (J : Fin m → Fin 4 → Fin 4 → ℝ) (c : Fin m) (k : Fin 6) : ℝ :=
  J c (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) -
  J c (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k) +
  ∑ d : Fin m, ∑ e : Fin m,
    κ c d e * u d (ASDGeometry.pairFirst k) * u e (ASDGeometry.pairSecond k)

private theorem contract_bracket {m : ℕ} (g : Gram) (r : Fin 3)
    (κ : Fin m → Fin m → Fin m → ℝ) (u : Fin m → Fin 4 → ℝ) (c : Fin m) :
    (∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
      quadraticCoefficient κ g c r.succ d j e i * u d j * u e i) =
    ∑ k : Fin 6, hodgeRow g r k *
      (∑ d : Fin m, ∑ e : Fin m,
        κ c d e * u d (ASDGeometry.pairFirst k) * u e (ASDGeometry.pairSecond k)) := by
  let W := fun (k : Fin 6) (d e : Fin m) =>
    κ c d e * u d (ASDGeometry.pairFirst k) * u e (ASDGeometry.pairSecond k)
  let p := fun (d e : Fin m) (k : Fin 6) (j i : Fin 4) =>
    if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then κ c d e else 0
  change (∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
      (∑ k : Fin 6, hodgeRow g r k * p d e k j i) * u d j * u e i) =
    ∑ k : Fin 6, hodgeRow g r k * (∑ d : Fin m, ∑ e : Fin m, W k d e)
  calc
    _ = ∑ d : Fin m, ∑ e : Fin m, ∑ j : Fin 4, ∑ i : Fin 4,
        (∑ k : Fin 6, hodgeRow g r k * p d e k j i) * (u d j * u e i) := by
      simp only [mul_assoc]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ d : Fin m, ∑ e : Fin m, ∑ k : Fin 6, hodgeRow g r k * W k d e := by
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro e _
      rw [weight_then_contract]
      simp only [W, p, select_ordered_entry, mul_assoc]
    _ = ∑ d : Fin m, ∑ k : Fin 6, ∑ e : Fin m, hodgeRow g r k * W k d e := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm

private theorem weighted_hodge_apply (g : Gram) (r : Fin 3) (v : Fin 6 → ℝ) :
    (∑ k : Fin 6, hodgeRow g r k * v k) =
      v (positivePair r) +
        ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (positivePair r) k * v k := by
  simp [hodgeRow, add_mul, Finset.sum_add_distrib, ite_mul]

run_cmd recordBoundary "ORIENTED_PAIR_AND_TRACE_CONTRACTIONS_END"

private theorem principal_normalized {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ)
    (g : Gram) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (u : Fin m → Fin 4 → ℝ) (J : Fin m → Fin 4 → Fin 4 → ℝ) (ζ : Fin m → Fin 6 → ℝ)
    (hTrace : ∀ c : Fin m, -(∑ j : Fin 4, ∑ i : Fin 4,
      g⁻¹ j i * (J c j i - ∑ k : Fin 4, Γ j i k * u c k)) = 0)
    (hPositive : ∀ (c : Fin m) (r : Fin 3),
      (1 / 2 : ℝ) * (rawCurvature κ u J c (positivePair r) +
        ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (positivePair r) k *
          rawCurvature κ u J c k) = ζ c (positivePair r))
    (c : Fin m) (a : Fin 4) :
    (∑ j : Fin 4, ∑ i : Fin 4, principal g a j i * J c j i) =
      Fin.cases (0 : ℝ) (fun r : Fin 3 => 2 * ζ c (positivePair r)) a +
      (∑ d : Fin m, ∑ i : Fin 4, lowerCoefficient g Γ c a d i * u d i) -
      (∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
        quadraticCoefficient κ g c a d j e i * u d j * u e i) := by
  refine Fin.cases ?_ (fun r => ?_) a
  · simp only [principal, quadraticCoefficient, Fin.cases_zero, zero_add, zero_mul,
      Finset.sum_const_zero, sub_zero, contract_trace_lower]
    exact negative_covariant_trace g Γ (u c) (J c) (hTrace c)
  · simp only [principal, lowerCoefficient, Fin.cases_succ, zero_mul,
      Finset.sum_const_zero, add_zero, contract_bracket]
    rw [weight_then_contract]
    simp only [contract_oriented_pair]
    have h := hPositive c r
    rw [← weighted_hodge_apply] at h
    simp only [rawCurvature, mul_add, Finset.sum_add_distrib] at h
    linarith only [h]

run_cmd recordBoundary "ALL_ORIGINAL_PHYSICAL_ROWS_NORMALIZED_END"

set_option linter.unusedVariables false in
theorem original_metric_coulomb_principal_and_normalized_weak_rows :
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
        Fin.cases (0 : ℝ) (fun r : Fin 3 =>
          ∑ k : Fin 6, h g r k *
            (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then κ c d e else 0)) a;
      (∀ (a j i : Fin 4), P (1 : G4) a j i = A j a i) ∧
      (∀ (a j i : Fin 4), ContinuousAt (fun g : G4 => E g a j i) (1 : G4)) ∧
      (∀ (c : Fin m) (a : Fin 4) (d : Fin m) (j : Fin 4) (e : Fin m) (i : Fin 4),
        ContinuousAt (fun g : G4 => q g c a d j e i) (1 : G4)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ M_q : ℝ, 0 < δ ∧ 0 ≤ M_q ∧
        ∀ g : G4, ‖g - 1‖ < δ →
          (∀ a j i, |E g a j i| ≤ ε) ∧
          (∀ c a d j e i, |q g c a d j e i| ≤ M_q)) ∧
      ∀ (g : G4) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
        (u : Fin m → Fin 4 → ℝ) (J : Fin m → Fin 4 → Fin 4 → ℝ)
        (ζ : Fin m → Fin 6 → ℝ),
        let Z := fun (c : Fin m) (a : Fin 4) (d : Fin m) (i : Fin 4) =>
          Fin.cases (if c = d then -(∑ k : Fin 4, ∑ j : Fin 4, g⁻¹ k j * Γ k j i) else 0)
            (fun _ : Fin 3 => 0) a;
        let F := fun (c : Fin m) (k : Fin 6) =>
          J c (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) -
          J c (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k) +
          ∑ d : Fin m, ∑ e : Fin m,
            κ c d e * u d (ASDGeometry.pairFirst k) * u e (ASDGeometry.pairSecond k);
        (∀ c : Fin m,
          -(∑ j : Fin 4, ∑ i : Fin 4,
            g⁻¹ j i * (J c j i - ∑ k : Fin 4, Γ j i k * u c k)) = 0) →
        (∀ (c : Fin m) (a : Fin 3),
          (1 / 2 : ℝ) * (F c (b a) +
            ∑ k : Fin 6,
              FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (b a) k * F c k)
            = ζ c (b a)) →
        ∀ (c : Fin m) (a : Fin 4),
          (∑ j : Fin 4, ∑ i : Fin 4, A j a i * J c j i) =
            Fin.cases (0 : ℝ) (fun r : Fin 3 => 2 * ζ c (b r)) a +
            (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4,
              (if d = c then E g a j i else 0) * J d j i) +
            (∑ d : Fin m, ∑ i : Fin 4, Z c a d i * u d i) -
            (∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
              q g c a d j e i * u d j * u e i) := by
  intro G4 S A b h P E m κ q
  refine ⟨principal_at_one, metricError_continuous, quadraticCoefficient_continuous κ,
    simultaneous_coefficient_bounds κ, ?_⟩
  intro g Γ u J ζ Z F hTrace hPositive c a
  change (∑ j : Fin 4, ∑ i : Fin 4, flatSymbol j a i * J c j i) =
    Fin.cases (0 : ℝ) (fun r : Fin 3 => 2 * ζ c (positivePair r)) a +
    (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4,
      (if d = c then metricError g a j i else 0) * J d j i) +
    (∑ d : Fin m, ∑ i : Fin 4, lowerCoefficient g Γ c a d i * u d i) -
    (∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
      quadraticCoefficient κ g c a d j e i * u d j * u e i)
  rw [flat_as_principal_plus_error g a (J c),
    principal_normalized κ g Γ u J ζ hTrace hPositive c a, contract_metric_error]
  ring

run_cmd recordBoundary "EXACT_PUBLIC_NORMALIZATION_AND_BOUNDS_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalCoulombNormalization

set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
