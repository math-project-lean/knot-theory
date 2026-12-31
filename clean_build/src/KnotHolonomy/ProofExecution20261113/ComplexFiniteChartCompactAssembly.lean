import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Complex.Basic

noncomputable section

open Set Filter
open scoped _root_.Topology BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.ComplexFiniteChartCompactAssembly

universe u v w

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B397:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private theorem dense_approximants {E : Type u} [NormedAddCommGroup E]
    (D : Set E) (hD : Dense D) (x : ℕ → E) (hx : ∀ n, ‖x n‖ ≤ 1) :
    ∃ d : ℕ → E, (∀ n, d n ∈ D ∩ Metric.closedBall (0 : E) 2) ∧
      Tendsto (fun n => d n - x n) atTop (𝓝 0) := by
  have hDenom (n : ℕ) : 0 < (n : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
  have hChoose (n : ℕ) : ∃ d ∈ D, dist (x n) d < 1 / ((n : ℝ) + 1) :=
    Metric.mem_closure_iff.mp (hD (x n)) _ (div_pos zero_lt_one (hDenom n))
  choose d hIn hdist using hChoose
  refine ⟨d, ?_, ?_⟩
  · intro n
    refine ⟨hIn n, Metric.mem_closedBall.mpr ?_⟩
    have hOne : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (hDenom n)).2
      have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    calc
      dist (d n) 0 ≤ dist (d n) (x n) + dist (x n) 0 := dist_triangle _ _ _
      _ ≤ 1 + 1 := by
        apply add_le_add
        · rw [dist_comm]
          exact (hdist n).le.trans hOne
        · simpa only [dist_zero_right] using hx n
      _ = 2 := by norm_num
  · apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    have hNat : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hUpper : (1 : ℝ) / ((n : ℝ) + 1) < ε := by
      have hBig : (1 : ℝ) / ε < (n : ℝ) + 1 := by linarith
      have hProd := (div_lt_iff₀ hε).mp hBig
      exact (div_lt_iff₀ (hDenom n)).mpr
        (by simpa only [mul_comm] using hProd)
    rw [dist_zero_right, ← dist_eq_norm, dist_comm]
    exact (hdist n).trans hUpper

run_cmd recordBoundary "DENSE_CLOSED_TWO_BALL_APPROXIMANTS_END"

private theorem reconstruction_cauchy
    {E : Type u} {H : Type v} {C : Type w}
    [NormedAddCommGroup H] [NormedAddCommGroup C]
    (I : E → H) (D : Set E) (m : ℕ) (r : Fin m → E → C) (A : ℝ) (hA : 0 ≤ A)
    (hRec : ∀ x ∈ D, ∀ y ∈ D, ‖I x - I y‖ ≤ A * (∑ j : Fin m, ‖r j x - r j y‖))
    (d : ℕ → E) (hd : ∀ n, d n ∈ D) (z : Fin m → C)
    (hz : ∀ j, Tendsto (fun n => r j (d n)) atTop (𝓝 (z j))) :
    CauchySeq (fun n => I (d n)) := by
  let q (n : ℕ) := ∑ j : Fin m, dist (r j (d n)) (z j)
  let e (n : ℕ) := A * q n
  have hSum : Tendsto q atTop (𝓝 0) := by
    have hDist (j : Fin m) :
        Tendsto (fun n : ℕ => dist (r j (d n)) (z j)) atTop (𝓝 (dist (z j) (z j))) :=
      (hz j).dist (tendsto_const_nhds (x := z j))
    have hTotal :
        Tendsto (fun n : ℕ => ∑ j : Fin m, dist (r j (d n)) (z j)) atTop
          (𝓝 (∑ j : Fin m, dist (z j) (z j))) :=
      tendsto_finsetSum Finset.univ (fun j _ => hDist j)
    simpa only [q, dist_self, Finset.sum_const_zero] using hTotal
  have hE : Tendsto e atTop (𝓝 0) := by
    simpa only [e, mul_zero] using (tendsto_const_nhds (x := A)).mul hSum
  have hPair (n k : ℕ) :
      dist (I (d n)) (I (d k)) ≤ e n + e k := by
    rw [dist_eq_norm]
    refine (hRec _ (hd n) _ (hd k)).trans ?_
    have hS : (∑ j : Fin m, ‖r j (d n) - r j (d k)‖) ≤ q n + q k := by
      change (∑ j : Fin m, ‖r j (d n) - r j (d k)‖) ≤
        (∑ j : Fin m, dist (r j (d n)) (z j)) + ∑ j : Fin m, dist (r j (d k)) (z j)
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      rw [← dist_eq_norm]
      exact (dist_triangle (r j (d n)) (z j) (r j (d k))).trans_eq
        (by rw [dist_comm (z j) (r j (d k))])
    exact (mul_le_mul_of_nonneg_left hS hA).trans_eq (mul_add A (q n) (q k))
  apply Metric.cauchySeq_iff.2
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hE (ε / 2) (half_pos hε)
  have hBelow (n : ℕ) (hn : N ≤ n) : e n < ε / 2 :=
    (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hN n hn)
  refine ⟨N, fun n hn k hk => (hPair n k).trans_lt ?_⟩
  exact (add_lt_add (hBelow n hn) (hBelow k hk)).trans_eq (add_halves ε)

run_cmd recordBoundary "FINITE_COORDINATE_RECONSTRUCTION_CAUCHY_END"

theorem compact_embedding_from_dense_finite_chart_readouts :
∀ (E : Type u) (H : Type v) (C : Type w)
      [NormedAddCommGroup E] [NormedSpace ℂ E]
      [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup C]
      (i : E →L[ℂ] H) (D : Set E), Dense D →
      ∀ (m : ℕ) (r : Fin m → E → C) (A : ℝ), 0 ≤ A →
        (∀ x ∈ D, ∀ y ∈ D, ‖i x - i y‖ ≤ A * (∑ j : Fin m, ‖r j x - r j y‖)) →
        (∀ j : Fin m, IsCompact (closure (r j '' (D ∩ Metric.closedBall (0 : E) 2)))) →
        ∀ x : ℕ → E, (∀ n, ‖x n‖ ≤ 1) →
          ∃ (y : H) (φ : ℕ → ℕ), StrictMono φ ∧
            Tendsto (fun n => i (x (φ n))) atTop (𝓝 y) := by
  intro E H C gE nE gH nH cH gC i D hD m r A hA hRec hCompact x hx
  obtain ⟨d, hd, hNear⟩ := dense_approximants D hD x hx
  let S : Set E := D ∩ Metric.closedBall (0 : E) 2
  let K (j : Fin m) := closure (r j '' S)
  let a (n : ℕ) (j : Fin m) := r j (d n)
  have hProd : IsCompact (Set.pi Set.univ K) := isCompact_univ_pi hCompact
  have hIn (n : ℕ) : a n ∈ Set.pi Set.univ K := by
    intro j _
    exact subset_closure ⟨d n, hd n, rfl⟩
  obtain ⟨z, _, φ, hφ, hz⟩ := hProd.tendsto_subseq hIn
  have hCoord (j : Fin m) : Tendsto (fun n => r j (d (φ n))) atTop (𝓝 (z j)) :=
    tendsto_pi_nhds.mp hz j
  have hCauchy := reconstruction_cauchy i D m r A hA hRec (fun n => d (φ n))
    (fun n => (hd (φ n)).1) z hCoord
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hNearI : Tendsto (fun n => i (d n) - i (x n)) atTop (𝓝 0) := by
    have h := (i.continuous.tendsto 0).comp hNear
    simpa only [Function.comp_def, i.map_sub, map_zero] using h
  have hNearSub : Tendsto (fun n => i (d (φ n)) - i (x (φ n))) atTop (𝓝 0) :=
    hNearI.comp hφ.tendsto_atTop
  exact ⟨y, φ, hφ, by simpa only [sub_sub_cancel, sub_zero] using hy.sub hNearSub⟩

run_cmd recordBoundary "EXACT_DENSE_FINITE_CHART_SUBSEQUENCE_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.ComplexFiniteChartCompactAssembly
