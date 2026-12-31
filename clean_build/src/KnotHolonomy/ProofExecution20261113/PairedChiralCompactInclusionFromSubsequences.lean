import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.PairedChiralCompactInclusionFromSubsequences

universe u

open Set
open Filter
open Function
open scoped Topology
open scoped ENNReal

set_option autoImplicit false

private theorem compact_closure_image_of_subsequences {X Y : Type u} [MetricSpace Y]
    (f : X → Y) (S : Set X)
    (hSub : ∀ x : ℕ → X, (∀ n, x n ∈ S) →
      ∃ (s : ℕ → ℕ) (y : Y), StrictMono s ∧ Tendsto (fun n => f (x (s n))) atTop (𝓝 y)) :
    IsCompact (closure (f '' S)) := by
  apply IsSeqCompact.isCompact
  intro z hz
  have hApprox (n : ℕ) : ∃ x ∈ S, dist (z n) (f x) < 1 / ((n : ℝ) + 1) := by
    have hRadius : 0 < 1 / ((n : ℝ) + 1) :=
      div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
    obtain ⟨w, ⟨x, hx, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 (hz n) _ hRadius
    exact ⟨x, hx, hd⟩
  choose x hx hdist using hApprox
  obtain ⟨s, y, hs, hy⟩ := hSub x hx
  have hRadiusZero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hDistZero : Tendsto (fun n => dist (z (s n)) (f (x (s n)))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hRadiusZero.comp hs.tendsto_atTop)
      (fun _ => dist_nonneg) (fun n => (hdist (s n)).le)
  have hzSub : Tendsto (z ∘ s) atTop (𝓝 y) := (tendsto_iff_of_dist hDistZero).2 hy
  exact ⟨y, isClosed_closure.mem_of_tendsto hzSub (Eventually.of_forall fun n => hz (s n)),
    s, hs, hzSub⟩

run_cmd Lean.logInfo "B451_SEQ_COMPACT_OF_ACTUAL_CLOSURE"

theorem original_two_bounded_chiral_subsequence_inclusions_give_actual_compact_block :
    ∀ (XP XM SP SM : Type u)
        [NormedAddCommGroup XP] [NormedSpace ℂ XP] [NormedAddCommGroup XM] [NormedSpace ℂ XM]
        [NormedAddCommGroup SP] [NormedSpace ℂ SP] [NormedAddCommGroup SM] [NormedSpace ℂ SM],
      ∀ (iP : XP →L[ℂ] SP) (iM : XM →L[ℂ] SM),
        (∀ x : ℕ → XP, (∀ n, ‖x n‖ ≤ 1) →
          ∃ (s : ℕ → ℕ) (y : SP), StrictMono s ∧ Tendsto (fun n => iP (x (s n))) atTop (𝓝 y)) →
        (∀ x : ℕ → XM, (∀ n, ‖x n‖ ≤ 1) →
          ∃ (s : ℕ → ℕ) (y : SM), StrictMono s ∧ Tendsto (fun n => iM (x (s n))) atTop (𝓝 y)) →
        ∃ i : WithLp 2 (XP × XM) →L[ℂ] WithLp 2 (SP × SM),
          IsCompactOperator i ∧
          ∀ x : WithLp 2 (XP × XM),
            WithLp.ofLp (i x) = (iP (WithLp.ofLp x).1, iM (WithLp.ofLp x).2) := by
  intro XP XM SP SM _ _ _ _ _ _ _ _ iP iM hPlus hMinus
  let X := WithLp 2 (XP × XM)
  let Y := WithLp 2 (SP × SM)
  let eX := WithLp.prodContinuousLinearEquiv 2 ℂ XP XM
  let eY := WithLp.prodContinuousLinearEquiv 2 ℂ SP SM
  let i : X →L[ℂ] Y :=
    eY.symm.toContinuousLinearMap.comp ((iP.prodMap iM).comp eX.toContinuousLinearMap)
  have hValue (x : X) :
      WithLp.ofLp (i x) = (iP (WithLp.ofLp x).1, iM (WithLp.ofLp x).2) := rfl
  let B : Set X := Metric.closedBall 0 1
  have hSub (x : ℕ → X) (hx : ∀ n, x n ∈ B) :
      ∃ (s : ℕ → ℕ) (y : Y), StrictMono s ∧ Tendsto (fun n => i (x (s n))) atTop (𝓝 y) := by
    have hUnit (n : ℕ) : ‖x n‖ ≤ 1 := by
      simpa only [B, Metric.mem_closedBall, dist_zero_right] using hx n
    have hXP (n : ℕ) : ‖(WithLp.ofLp (x n)).1‖ ≤ 1 :=
      (WithLp.norm_fst_le XP (x n)).trans (hUnit n)
    have hXM (n : ℕ) : ‖(WithLp.ofLp (x n)).2‖ ≤ 1 :=
      (WithLp.norm_snd_le XP (x n)).trans (hUnit n)
    obtain ⟨sP, yP, hsP, hyP⟩ := hPlus (fun n => (WithLp.ofLp (x n)).1) hXP
    obtain ⟨sM, yM, hsM, hyM⟩ :=
      hMinus (fun n => (WithLp.ofLp (x (sP n))).2) (fun n => hXM (sP n))
    have hPair : Tendsto (fun n => (iP (WithLp.ofLp (x (sP (sM n)))).1,
        iM (WithLp.ofLp (x (sP (sM n)))).2)) atTop (𝓝 (yP, yM)) :=
      (hyP.comp hsM.tendsto_atTop).prodMk_nhds hyM
    refine ⟨sP ∘ sM, WithLp.toLp 2 (yP, yM), hsP.comp hsM, ?_⟩
    exact ((WithLp.prod_continuous_toLp 2 SP SM).tendsto (yP, yM)).comp hPair
  refine ⟨i, ?_, hValue⟩
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall (i : X →ₗ[ℂ] Y) zero_lt_one).2
  exact compact_closure_image_of_subsequences i B hSub

end KnotHolonomy.ProofExecution20261113.PairedChiralCompactInclusionFromSubsequences

run_cmd Lean.logInfo "B451_SOURCE_EOF"
