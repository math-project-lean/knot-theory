import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.ComplexCompactEmbeddingClosedRange

universe u v w

open Set Filter Submodule
open scoped _root_.Topology

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B394:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c8c497de9e0f_B394_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B394" then
    IO.FS.withFile "B394_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

section Hilbert

variable {E : Type u} {F : Type v} {H : Type w}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [NormedAddCommGroup H] [NormedSpace ℂ H]

private theorem cauchy_of_two_images
    (i : E →L[ℂ] F) (T : E →L[ℂ] H) (C : ℝ)
    (hest : ∀ x : E, ‖x‖ ≤ C * (‖i x‖ + ‖T x‖))
    (x : ℕ → E) (hi : CauchySeq (fun n => i (x n)))
    (hT : CauchySeq (fun n => T (x n))) : CauchySeq x := by
  have hi' := cauchySeq_iff_tendsto_dist_atTop_0.mp hi
  have hT' := cauchySeq_iff_tendsto_dist_atTop_0.mp hT
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  have hUpper : Tendsto (fun p : ℕ × ℕ =>
      C * (dist (i (x p.1)) (i (x p.2)) + dist (T (x p.1)) (T (x p.2)))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ × ℕ => C) atTop (𝓝 C)).mul (hi'.add hT'))
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hUpper
  simpa only [dist_eq_norm, map_sub] using hest (x p.1 - x p.2)

private theorem kernel_finite [CompleteSpace E]
    (i : E →L[ℂ] F) (T : E →L[ℂ] H) (C : ℝ)
    (hest : ∀ x : E, ‖x‖ ≤ C * (‖i x‖ + ‖T x‖))
    (hseq : ∀ x : ℕ → E, (∀ n, ‖x n‖ ≤ 1) →
      ∃ (y : F) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun n => i (x (φ n))) atTop (𝓝 y)) : FiniteDimensional ℂ T.ker := by
  letI : CompleteSpace T.ker := IsClosed.completeSpace_coe (hs := T.isClosed_ker)
  apply FiniteDimensional.of_isCompact_closedBall ℂ (r := 1) zero_lt_one (c := 0)
  apply isCompact_iff_isSeqCompact.mpr
  intro x hx
  obtain ⟨y, φ, hφ, hi⟩ := hseq (fun n => (x n : E)) (fun n => by
    simpa only [Metric.mem_closedBall, dist_zero_right, Submodule.norm_coe] using hx n)
  have hcT : CauchySeq (fun n => T (x (φ n) : E)) := by
    have hzero (n : ℕ) : T (x (φ n) : E) = 0 := (x (φ n)).property
    simp only [hzero]
    exact cauchySeq_const (0 : H)
  have hc := cauchy_of_two_images i T C hest (fun n => (x (φ n) : E)) hi.cauchySeq hcT
  have hc' : CauchySeq (x ∘ φ) := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    have hdist := cauchySeq_iff_tendsto_dist_atTop_0.mp hc
    exact hdist
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hc'
  exact ⟨x₀, Metric.isClosed_closedBall.mem_of_tendsto hx₀
    (Eventually.of_forall fun n => hx (φ n)), φ, hφ, hx₀⟩

run_cmd recordBoundary "CAUCHY_TRANSFER_AND_FINITE_KERNEL_READY"

private theorem is_zero_of_orthogonal_mem_kernel
    (T : E →L[ℂ] H) {x : E} (hxO : x ∈ T.kerᗮ) (hTx : T x = 0) : x = 0 := by
  have hx : x ∈ T.ker ⊓ T.kerᗮ := ⟨hTx, hxO⟩
  rw [T.ker.inf_orthogonal_eq_bot] at hx
  exact (Submodule.mem_bot ℂ).mp hx

private theorem orthogonal_coercivity [CompleteSpace E]
    (i : E →L[ℂ] F) (T : E →L[ℂ] H) (C : ℝ)
    (hest : ∀ x : E, ‖x‖ ≤ C * (‖i x‖ + ‖T x‖))
    (hseq : ∀ x : ℕ → E, (∀ n, ‖x n‖ ≤ 1) →
      ∃ (y : F) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun n => i (x (φ n))) atTop (𝓝 y)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ x : E, x ∈ T.kerᗮ → ‖x‖ ≤ C' * ‖T x‖ := by
  classical
  by_contra hcoercive
  let c (n : ℕ) : ℝ := (n : ℝ) + 1
  have hc (n : ℕ) : 0 < c n := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
  have hbad (n : ℕ) : ∃ x : E, x ∈ T.kerᗮ ∧ c n * ‖T x‖ < ‖x‖ := by
    by_contra hn
    exact hcoercive ⟨c n, hc n, fun x hx => le_of_not_gt fun h => hn ⟨x, hx, h⟩⟩
  choose x hx hlarge using hbad
  have hxNorm (n : ℕ) : 0 < ‖x n‖ :=
    (mul_nonneg (hc n).le (norm_nonneg (T (x n)))).trans_lt (hlarge n)
  let a (n : ℕ) : ℂ := (((‖x n‖)⁻¹ : ℝ) : ℂ)
  have haNorm (n : ℕ) : ‖a n‖ = ‖x n‖⁻¹ := by
    change ‖(((‖x n‖)⁻¹ : ℝ) : ℂ)‖ = ‖x n‖⁻¹
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hxNorm n).le)]
  let z (n : ℕ) : E := a n • x n
  have hzNorm (n : ℕ) : ‖z n‖ = 1 := by
    change ‖a n • x n‖ = 1
    rw [norm_smul, haNorm, inv_mul_cancel₀ (hxNorm n).ne']
  have hzO (n : ℕ) : z n ∈ T.kerᗮ := (T.kerᗮ).smul_mem (a n) (hx n)
  have hzSmall (n : ℕ) : ‖T (z n)‖ ≤ 1 / c n := by
    change ‖T (a n • x n)‖ ≤ 1 / c n
    rw [map_smul, norm_smul, haNorm]
    apply (le_div_iff₀ (hc n)).2
    calc
      ‖x n‖⁻¹ * ‖T (x n)‖ * c n = ‖x n‖⁻¹ * (c n * ‖T (x n)‖) := by
        rw [mul_assoc, mul_comm ‖T (x n)‖ (c n)]
      _ ≤ ‖x n‖⁻¹ * ‖x n‖ := mul_le_mul_of_nonneg_left (hlarge n).le
        (inv_nonneg.mpr (hxNorm n).le)
      _ = 1 := inv_mul_cancel₀ (hxNorm n).ne'
  have hzT : Tendsto (fun n => T (z n)) atTop (𝓝 (0 : H)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hzBound : Tendsto (fun n => 1 / c n) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [sub_zero] using
      squeeze_zero (fun n => norm_nonneg (T (z n))) hzSmall hzBound
  obtain ⟨y, φ, hφ, hi⟩ := hseq z (fun n => (hzNorm n).le)
  have hTφ : Tendsto (fun n => T (z (φ n))) atTop (𝓝 (0 : H)) := hzT.comp hφ.tendsto_atTop
  have hcz := cauchy_of_two_images i T C hest (fun n => z (φ n)) hi.cauchySeq hTφ.cauchySeq
  obtain ⟨z₀, hz₀⟩ := cauchySeq_tendsto_of_complete hcz
  have hz₀O : z₀ ∈ T.kerᗮ := T.ker.isClosed_orthogonal.mem_of_tendsto hz₀
    (Eventually.of_forall fun n => hzO (φ n))
  have hz₀T : T z₀ = 0 := tendsto_nhds_unique ((T.continuous.tendsto z₀).comp hz₀) hTφ
  have hnormConst : Tendsto (fun n => ‖z (φ n)‖) atTop (𝓝 (1 : ℝ)) := by
    simpa only [hzNorm] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have hz₀Norm : ‖z₀‖ = 1 := tendsto_nhds_unique hz₀.norm hnormConst
  rw [is_zero_of_orthogonal_mem_kernel T hz₀O hz₀T, norm_zero] at hz₀Norm
  exact zero_ne_one hz₀Norm

run_cmd recordBoundary "ORTHOGONAL_COERCIVITY_READY"

private theorem orthogonal_preimage [CompleteSpace E]
    (T : E →L[ℂ] H) {y : H} (hy : y ∈ T.range) :
    ∃! x : E, x ∈ T.kerᗮ ∧ T x = y := by
  letI : CompleteSpace T.ker := IsClosed.completeSpace_coe (hs := T.isClosed_ker)
  obtain ⟨x, hx⟩ := hy
  let z : E := x - T.ker.starProjection x
  have hzO : z ∈ T.kerᗮ := sub_starProjection_mem_orthogonal (K := T.ker) x
  have hproj : T (T.ker.starProjection x) = 0 := T.ker.starProjection_apply_mem x
  have hzT : T z = y := by
    change T (x - T.ker.starProjection x) = y
    rw [map_sub, hproj, sub_zero]
    exact hx
  refine ⟨z, ⟨hzO, hzT⟩, ?_⟩
  intro z' hz'
  apply sub_eq_zero.mp
  apply is_zero_of_orthogonal_mem_kernel T ((T.kerᗮ).sub_mem hz'.1 hzO)
  rw [map_sub, hz'.2, hzT, sub_self]

private theorem closed_range_of_orthogonal_coercivity [CompleteSpace E]
    (T : E →L[ℂ] H) (C' : ℝ) (hC' : ∀ x : E, x ∈ T.kerᗮ → ‖x‖ ≤ C' * ‖T x‖) :
    IsClosed (T.range : Set H) := by
  classical
  apply isSeqClosed_iff_isClosed.mp
  intro y y₀ hy hy₀
  have hpre (n : ℕ) : ∃ z : E, z ∈ T.kerᗮ ∧ T z = y n :=
    (orthogonal_preimage T (hy n)).exists
  choose z hz hT using hpre
  have hCauchyImg : CauchySeq y := hy₀.cauchySeq
  have hDist := cauchySeq_iff_tendsto_dist_atTop_0.mp hCauchyImg
  have hUpper : Tendsto (fun p : ℕ × ℕ => C' * dist (y p.1) (y p.2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ × ℕ => C') atTop (𝓝 C')).mul hDist)
  have hCauchy : CauchySeq z := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hUpper
    rw [dist_eq_norm, dist_eq_norm, ← hT p.1, ← hT p.2, ← map_sub]
    exact hC' _ ((T.kerᗮ).sub_mem (hz p.1) (hz p.2))
  obtain ⟨z₀, hz₀⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hTz : Tendsto (fun n => T (z n)) atTop (𝓝 (T z₀)) :=
    (T.continuous.tendsto z₀).comp hz₀
  have hFn : (fun n => T (z n)) = y := funext hT
  have hTz₀ : Tendsto y atTop (𝓝 (T z₀)) := hFn ▸ hTz
  exact ⟨z₀, tendsto_nhds_unique hTz₀ hy₀⟩

end Hilbert

run_cmd recordBoundary "ORTHOGONAL_PREIMAGE_AND_CLOSED_RANGE_READY"

theorem finite_kernel_closed_range_of_compact_embedding :
  ∀ (E : Type u) (F : Type v) (H : Type w)
        [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        [NormedAddCommGroup F] [NormedSpace ℂ F]
        [NormedAddCommGroup H] [NormedSpace ℂ H]
        (i : E →L[ℂ] F) (T : E →L[ℂ] H) (C : ℝ), 0 < C →
        (∀ x : E, ‖x‖ ≤ C * (‖i x‖ + ‖T x‖)) →
        (∀ x : ℕ → E, (∀ n, ‖x n‖ ≤ 1) →
          ∃ (y : F) (φ : ℕ → ℕ), StrictMono φ ∧
            Tendsto (fun n => i (x (φ n))) atTop (𝓝 y)) →
        FiniteDimensional ℂ T.ker ∧ IsClosed (T.range : Set H) ∧
        ∃ C' : ℝ, 0 < C' ∧
          (∀ x : E, x ∈ T.kerᗮ → ‖x‖ ≤ C' * ‖T x‖) ∧
          (∀ y : H, y ∈ T.range →
            ∃! x : E, x ∈ T.kerᗮ ∧ T x = y) := by
  intro E F H _ _ _ _ _ _ _ i T C _ hest hseq
  obtain ⟨C', hC', hcoercive⟩ := orthogonal_coercivity i T C hest hseq
  exact ⟨kernel_finite i T C hest hseq, closed_range_of_orthogonal_coercivity T C' hcoercive,
    C', hC', hcoercive, fun y hy => orthogonal_preimage T hy⟩

run_cmd recordBoundary "EXACT_WHOLE_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.ComplexCompactEmbeddingClosedRange
