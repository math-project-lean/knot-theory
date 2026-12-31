import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Data.Set.Countable

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.FinitePositiveSquareResolventLevels

universe u

open Set
open Filter
open LinearMap
open Module
open Complex
open scoped Topology
open scoped InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem finite_levels {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : H →L[ℂ] H) (hSym : K.IsSymmetric) (hCompact : IsCompactOperator K)
    (ε : ℝ) (hε : 0 < ε) :
    Set.Finite {t : ℝ | ε ≤ t ∧ Module.End.HasEigenvalue K.toLinearMap (t : ℂ)} := by
  classical
  let S : Set ℝ := {t : ℝ | ε ≤ t ∧ Module.End.HasEigenvalue K.toLinearMap (t : ℂ)}
  change S.Finite
  by_contra hInf
  let e : ℕ ↪ S := Set.Infinite.natEmbedding S hInf
  let t := fun n : ℕ => (e n : ℝ)
  have ht : Function.Injective t := fun _ _ h => e.injective (Subtype.ext h)
  have hLevel (n : ℕ) : ε ≤ t n ∧ Module.End.HasEigenvalue K.toLinearMap (t n : ℂ) :=
    (e n).property
  have hEach (n : ℕ) : ∃ w : H, Module.End.HasEigenvector K.toLinearMap (t n : ℂ) w :=
    (hLevel n).2.exists_hasEigenvector
  choose w hw using hEach
  let v := fun n : ℕ => ((‖w n‖ : ℂ)⁻¹) • w n
  have hvEigen (n : ℕ) : v n ∈ Module.End.eigenspace K.toLinearMap (t n : ℂ) :=
    (Module.End.eigenspace K.toLinearMap (t n : ℂ)).smul_mem _ (hw n).1
  have hvNorm (n : ℕ) : ‖v n‖ = 1 := by
    have hNonzero : ‖w n‖ ≠ 0 := (norm_pos_iff.mpr (hw n).2).ne'
    rw [show v n = ((‖w n‖ : ℂ)⁻¹) • w n from rfl, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (w n))]
    exact inv_mul_cancel₀ hNonzero
  let F := fun n : ℕ => K (v n)
  have hFValue (n : ℕ) : F n = (t n : ℂ) • v n := Module.End.mem_eigenspace_iff.mp (hvEigen n)
  have hFNorm (n : ℕ) : ‖F n‖ = t n := by
    rw [hFValue n, norm_smul, hvNorm n, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hε.le.trans (hLevel n).1)]
  have hFEigen (n : ℕ) : F n ∈ Module.End.eigenspace K.toLinearMap (t n : ℂ) := by
    rw [hFValue n]
    exact (Module.End.eigenspace K.toLinearMap (t n : ℂ)).smul_mem _ (hvEigen n)
  have hSeparated (m n : ℕ) (hmn : m ≠ n) : ε ≤ dist (F m) (F n) := by
    have hDistinct : (t m : ℂ) ≠ (t n : ℂ) :=
      fun h => hmn (ht (Complex.ofReal_injective h))
    have hOrth : inner ℂ (F m) (F n) = 0 :=
      hSym.orthogonalFamily_eigenspaces hDistinct ⟨F m, hFEigen m⟩ ⟨F n, hFEigen n⟩
    rw [dist_eq_norm]
    apply (sq_le_sq₀ hε.le (norm_nonneg _)).1
    rw [@norm_sub_sq ℂ, hOrth]
    simp only [map_zero, mul_zero, sub_zero]
    calc
      _ ≤ ‖F m‖ ^ 2 := pow_le_pow_left₀ hε.le (by rw [hFNorm m]; exact (hLevel m).1) 2
      _ ≤ _ := le_add_of_nonneg_right (sq_nonneg _)
  have hUnit (n : ℕ) : v n ∈ Metric.closedBall (0 : H) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hvNorm n]
  have hKCompact : IsCompact (closure (K '' Metric.closedBall (0 : H) 1)) :=
    IsCompactOperator.isCompact_closure_image_closedBall (f := K.toLinearMap) hCompact 1
  have hMem (n : ℕ) : F n ∈ closure (K '' Metric.closedBall (0 : H) 1) :=
    subset_closure ⟨v n, hUnit n, rfl⟩
  obtain ⟨p, _, s, hs, hConv⟩ := hKCompact.isSeqCompact hMem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hConv.cauchySeq ε hε
  exact (not_lt_of_ge (hSeparated (s N) (s (N + 1)) (hs (Nat.lt_succ_self N)).ne))
    (hN N le_rfl (N + 1) (Nat.le_succ N))

run_cmd Lean.logInfo "B463_ACTUAL_POSITIVE_EIGENLEVELS_FINITE"

theorem original_compact_square_resolvent_positive_eigenlevels_finite_and_countable :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (K : H →L[ℂ] H),
      K.IsSymmetric → IsCompactOperator K →
      let T := fun t : ℝ => Module.End.HasEigenvalue K.toLinearMap (t : ℂ);
      (∀ ε : ℝ, 0 < ε → Set.Finite {t : ℝ | ε ≤ t ∧ T t}) ∧
      Set.Countable {t : ℝ | 0 < t ∧ T t} := by
  intro H _ _ _ K hSym hCompact
  dsimp only
  let T := fun t : ℝ => Module.End.HasEigenvalue K.toLinearMap (t : ℂ)
  have hAbove (ε : ℝ) (hε : 0 < ε) : Set.Finite {t : ℝ | ε ≤ t ∧ T t} :=
    finite_levels K hSym hCompact ε hε
  refine ⟨hAbove, ?_⟩
  let S := fun n : ℕ => {t : ℝ | 1 / ((n : ℝ) + 1) ≤ t ∧ T t}
  have hCount : Set.Countable (⋃ n, S n) :=
    Set.countable_iUnion fun n => (hAbove _ (by positivity)).countable
  apply hCount.mono
  intro t ht
  change 0 < t ∧ T t at ht
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht.1
  exact mem_iUnion.2 ⟨n, hn.le, ht.2⟩

end KnotHolonomy.ProofExecution20261113.FinitePositiveSquareResolventLevels

run_cmd Lean.logInfo "B463_SOURCE_EOF"
