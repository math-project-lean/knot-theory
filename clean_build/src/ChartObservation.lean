import FastBound
import LocalPair
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Knot036.Chart
abbrev Reading := (Plane → Fibre) → Plane → Fibre

structure Observation {σ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Set Plane) (u : σ → H) (S : LocalL2 →L[ℝ] H)
    (r : σ → Plane → Fibre) (D : Reading) : Prop where
  opened : IsOpen U
  norm : ‖S‖ ≤ 1
  smooth : ∀ x, ContDiffOn ℝ ∞ (r x) U
  test : ∀ (x : σ) f, TestIn U f →
    inner ℝ (u x) (S (bin f)) = ∫ z in U, inner ℝ (r x z) (f z)
  realize : ∀ f, TestIn U f → ∃ x, u x = S (bin f) ∧ EqOn (r x) (D f) U
  uniform : ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : Plane → Fibre) (L : ℝ), 0 ≤ L → (∀ z, ‖f z‖ ≤ L) →
      ∀ z ∈ K, ‖D f z‖ ≤ C * L

variable {G : Type*} [Fintype G] (c : ℝ) (d : G → Plane → Plane)
  (W : G → Plane → Fibre →L[ℝ] Fibre)

def blend : Reading := fun f z => c • ∑ k : G, W k z (f (d k z))

theorem blend_bound {U : Set Plane} (hw : ∀ k, ContinuousOn (W k) U)
    (K : Set Plane) (hc : IsCompact K) (hu : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Plane → Fibre) (L : ℝ), 0 ≤ L → (∀ z, ‖f z‖ ≤ L) →
      ∀ z ∈ K, ‖blend c d W f z‖ ≤ C * L := by
  choose b hb using fun k => hc.exists_bound_of_continuousOn ((hw k).mono hu)
  refine ⟨‖c‖ * ∑ k, |b k|, by positivity,?_⟩
  intro f L hL h z hz
  rw [blend, norm_smul, mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg c)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  exact ((W k z).le_opNorm _).trans
    (mul_le_mul ((hb k z hz).trans (le_abs_self _)) (h _) (norm_nonneg _) (abs_nonneg _))

#print axioms Observation
#print axioms blend
#print axioms blend_bound
end Knot036.Chart
end
