import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic

/-! Smooth square normalization of the actual finite scalar partition.
The extra square makes the denominator positive everywhere, including
outside the region on which the original partition sums to one. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 900000
open Set Function
open scoped Topology BigOperators ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
universe u v
variable {ι : Type u} [Fintype ι] {X : Type v}

def squareDenominator (rho : ι → X → ℝ) (x : X) : ℝ :=
  (∑ a, rho a x ^ 2) + (1 - ∑ a, rho a x)^2

theorem squareDenominator_pos (rho : ι → X → ℝ) (x : X) :
    0 < squareDenominator rho x := by
  classical
  by_cases hzero : ∀ a, rho a x = 0
  · simp [squareDenominator, hzero]
  · obtain ⟨a,ha⟩ := not_forall.mp hzero
    have hpos : 0 < rho a x ^ 2 := sq_pos_of_ne_zero ha
    have hsum : rho a x ^ 2 ≤ ∑ b, rho b x ^ 2 :=
      Finset.single_le_sum (fun b _ => sq_nonneg (rho b x)) (Finset.mem_univ a)
    exact hpos.trans_le (hsum.trans (le_add_of_nonneg_right (sq_nonneg _)))

def squareNormalize (rho : ι → X → ℝ) (a : ι) (x : X) : ℝ :=
  rho a x / Real.sqrt (squareDenominator rho x)

theorem squareNormalize_zero (rho : ι → X → ℝ) (a : ι) (x : X)
    (h : rho a x = 0) : squareNormalize rho a x = 0 := by
  simp [squareNormalize, h]

theorem squareNormalize_support (rho : ι → X → ℝ) (a : ι) :
    support (squareNormalize rho a) ⊆ support (rho a) := by
  intro x hx
  change squareNormalize rho a x ≠ 0 at hx
  change rho a x ≠ 0
  intro hzero
  exact hx (squareNormalize_zero rho a x hzero)

theorem squareNormalize_tsupport [TopologicalSpace X] (rho : ι → X → ℝ) (a : ι) :
    tsupport (squareNormalize rho a) ⊆ tsupport (rho a) :=
  closure_mono (squareNormalize_support rho a)

theorem squareNormalize_square_sum (rho : ι → X → ℝ) (x : X)
    (hone : ∑ a, rho a x = 1) :
    ∑ a, squareNormalize rho a x ^ 2 = 1 := by
  have hd : squareDenominator rho x = ∑ a, rho a x ^ 2 := by
    simp [squareDenominator, hone]
  calc
    ∑ a, squareNormalize rho a x ^ 2 =
        (∑ a, rho a x ^ 2) / (Real.sqrt (squareDenominator rho x))^2 := by
      simp only [squareNormalize, div_pow, Finset.sum_div]
    _ = squareDenominator rho x / squareDenominator rho x := by
      rw [Real.sq_sqrt (squareDenominator_pos rho x).le, hd]
    _ = 1 := div_self (squareDenominator_pos rho x).ne'

theorem squareNormalize_invariant (rho : ι → X → ℝ) (g : X → X)
    (x : X) (hg : ∀ a, rho a (g x) = rho a x) (a : ι) :
    squareNormalize rho a (g x) = squareNormalize rho a x := by
  simp only [squareNormalize, squareDenominator, hg]

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (rho : ι → E → ℝ) {U : Set E}

theorem squareDenominator_smooth
    (hrho : ∀ a, ContDiffOn ℝ ∞ (rho a) U) :
    ContDiffOn ℝ ∞ (squareDenominator rho) U := by
  apply ContDiffOn.add
  · exact ContDiffOn.sum (fun a _ => (hrho a).pow 2)
  · exact (contDiffOn_const.sub (ContDiffOn.sum (fun a _ => hrho a))).pow 2

theorem squareNormalize_smooth
    (hrho : ∀ a, ContDiffOn ℝ ∞ (rho a) U) (a : ι) :
    ContDiffOn ℝ ∞ (squareNormalize rho a) U := by
  exact (hrho a).div
    ((squareDenominator_smooth rho hrho).sqrt (fun x _ => (squareDenominator_pos rho x).ne'))
    (fun x _ => (Real.sqrt_pos.mpr (squareDenominator_pos rho x)).ne')

end Smooth

section Reconstruction
variable {F V G : Type*} [AddCommMonoid F] [Module ℝ F]
  [AddCommMonoid V] [Module ℝ V] [AddCommMonoid G] [Module ℝ G]

theorem normalized_square_smul_reconstruction (rho : ι → X → ℝ)
    (f : X → F) (K : Set X) (hK : support f ⊆ K)
    (hone : ∀ x ∈ K, ∑ a, rho a x = 1) (x : X) :
    ∑ a, squareNormalize rho a x ^ 2 • f x = f x := by
  by_cases hzero : f x = 0
  · simp [hzero]
  · rw [← Finset.sum_smul, squareNormalize_square_sum rho x (hone x (hK hzero)), one_smul]

/-- Injective evaluation proves reconstruction in the original test
carrier itself. It does not identify a distribution with a Riesz vector. -/
theorem normalized_test_reconstruction (rho : ι → X → ℝ)
    (evaluation : V →ₗ[ℝ] (X → F)) (hinj : Function.Injective evaluation)
    (cut : ι → V →ₗ[ℝ] V)
    (hcut : ∀ a v x, evaluation (cut a v) x = squareNormalize rho a x • evaluation v x)
    (v : V) (K : Set X) (hK : support (evaluation v) ⊆ K)
    (hone : ∀ x ∈ K, ∑ a, rho a x = 1) :
    ∑ a, cut a (cut a v) = v := by
  apply hinj
  ext x
  simp only [map_sum, Finset.sum_apply, hcut, smul_smul, ← pow_two]
  exact normalized_square_smul_reconstruction rho (evaluation v) K hK hone x

/-- The same finite square partition reconstructs every distribution on
the unchanged original test carrier by evaluation on those same tests. -/
theorem normalized_distribution_reconstruction (rho : ι → X → ℝ)
    (evaluation : V →ₗ[ℝ] (X → F)) (hinj : Function.Injective evaluation)
    (cut : ι → V →ₗ[ℝ] V)
    (hcut : ∀ a v x, evaluation (cut a v) x = squareNormalize rho a x • evaluation v x)
    (T : V →ₗ[ℝ] G) (v : V) (K : Set X)
    (hK : support (evaluation v) ⊆ K)
    (hone : ∀ x ∈ K, ∑ a, rho a x = 1) :
    ∑ a, T (cut a (cut a v)) = T v := by
  rw [← map_sum, normalized_test_reconstruction rho evaluation hinj cut hcut v K hK hone]

end Reconstruction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
