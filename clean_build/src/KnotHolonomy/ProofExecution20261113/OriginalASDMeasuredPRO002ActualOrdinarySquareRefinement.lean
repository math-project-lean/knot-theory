import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Set Function Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinarySquareRefinement

/-- Normalize the actual finite subordinate scalar family without choosing a
new cell. Multiplying by the given original cutoff preserves its exact square,
so these functions can replace that cutoff in the same finite square atlas. -/
theorem same_actual_finite_scalar_refinement_preserves_the_given_cutoff_square
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] :
    ∀ (q : ℕ) (rho : Fin q → P → ℝ),
      (∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (rho j) ∧
        HasCompactSupport (rho j) ∧ ∀ p, 0 ≤ rho j p) →
    let D := fun p : P => (∑ j : Fin q, (rho j p)^2) + (1-∑ j : Fin q, rho j p)^2;
    let lam := fun (j : Fin q) (p : P) => rho j p / Real.sqrt (D p);
      (∀ p, 0 < D p) ∧
      (∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (lam j) ∧
        HasCompactSupport (lam j) ∧ tsupport (lam j) ⊆ tsupport (rho j) ∧
        ∀ p, 0 ≤ lam j p ∧ lam j p ≤ 1) ∧
      ∀ (chi : P → ℝ), ContMDiff I 𝓘(ℝ,ℝ) ∞ chi →
        (∀ p, 0 ≤ chi p ∧ chi p ≤ 1) →
        (∀ p ∈ tsupport chi, ∑ j : Fin q, rho j p = 1) →
      let psi := fun (j : Fin q) (p : P) => chi p * lam j p;
        (∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (psi j) ∧
          HasCompactSupport (psi j) ∧ tsupport (psi j) ⊆ tsupport chi ∧
          tsupport (psi j) ⊆ tsupport (rho j) ∧
          ∀ p, 0 ≤ psi j p ∧ psi j p ≤ 1) ∧
        ∀ p : P, ∑ j : Fin q, (psi j p)^2 = (chi p)^2 := by
  classical
  intro q rho hRho D lam
  have hSquares (p : P) : 0 ≤ ∑ j : Fin q, (rho j p)^2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg (rho j p))
  have hD (p : P) : 0 < D p := by
    have hNonneg : 0 ≤ D p := add_nonneg (hSquares p) (sq_nonneg _)
    by_contra hn
    have hz : D p = 0 := le_antisymm (le_of_not_gt hn) hNonneg
    have hSqZero : ∑ j : Fin q, (rho j p)^2 = 0 := by
      have hLast := sq_nonneg (1-∑ j : Fin q, rho j p)
      change (∑ j : Fin q, (rho j p)^2) + (1-∑ j : Fin q, rho j p)^2 = 0 at hz
      linarith [hSquares p]
    have hEach (j : Fin q) : rho j p = 0 := by
      have hj : (rho j p)^2 ≤ ∑ k : Fin q, (rho k p)^2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (rho k p)) (Finset.mem_univ j)
      rw [hSqZero] at hj
      nlinarith [sq_nonneg (rho j p)]
    have hSumZero : ∑ j : Fin q, rho j p = 0 := by
      simp only [hEach, Finset.sum_const_zero]
    change (∑ j : Fin q, (rho j p)^2) + (1-∑ j : Fin q, rho j p)^2 = 0 at hz
    rw [hSqZero,hSumZero] at hz
    norm_num at hz
  have hSumSmooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun p => ∑ j : Fin q, rho j p) :=
    ContMDiff.sum (fun j _ => (hRho j).1)
  have hSqSmooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun p => ∑ j : Fin q, (rho j p)^2) :=
    ContMDiff.sum (fun j _ => ((hRho j).1).pow 2)
  have hDSmooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ D :=
    hSqSmooth.add ((contMDiff_const.sub hSumSmooth).pow 2)
  have hRootSmooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun p => Real.sqrt (D p)) := by
    intro p
    exact (Real.contDiffAt_sqrt (hD p).ne').comp_contMDiffAt (hDSmooth p)
  have hRootPos (p : P) : 0 < Real.sqrt (D p) := Real.sqrt_pos.mpr (hD p)
  have hLamSmooth (j : Fin q) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (lam j) :=
    (hRho j).1.div₀ hRootSmooth (fun p => (hRootPos p).ne')
  have hLamSupport (j : Fin q) : tsupport (lam j) ⊆ tsupport (rho j) := by
    dsimp only [lam]
    simp only [div_eq_mul_inv]
    exact tsupport_mul_subset_left
  have hLamCompact (j : Fin q) : HasCompactSupport (lam j) := by
    dsimp only [lam]
    simp only [div_eq_mul_inv]
    exact (hRho j).2.1.mul_right
  have hLamUnit (j : Fin q) (p : P) : 0 ≤ lam j p ∧ lam j p ≤ 1 := by
    refine ⟨div_nonneg ((hRho j).2.2 p) (hRootPos p).le, ?_⟩
    apply (div_le_iff₀ (hRootPos p)).mpr
    rw [one_mul]
    apply Real.le_sqrt_of_sq_le
    have hj : (rho j p)^2 ≤ ∑ k : Fin q, (rho k p)^2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (rho k p)) (Finset.mem_univ j)
    exact hj.trans (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨hD,fun j => ⟨hLamSmooth j,hLamCompact j,hLamSupport j,hLamUnit j⟩,?_⟩
  intro chi hChi hChiUnit hPart psi
  have hSquare (p : P) (hp : p ∈ tsupport chi) : ∑ j : Fin q, (lam j p)^2 = 1 := by
    have hDExact : D p = ∑ j : Fin q, (rho j p)^2 := by
      dsimp only [D]
      rw [hPart p hp]
      ring
    dsimp only [lam]
    simp only [div_pow,Real.sq_sqrt (hD p).le]
    rw [←Finset.sum_div,←hDExact,div_self (hD p).ne']
  constructor
  · intro j
    refine ⟨hChi.mul (hLamSmooth j),(hLamCompact j).mul_left,
      tsupport_mul_subset_left,tsupport_mul_subset_right.trans (hLamSupport j),?_⟩
    intro p
    refine ⟨mul_nonneg (hChiUnit p).1 (hLamUnit j p).1,?_⟩
    exact (mul_le_mul_of_nonneg_right (hChiUnit p).2 (hLamUnit j p).1).trans
      (by simpa only [one_mul] using (hLamUnit j p).2)
  · intro p
    by_cases hp : p ∈ tsupport chi
    · change ∑ j : Fin q, (chi p * lam j p)^2 = (chi p)^2
      simp only [mul_pow]
      rw [←Finset.mul_sum,hSquare p hp,mul_one]
    · have hz : chi p = 0 := image_eq_zero_of_notMem_tsupport hp
      simp only [psi,hz,zero_mul,zero_pow (by decide : (2 : ℕ) ≠ 0),Finset.sum_const_zero]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinarySquareRefinement
