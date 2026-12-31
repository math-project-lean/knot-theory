import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Set.Card

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedTactic false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.SameDiracSquareActualFiniteSpectralBlocks

universe u v

open Set
open Submodule
open LinearMap
open scoped InnerProductSpace
open scoped NNReal
open scoped BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B534:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2f0ab4b70302_B534_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B534" then
    IO.FS.withFile "B534_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

theorem original_same_square_spectral_blocks_are_exactly_finite_basis_bands :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : Type v) (b : HilbertBasis I ℂ H) (ev : I → ℝ) (P : H →ₗ.[ℂ] H),
    (∀ x y : H, (x,y) ∈ P.graph ↔
      ∀ i : I, b.repr y i = (ev i : ℂ) ^ 2 * b.repr x i) →
    (∀ R : ℝ, 0 ≤ R → Set.Finite {i : I | |ev i| ≤ R}) →
    ∀ (s : ℝ), 0 ≤ s →
      ∃ W : Submodule ℂ H,
        (∀ x : H, x ∈ W ↔ (x,(s : ℂ) • x) ∈ P.graph) ∧
        FiniteDimensional ℂ W ∧
        W = Submodule.span ℂ (b '' {i : I | ev i ^ 2 = s}) ∧
        Module.finrank ℂ W = Set.ncard {i : I | ev i ^ 2 = s} := by
  classical
  intro H _ _ _ I b ev P hGraph hBands s hs
  let J : Set I := {i : I | ev i ^ 2 = s}
  have hJ : J.Finite := by
    refine (hBands (Real.sqrt s) (Real.sqrt_nonneg s)).subset ?_
    intro i hi
    have hSq : ev i ^ 2 = s := hi
    exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [sq_abs, hSq, Real.sq_sqrt hs])
  let intoGraph : H →ₗ[ℂ] H × H :=
    (LinearMap.id : H →ₗ[ℂ] H).prod ((s : ℂ) • (LinearMap.id : H →ₗ[ℂ] H))
  let W : Submodule ℂ H := P.graph.comap intoGraph
  have hW (x : H) : x ∈ W ↔ (x, (s : ℂ) • x) ∈ P.graph := Iff.rfl
  have hScalar (x : H) (i : I) : b.repr ((s : ℂ) • x) i = (s : ℂ) * b.repr x i := by
    rw [map_smul]
    rfl
  have hOutside (x : H) (hx : x ∈ W) (i : I) (hi : i ∉ J) : b.repr x i = 0 := by
    have hCoeff := ((hGraph x ((s : ℂ) • x)).mp ((hW x).mp hx)) i
    rw [hScalar] at hCoeff
    have hNe : (s : ℂ) - (ev i : ℂ) ^ 2 ≠ 0 := by
      apply sub_ne_zero.mpr
      intro hEq
      apply hi
      show ev i ^ 2 = s
      exact_mod_cast hEq.symm
    have hProduct : ((s : ℂ) - (ev i : ℂ) ^ 2) * b.repr x i = 0 := by
      rw [sub_mul, hCoeff, sub_self]
    exact (mul_eq_zero.mp hProduct).resolve_left hNe
  have hBasis (i : I) (hi : i ∈ J) : b i ∈ W := by
    apply (hW (b i)).mpr
    apply (hGraph _ _).mpr
    intro k
    rw [hScalar]
    by_cases hk : k = i
    · subst k
      have hSquare : (ev i : ℂ) ^ 2 = (s : ℂ) := by
        exact_mod_cast (show ev i ^ 2 = s from hi)
      rw [hSquare]
    · have hZero : b.repr (b i) k = 0 := by
        rw [b.repr_self i, lp.single_apply]
        simp [hk]
      rw [hZero, mul_zero, mul_zero]
  run_tac do
    liftM (recordBoundary "EXACT_BASIS_AND_OFF_BAND_COORDINATES")
  have hSpan : W = Submodule.span ℂ (b '' J) := by
    apply le_antisymm
    · intro x hx
      have hFiniteSum : HasSum (fun i : I => b.repr x i • b i)
          (∑ i ∈ hJ.toFinset, b.repr x i • b i) := by
        apply hasSum_sum_of_ne_finset_zero
        intro i hi
        rw [hOutside x hx i (fun hp => hi (hJ.mem_toFinset.mpr hp)), zero_smul]
      rw [← hFiniteSum.unique (b.hasSum_repr x)]
      exact Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ (subset_span
        ⟨i, hJ.mem_toFinset.mp hi, rfl⟩))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact hBasis i hi
  let : Fintype J := hJ.fintype
  have hIndependent : LinearIndependent ℂ (fun i : J => b i.1) :=
    b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  have hRange : Set.range (fun i : J => b i.1) = b '' J := by
    ext x
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.1, i.2, hi⟩
    · rintro ⟨i, hi, hEq⟩
      exact ⟨⟨i, hi⟩, hEq⟩
  refine ⟨W, hW, ?_, hSpan, ?_⟩
  · rw [hSpan]
    exact FiniteDimensional.span_of_finite ℂ (hJ.image b)
  · rw [hSpan, ← hRange, finrank_span_eq_card hIndependent, Set.fintypeCard_eq_ncard]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SameDiracSquareActualFiniteSpectralBlocks
