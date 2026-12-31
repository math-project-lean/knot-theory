import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.FourTorusExactFourierModeProjection

open Set
open LinearMap
open Module
open Submodule
open Complex
open MeasureTheory
open UnitAddTorus
open scoped BigOperators
open scoped ENNReal
open scoped Topology
open scoped InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1100000

private theorem four_cube_card (R : ℕ) :
    (Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(R : ℤ)) (R : ℤ))).card = (2 * R + 1) ^ 4 := by
  have hIcc : (Finset.Icc (-(R : ℤ)) (R : ℤ)).card = 2 * R + 1 := by
    rw [Int.card_Icc]
    have hInt : (R : ℤ) + 1 - -(R : ℤ) = ((2 * R + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hInt, Int.toNat_natCast]
  rw [Fintype.card_piFinset_const, hIcc]

run_cmd Lean.logInfo "B468_ACTUAL_FOURIER_CUBE_CARDINALITY"

theorem original_four_torus_exact_fourier_cube_projection :
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
      let X := UnitAddTorus (Fin 4);
      let H := Lp ℂ 2 (volume : Measure X);
      let B : HilbertBasis (Fin 4 → ℤ) ℂ H := UnitAddTorus.mFourierBasis;
      ∀ R : ℕ,
        let M := Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(R : ℤ)) (R : ℤ));
        ∃ P : H →L[ℂ] H,
          (∀ f : H, P f = ∑ k ∈ M, UnitAddTorus.mFourierCoeff f k • B k) ∧
          (∀ (f : H) (k : Fin 4 → ℤ),
            UnitAddTorus.mFourierCoeff (P f) k =
              if k ∈ M then UnitAddTorus.mFourierCoeff f k else 0) ∧
          (∀ k ∈ M, P (B k) = B k) ∧
          P.comp P = P ∧
          FiniteDimensional ℂ P.range ∧ Module.finrank ℂ P.range ≤ (2 * R + 1) ^ 4 := by
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  intro R
  let X := UnitAddTorus (Fin 4)
  let H := Lp ℂ 2 (volume : Measure X)
  let B : HilbertBasis (Fin 4 → ℤ) ℂ H := UnitAddTorus.mFourierBasis
  let M := Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(R : ℤ)) (R : ℤ))
  classical
  let P : H →L[ℂ] H := ∑ k ∈ M, (innerSL ℂ (B k)).smulRight (B k)
  have hReadout (f : H) (k : Fin 4 → ℤ) :
      UnitAddTorus.mFourierCoeff f k = inner ℂ (B k) f :=
    (UnitAddTorus.mFourierBasis_repr f k).symm.trans (B.repr_apply_apply f k)
  have hInner (j k : Fin 4 → ℤ) : inner ℂ (B j) (B k) = if j = k then 1 else 0 :=
    orthonormal_iff_ite.mp B.orthonormal j k
  have hAction (f : H) : P f = ∑ k ∈ M, UnitAddTorus.mFourierCoeff f k • B k := by
    simp only [P, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hReadout]
  have hCoeff (f : H) (k : Fin 4 → ℤ) :
      UnitAddTorus.mFourierCoeff (P f) k = if k ∈ M then UnitAddTorus.mFourierCoeff f k else 0 := by
    rw [hReadout (P f) k, hAction f, inner_sum]
    simp only [inner_smul_right, hInner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  have hFixed (k : Fin 4 → ℤ) (hk : k ∈ M) : P (B k) = B k := by
    have hTerm (j : Fin 4 → ℤ) :
        UnitAddTorus.mFourierCoeff (B k) j • B j = if j = k then B j else 0 := by
      rw [hReadout, hInner]
      split_ifs
      · exact one_smul ℂ _
      · exact zero_smul ℂ _
    rw [hAction]
    simp only [hTerm, Finset.sum_ite_eq', ite_eq_left hk]
  have hIdempotent : P.comp P = P := by
    apply ContinuousLinearMap.ext
    intro f
    change P (P f) = P f
    calc
      _ = ∑ k ∈ M, UnitAddTorus.mFourierCoeff (P f) k • B k := hAction (P f)
      _ = ∑ k ∈ M, UnitAddTorus.mFourierCoeff f k • B k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hCoeff f k, ite_eq_left hk]
      _ = _ := (hAction f).symm
  let A : Finset H := M.image (fun k => B k)
  let S : Submodule ℂ H := Submodule.span ℂ (A : Set H)
  have hRange : P.range ≤ S := by
    intro y hy
    obtain ⟨f, rfl⟩ := hy
    change P f ∈ S
    rw [hAction]
    apply S.sum_mem
    intro k hk
    apply S.smul_mem
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem (fun k => B k) hk))
  have hFiniteSpan : FiniteDimensional ℂ S := by
    dsimp only [S]
    infer_instance
  have hFiniteRange : FiniteDimensional ℂ P.range := Submodule.finiteDimensional_of_le hRange
  have hRank : Module.finrank ℂ P.range ≤ (2 * R + 1) ^ 4 := by
    calc
      _ ≤ Module.finrank ℂ S := Submodule.finrank_mono hRange
      _ ≤ A.card := finrank_span_finset_le_card (R := ℂ) A
      _ ≤ M.card := Finset.card_image_le
      _ = _ := four_cube_card R
  exact ⟨P, hAction, hCoeff, hFixed, hIdempotent, hFiniteRange, hRank⟩

end KnotHolonomy.ProofExecution20261113.FourTorusExactFourierModeProjection

run_cmd Lean.logInfo "B468_SOURCE_EOF"
