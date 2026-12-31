import KnotHolonomy.ProofExecution20261113.FourTorusExactFourierModeProjection

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.FourTorusFourierTailFromActualDerivatives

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

private theorem outside_cube_coordinate (R : ℕ) (k : Fin 4 → ℤ)
    (hk : k ∉ Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(R : ℤ)) (R : ℤ))) :
    ∃ j : Fin 4, (R : ℝ) ≤ |(k j : ℝ)| := by
  classical
  by_contra h
  apply hk
  apply Fintype.mem_piFinset.2
  intro j
  have hj : |(k j : ℝ)| < (R : ℝ) := lt_of_not_ge fun hge => h ⟨j, hge⟩
  obtain ⟨hLower, hUpper⟩ := abs_le.mp hj.le
  apply Finset.mem_Icc.2
  constructor
  · exact_mod_cast hLower
  · exact_mod_cast hUpper

run_cmd Lean.logInfo "B470_CUBE_COMPLEMENT_COORDINATE"

theorem original_four_torus_actual_fourier_cutoff_l2_tail :
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
      let X := UnitAddTorus (Fin 4);
      let H := Lp ℂ 2 (volume : Measure X);
      let B : HilbertBasis (Fin 4 → ℤ) ℂ H := UnitAddTorus.mFourierBasis;
      ∀ R : ℕ, 0 < R →
        let M := Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(R : ℤ)) (R : ℤ));
        ∃ P : H →L[ℂ] H,
          (∀ f : H, P f = ∑ k ∈ M, UnitAddTorus.mFourierCoeff f k • B k) ∧
          (∀ (f : H) (k : Fin 4 → ℤ),
            UnitAddTorus.mFourierCoeff (P f) k =
              if k ∈ M then UnitAddTorus.mFourierCoeff f k else 0) ∧
          (∀ k ∈ M, P (B k) = B k) ∧
          P.comp P = P ∧
          FiniteDimensional ℂ P.range ∧ Module.finrank ℂ P.range ≤ (2 * R + 1) ^ 4 ∧
          ∀ (f : H) (g : Fin 4 → H),
            (∀ (j : Fin 4) (k : Fin 4 → ℤ),
              UnitAddTorus.mFourierCoeff (g j) k =
                (Complex.I * (k j : ℂ)) * UnitAddTorus.mFourierCoeff f k) →
            ‖f - P f‖ ^ 2 ≤ ((R : ℝ) ^ 2)⁻¹ * ∑ j : Fin 4, ‖g j‖ ^ 2 := by
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  intro R hR
  let X := UnitAddTorus (Fin 4)
  let H := Lp ℂ 2 (volume : Measure X)
  let B : HilbertBasis (Fin 4 → ℤ) ℂ H := UnitAddTorus.mFourierBasis
  let M := Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(R : ℤ)) (R : ℤ))
  classical
  obtain ⟨P, hAction, hCoeff, hFixed, hIdempotent, hFinite, hRank⟩ :=
    FourTorusExactFourierModeProjection.original_four_torus_exact_fourier_cube_projection R
  refine ⟨P, hAction, hCoeff, hFixed, hIdempotent, hFinite, hRank, ?_⟩
  intro f g hDerivative
  have hReadout (a : H) (k : Fin 4 → ℤ) :
      UnitAddTorus.mFourierCoeff a k = inner ℂ (B k) a :=
    (UnitAddTorus.mFourierBasis_repr a k).symm.trans (B.repr_apply_apply a k)
  have hSub (k : Fin 4 → ℤ) : UnitAddTorus.mFourierCoeff (f - P f) k =
      UnitAddTorus.mFourierCoeff f k - UnitAddTorus.mFourierCoeff (P f) k := by
    rw [hReadout (f - P f) k, hReadout f k, hReadout (P f) k]
    exact inner_sub_right (𝕜 := ℂ) (B k) f (P f)
  have hParseval (a : H) : HasSum (fun k : Fin 4 → ℤ => ‖UnitAddTorus.mFourierCoeff a k‖ ^ 2) (‖a‖ ^ 2) := by
    have hTwo : (2 : ℝ≥0∞).toReal = 2 := by simp
    have hPositive : 0 < (2 : ℝ≥0∞).toReal := hTwo.symm ▸ zero_lt_two
    have h := lp.hasSum_norm hPositive (B.repr a)
    rw [hTwo] at h
    simp only [Real.rpow_two, B.repr.norm_map] at h
    exact HasSum.congr_fun (g := fun k => ‖UnitAddTorus.mFourierCoeff a k‖ ^ 2) h
      (fun k => congrArg (fun z : ℂ => ‖z‖ ^ 2) (UnitAddTorus.mFourierBasis_repr a k).symm)
  have hPointwise (k : Fin 4 → ℤ) : (R : ℝ) ^ 2 * ‖UnitAddTorus.mFourierCoeff (f - P f) k‖ ^ 2 ≤
      ∑ j : Fin 4, ‖UnitAddTorus.mFourierCoeff (g j) k‖ ^ 2 := by
    by_cases hk : k ∈ M
    · rw [hSub k, hCoeff f k, ite_eq_left hk, sub_self, norm_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      exact Finset.sum_nonneg fun j _ => sq_nonneg _
    · obtain ⟨j, hj⟩ := outside_cube_coordinate R k hk
      rw [hSub k, hCoeff f k, ite_eq_right hk, sub_zero]
      calc
        _ ≤ |(k j : ℝ)| ^ 2 * ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg R) hj 2) (sq_nonneg _)
        _ = ‖UnitAddTorus.mFourierCoeff (g j) k‖ ^ 2 := by
          rw [hDerivative j k]
          simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow]
        _ ≤ _ := Finset.single_le_sum
          (fun l _ => sq_nonneg ‖UnitAddTorus.mFourierCoeff (g l) k‖) (Finset.mem_univ j)
  have hSumDerivatives : HasSum
      (fun k : Fin 4 → ℤ => ∑ j : Fin 4, ‖UnitAddTorus.mFourierCoeff (g j) k‖ ^ 2)
      (∑ j : Fin 4, ‖g j‖ ^ 2) :=
    hasSum_sum (fun j _ => hParseval (g j))
  have hWeighted : (R : ℝ) ^ 2 * ‖f - P f‖ ^ 2 ≤ ∑ j : Fin 4, ‖g j‖ ^ 2 :=
    hasSum_le hPointwise ((hParseval (f - P f)).mul_left ((R : ℝ) ^ 2)) hSumDerivatives
  have hRReal : 0 < (R : ℝ) := by exact_mod_cast hR
  have hSqPositive : 0 < (R : ℝ) ^ 2 := pow_pos hRReal 2
  calc
    ‖f - P f‖ ^ 2 = ((R : ℝ) ^ 2)⁻¹ * ((R : ℝ) ^ 2 * ‖f - P f‖ ^ 2) := by
      rw [← mul_assoc, inv_mul_cancel₀ hSqPositive.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hWeighted (inv_nonneg.mpr hSqPositive.le)

end KnotHolonomy.ProofExecution20261113.FourTorusFourierTailFromActualDerivatives

run_cmd Lean.logInfo "B470_SOURCE_EOF"
