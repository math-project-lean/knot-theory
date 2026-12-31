import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeHodgeTwo

noncomputable section
open Set Function
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 400000

namespace Pro002V004.OriginalSignedEndCoefficientAlgebra

open KnotHolonomy.Dots.Development

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- This acts only on the temporal coefficient of the original four-tuple.
It does not change the native tensor or any global source/target embedding. -/
def temporalSignedRead (σ : ℝ) (v : PiLp 2 (fun _ : Fin 4 => E)) :
    PiLp 2 (fun _ : Fin 4 => E) :=
  WithLp.toLp 2 (Fin.cases (σ • v 0) (fun i : Fin 3 => v i.succ))

@[simp] theorem temporalSignedRead_zero (σ : ℝ) (v : PiLp 2 (fun _ : Fin 4 => E)) :
    temporalSignedRead σ v 0 = σ • v 0 := rfl

@[simp] theorem temporalSignedRead_succ (σ : ℝ) (v : PiLp 2 (fun _ : Fin 4 => E))
    (i : Fin 3) : temporalSignedRead σ v i.succ = v i.succ := rfl

def temporalSignedLinear (σ : ℝ) :
    PiLp 2 (fun _ : Fin 4 => E) →ₗ[ℝ] PiLp 2 (fun _ : Fin 4 => E) where
  toFun := temporalSignedRead σ
  map_add' u v := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun _ => rfl) i
    simp [smul_add]
  map_smul' c v := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun _ => rfl) i
    simp [smul_smul,mul_comm]

theorem temporalSignedRead_involution (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (v : PiLp 2 (fun _ : Fin 4 => E)) :
    temporalSignedRead σ (temporalSignedRead σ v) = v := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun _ => rfl) i
  rcases hσ with rfl | rfl <;> simp

theorem temporalSignedRead_norm (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (v : PiLp 2 (fun _ : Fin 4 => E)) : ‖temporalSignedRead σ v‖ = ‖v‖ := by
  have hSlot (i : Fin 4) : ‖temporalSignedRead σ v i‖ = ‖v i‖ := by
    refine Fin.cases ?_ (fun _ => rfl) i
    rcases hσ with rfl | rfl <;> simp
  have hSq : ‖temporalSignedRead σ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    simp only [hSlot]
  nlinarith [norm_nonneg (temporalSignedRead σ v),norm_nonneg v]

/-- The signed temporal coordinate and its inverse preserve exactly the
original four-coefficient Hilbert norm for either permitted time sign. -/
def temporalSignedIsometry (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    PiLp 2 (fun _ : Fin 4 => E) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin 4 => E) where
  toLinearEquiv :=
    { toLinearMap := temporalSignedLinear σ
      invFun := temporalSignedRead σ
      left_inv := temporalSignedRead_involution σ hσ
      right_inv := temporalSignedRead_involution σ hσ }
  norm_map' := temporalSignedRead_norm σ hσ

/-- The finite row identity required by the signed cylinder coordinates.
It uses the original cyclic boundary-Hodge indices. The separate geometric
step identifying the original four-dimensional Hodge row with this formula
is deliberately not assumed by this algebraic statement. -/
theorem same_signed_temporal_and_boundary_rows_have_the_exact_four_dimensional_matrix
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (J : Fin 4 → Fin 4 → E) :
    let dt : PiLp 2 (fun _ : Fin 4 => E) := WithLp.toLp 2 (fun i => J 0 i)
    let boundary : PiLp 2 (fun _ : Fin 4 => E) :=
      WithLp.toLp 2 (Fin.cases (∑ i : Fin 3, J i.succ i.succ)
        (fun i : Fin 3 =>
          -(σ • J i.succ 0) +
          (J (SphereIntegration.coneHodgeFirst i).succ (SphereIntegration.coneHodgeSecond i).succ -
            J (SphereIntegration.coneHodgeSecond i).succ (SphereIntegration.coneHodgeFirst i).succ)))
    σ • temporalSignedRead σ dt + boundary =
      WithLp.toLp 2 (Fin.cases (∑ i : Fin 4, J i i)
        (fun i : Fin 3 =>
          σ • (J 0 i.succ - J i.succ 0) +
          (J (SphereIntegration.coneHodgeFirst i).succ (SphereIntegration.coneHodgeSecond i).succ -
            J (SphereIntegration.coneHodgeSecond i).succ (SphereIntegration.coneHodgeFirst i).succ))) := by
  intro dt boundary
  have hSq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change σ • (σ • J 0 0) + (∑ j : Fin 3, J j.succ j.succ) = ∑ j : Fin 4, J j j
    rw [smul_smul,hSq,one_smul]
    exact (Fin.sum_univ_succ (fun j : Fin 4 => J j j)).symm
  · change σ • J 0 j.succ + (-(σ • J j.succ 0) + _) = σ • (J 0 j.succ - J j.succ 0) + _
    rw [smul_sub]
    abel

/-- The contract drift uses the same source four-tuple: the shift
`-sigma*delta` gives exactly the conjugated physical scalar drift and the
three time-spatial drifts, after the retained temporal sign. -/
theorem same_signed_cylinder_shift_has_the_exact_original_weight_drift
    (σ δ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (a : PiLp 2 (fun _ : Fin 4 => E)) (J : Fin 4 → Fin 4 → E) :
    let dt : PiLp 2 (fun _ : Fin 4 => E) := WithLp.toLp 2 (fun i => J 0 i)
    let boundary : PiLp 2 (fun _ : Fin 4 => E) :=
      WithLp.toLp 2 (Fin.cases (∑ i : Fin 3, J i.succ i.succ)
        (fun i : Fin 3 =>
          -(σ • J i.succ 0) +
          (J (SphereIntegration.coneHodgeFirst i).succ (SphereIntegration.coneHodgeSecond i).succ -
            J (SphereIntegration.coneHodgeSecond i).succ (SphereIntegration.coneHodgeFirst i).succ)))
    σ • temporalSignedRead σ dt + boundary + (-σ*δ) • temporalSignedRead σ a =
      WithLp.toLp 2 (Fin.cases ((∑ i : Fin 4, J i i) - δ • a 0)
        (fun i : Fin 3 =>
          σ • (J 0 i.succ - J i.succ 0 - δ • a i.succ) +
          (J (SphereIntegration.coneHodgeFirst i).succ (SphereIntegration.coneHodgeSecond i).succ -
            J (SphereIntegration.coneHodgeSecond i).succ (SphereIntegration.coneHodgeFirst i).succ))) := by
  intro dt boundary
  rw [same_signed_temporal_and_boundary_rows_have_the_exact_four_dimensional_matrix σ hσ J]
  have hScalar : (-σ*δ)*σ = -δ := by
    rcases hσ with rfl | rfl <;> ring
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (∑ i : Fin 4, J i i) + (-σ*δ) • (σ • a 0) =
      (∑ i : Fin 4, J i i) - δ • a 0
    rw [smul_smul,hScalar,neg_smul]
    exact (sub_eq_add_neg _ _).symm
  · change (σ • (J 0 j.succ - J j.succ 0) +
        (J (SphereIntegration.coneHodgeFirst j).succ (SphereIntegration.coneHodgeSecond j).succ -
          J (SphereIntegration.coneHodgeSecond j).succ (SphereIntegration.coneHodgeFirst j).succ)) +
        (-σ*δ) • a j.succ =
      σ • (J 0 j.succ - J j.succ 0 - δ • a j.succ) +
        (J (SphereIntegration.coneHodgeFirst j).succ (SphereIntegration.coneHodgeSecond j).succ -
          J (SphereIntegration.coneHodgeSecond j).succ (SphereIntegration.coneHodgeFirst j).succ)
    simp only [smul_sub,smul_smul]
    have hNeg : -σ*δ = -(σ*δ) := by ring
    rw [hNeg,neg_smul]
    abel

end Pro002V004.OriginalSignedEndCoefficientAlgebra
