import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic

/-! The genuine cyclic pairing of a one-form and an alternating two-form is
an alternating three-form. Its coefficient relative to a normalized volume
form is derived algebraically, not postulated as a wedge/Hodge identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Function
namespace KnotHolonomy.Dots.Development.ChernSimonsFunctional

variable {V C D : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D]

def cyclicPairing (P : C →ₗ[ℝ] D →ₗ[ℝ] ℝ) (a : V →ₗ[ℝ] C)
    (F : V →ₗ[ℝ] V →ₗ[ℝ] D) (v : Fin 3 → V) : ℝ :=
  P (a (v 0)) (F (v 1) (v 2)) + P (a (v 1)) (F (v 2) (v 0)) +
    P (a (v 2)) (F (v 0) (v 1))

def cyclicPairingMultilinear (P : C →ₗ[ℝ] D →ₗ[ℝ] ℝ) (a : V →ₗ[ℝ] C)
    (F : V →ₗ[ℝ] V →ₗ[ℝ] D) : MultilinearMap ℝ (fun _ : Fin 3 => V) ℝ :=
  MultilinearMap.mk' (cyclicPairing P a F)
    (by
      intro v i x y
      fin_cases i <;> simp [cyclicPairing, Function.update, map_add, LinearMap.add_apply] <;> ring)
    (by
      intro v i r x
      fin_cases i <;> simp [cyclicPairing, Function.update, map_smul,
        LinearMap.smul_apply, smul_eq_mul] <;> ring)

theorem alternating_bilinear_swap (F : V →ₗ[ℝ] V →ₗ[ℝ] D)
    (hF : ∀ u, F u u = 0) (u v : V) : F v u = -F u v := by
  have h := hF (u + v)
  simp only [map_add, LinearMap.add_apply, hF, zero_add, add_zero] at h
  exact eq_neg_iff_add_eq_zero.mpr (by simpa only [add_comm] using h)

theorem cyclicPairing_eq_zero_of_eq (P : C →ₗ[ℝ] D →ₗ[ℝ] ℝ) (a : V →ₗ[ℝ] C)
    (F : V →ₗ[ℝ] V →ₗ[ℝ] D) (hF : ∀ u, F u u = 0)
    (v : Fin 3 → V) (i j : Fin 3) (he : v i = v j) (hne : i ≠ j) :
    cyclicPairing P a F v = 0 := by
  have h01 (h : v 0 = v 1) : cyclicPairing P a F v = 0 := by
    simp only [cyclicPairing, h, hF, map_zero,
      alternating_bilinear_swap F hF (v 1) (v 2), map_neg]
    ring
  have h02 (h : v 0 = v 2) : cyclicPairing P a F v = 0 := by
    simp only [cyclicPairing, h, hF, map_zero,
      alternating_bilinear_swap F hF (v 1) (v 2), map_neg]
    ring
  have h12 (h : v 1 = v 2) : cyclicPairing P a F v = 0 := by
    simp only [cyclicPairing, h, hF, map_zero,
      alternating_bilinear_swap F hF (v 0) (v 2), map_neg]
    ring
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hne rfl).elim
    | exact h01 (show v (0 : Fin 3) = v 1 from he)
    | exact h01 (show v (0 : Fin 3) = v 1 from he.symm)
    | exact h02 (show v (0 : Fin 3) = v 2 from he)
    | exact h02 (show v (0 : Fin 3) = v 2 from he.symm)
    | exact h12 (show v (1 : Fin 3) = v 2 from he)
    | exact h12 (show v (1 : Fin 3) = v 2 from he.symm)

def cyclicPairingAlternating (P : C →ₗ[ℝ] D →ₗ[ℝ] ℝ) (a : V →ₗ[ℝ] C)
    (F : V →ₗ[ℝ] V →ₗ[ℝ] D) (hF : ∀ u, F u u = 0) : V [⋀^Fin 3]→ₗ[ℝ] ℝ where
  toMultilinearMap := cyclicPairingMultilinear P a F
  map_eq_zero_of_eq' := cyclicPairing_eq_zero_of_eq P a F hF

@[simp] theorem cyclicPairingAlternating_apply (P : C →ₗ[ℝ] D →ₗ[ℝ] ℝ) (a : V →ₗ[ℝ] C)
    (F : V →ₗ[ℝ] V →ₗ[ℝ] D) (hF : ∀ u, F u u = 0) (v : Fin 3 → V) :
    cyclicPairingAlternating P a F hF v = cyclicPairing P a F v := rfl

/-- A three-form is its value on a volume-one basis times the actual volume
form. The determinant comparison is the proved alternating-map theorem. -/
theorem alternating_eq_coefficient_volume (e : Module.Basis (Fin 3) ℝ V)
    (q vol : V [⋀^Fin 3]→ₗ[ℝ] ℝ) (hv : vol e = 1) (v : Fin 3 → V) :
    q v = q e * vol v := by
  have hvol : vol = e.det := by simpa only [hv, one_smul] using vol.eq_smul_basis_det e
  calc
    q v = q e * e.det v := congrArg (fun f : V [⋀^Fin 3]→ₗ[ℝ] ℝ => f v) (q.eq_smul_basis_det e)
    _ = q e * vol v := by rw [hvol]

end KnotHolonomy.Dots.Development.ChernSimonsFunctional
