import KnotHolonomy.Dots.Development.FixedConeBridge.NativeAngularEnergyRows

/-!
# Finite fiber algebra used in the actual native second-order calculation

This file proves algebra in the unchanged physical Hilbert fiber. The displayed
second jets are ordinary vectors. Their three relations must be supplied by
actual native curvature and differential lemmas before this algebra is applied
to a field; this file alone is not a native energy estimate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped InnerProductSpace

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open SingularAnalysis.SU2HilbertTrace SingularAnalysis.SU2OneForm

/-- The exact signed first-order polar fiber expression, retaining the form rotation. -/
def nativeCliffordPolarValue (rho : ℝ) (f : RealForm) (v : Fin 3 → RealForm) : RealForm :=
  nativeCliffordAxis 0 (v 0) + nativeCliffordAxis 1 (v 1) +
    nativeCliffordAxis 2 (v 2 + rho • nativeAngularRotation f)

/-- Finite algebra for the genuine native second jets. This calculation displays
exactly which actual commutator supplier must be used by a differential consumer. -/
theorem nativeCliffordPolar_second_jet (rho : ℝ) (f : RealForm) (v : Fin 3 → RealForm)
    (t : Fin 3 → Fin 3 → RealForm)
    (h01 : t 0 1 = t 1 0) (h02 : t 0 2 = t 2 0)
    (h12 : t 1 2 - t 2 1 = -rho • v 2) :
    nativeCliffordAxis 0
        (nativeCliffordAxis 0 (t 0 0) + nativeCliffordAxis 1 (t 0 1) +
          nativeCliffordAxis 2 (t 0 2 + rho • nativeAngularRotation (v 0))) +
      nativeCliffordAxis 1
        (nativeCliffordAxis 0 (t 1 0) + nativeCliffordAxis 1 (t 1 1) +
          nativeCliffordAxis 2 (t 1 2 + rho • nativeAngularRotation (v 1) - rho^2 • nativeAngularRotation f)) +
      nativeCliffordAxis 2
        (nativeCliffordAxis 0 (t 2 0) + nativeCliffordAxis 1 (t 2 1) +
          nativeCliffordAxis 2 (t 2 2 + rho • nativeAngularRotation (v 2)) +
          rho • nativeAngularRotation (nativeCliffordPolarValue rho f v)) =
      -t 0 0 - t 1 1 - t 2 2 - rho • v 1 -
        (2 * rho) • nativeAngularRotation (v 2) - rho^2 • nativeAngularRotation (nativeAngularRotation f) := by
  rw [h01, h02, sub_eq_iff_eq_add.mp h12]
  ext j
  fin_cases j <;>
    simp [nativeCliffordPolarValue, nativeCliffordAxis, SingularAnalysis.SpatialHessian.cliffordVector,
      nativeAngularRotationVector, smul_add, smul_sub, smul_smul] <;> module

/-- The additional polar rotation terms are exactly the difference between the
actual angular covariant square and the scalar angular derivative square. -/
theorem nativeAngularRotation_energy_correction (rho : ℝ) (f v : RealForm) :
    ⟪f, -(2 * rho) • nativeAngularRotation v -
      rho^2 • nativeAngularRotation (nativeAngularRotation f)⟫_ℝ =
      ‖v + rho • nativeAngularRotation f‖^2 - ‖v‖^2 := by
  have h1 : ⟪f, nativeAngularRotation v⟫_ℝ = -⟪v, nativeAngularRotation f⟫_ℝ := by
    have h := nativeAngularRotation_skew f v
    have hc := real_inner_comm (nativeAngularRotation f) v
    linarith
  have h2 : ⟪f, nativeAngularRotation (nativeAngularRotation f)⟫_ℝ =
      -‖nativeAngularRotation f‖^2 := by
    have h := nativeAngularRotation_skew f (nativeAngularRotation f)
    rw [real_inner_self_eq_norm_sq] at h
    linarith
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, h1, h2,
    norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs]
  rw [mul_pow, sq_abs]
  ring

end KnotHolonomy.Dots.Development.FixedConeBridge
