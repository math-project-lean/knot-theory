import KnotHolonomy.Dots.Development.SingularAnalysis.ExtendedColorGauge
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverDeckGauge
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCartesianPhysicalNorm

/-! The full tensor-plus-color deck action on the unchanged physical 0+1 fiber. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open SU2HilbertTrace SU2OneForm CompatibleCover SphereIntegration
open KnotHolonomy.Analysis.SU2BoundaryPlane

/-- Gauge and longitude are fixed by the form-index rotation; the two Cartesian
normal covector components rotate by the actual unit complex number. -/
def normalFormRotation (c : Circle) (u : RealForm) : RealForm :=
  WithLp.toLp 2 ![u 0,u 1,(c : ℂ).re • u 2 - (c : ℂ).im • u 3,
    (c : ℂ).im • u 2 + (c : ℂ).re • u 3]

theorem normalFormRotation_add (c : Circle) (u v : RealForm) :
    normalFormRotation c (u+v) = normalFormRotation c u + normalFormRotation c v := by
  ext i
  fin_cases i <;> simp [normalFormRotation, smul_add] <;> module

theorem normalFormRotation_smul (c : Circle) (r : ℝ) (u : RealForm) :
    normalFormRotation c (r • u) = r • normalFormRotation c u := by
  ext i
  fin_cases i <;> simp [normalFormRotation, smul_add, smul_sub, smul_smul] <;> module

theorem normalFormRotation_one (u : RealForm) : normalFormRotation 1 u = u := by
  ext i
  fin_cases i <;> simp [normalFormRotation]

/-- Actual circle multiplication gives the full form-index group action. -/
theorem normalFormRotation_mul (c d : Circle) (u : RealForm) :
    normalFormRotation (c*d) u = normalFormRotation c (normalFormRotation d u) := by
  ext i
  fin_cases i <;>
    simp [normalFormRotation, Circle.coe_mul, Complex.mul_re, Complex.mul_im,
      smul_add, smul_sub, add_smul, sub_smul, smul_smul] <;> module

/-- True physical Hilbert norm preservation uses the actual two-dimensional rotation identity. -/
theorem normalFormRotation_norm (c : Circle) (u : RealForm) : ‖normalFormRotation c u‖ = ‖u‖ := by
  have hc : (c : ℂ).re^2 + (c : ℂ).im^2 = 1 := by
    have h : Complex.normSq (c : ℂ) = 1 := by simp
    simpa only [Complex.normSq_apply, ← pow_two] using h
  have hr := hilbertRotation_norm_sq (c : ℂ).re (c : ℂ).im hc (u 2) (u 3)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, normalFormRotation,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  linarith

/-- The actual form-index map is a real linear isometry equivalence with the inverse rotation. -/
def normalFormIsometry (c : Circle) : RealForm ≃ₗᵢ[ℝ] RealForm where
  toLinearEquiv := {
    toFun := normalFormRotation c
    invFun := normalFormRotation c⁻¹
    left_inv := fun u => by rw [← normalFormRotation_mul, inv_mul_cancel, normalFormRotation_one]
    right_inv := fun u => by rw [← normalFormRotation_mul, mul_inv_cancel, normalFormRotation_one]
    map_add' := normalFormRotation_add c
    map_smul' := normalFormRotation_smul c }
  norm_map' := normalFormRotation_norm c

/-- The genuine full-SU2 color action commutes with the real form-index rotation. -/
theorem extendedGauge_normalFormRotation (g : SU2) (c : Circle) (u : RealForm) :
    extendedGauge g (normalFormRotation c u) = normalFormRotation c (extendedGauge g u) := by
  ext i
  fin_cases i <;> simp [normalFormRotation, extendedGauge_apply]

/-- The complete actual deck action includes both form indices and full-SU2 color. -/
def extendedDeckAction (ell : ℕ) (c : Circle) : RealForm ≃ₗᵢ[ℝ] RealForm :=
  (normalFormIsometry c).trans (extendedGauge (deckGauge ell c))

@[simp] theorem extendedDeckAction_apply (ell : ℕ) (c : Circle) (u : RealForm) :
    extendedDeckAction ell c u = extendedGauge (deckGauge ell c) (normalFormRotation c u) := rfl

theorem extendedDeckAction_norm (ell : ℕ) (c : Circle) (u : RealForm) :
    ‖extendedDeckAction ell c u‖ = ‖u‖ := (extendedDeckAction ell c).norm_map u

theorem extendedDeckAction_one (ell : ℕ) (u : RealForm) : extendedDeckAction ell 1 u = u := by
  rw [extendedDeckAction_apply, deckGauge_one, normalFormRotation_one, extendedGauge_one]

/-- Exact full tensor/color group law, prior to any angular or trace completion. -/
theorem extendedDeckAction_mul (ell : ℕ) (c d : Circle) (u : RealForm) :
    extendedDeckAction ell (c*d) u = extendedDeckAction ell c (extendedDeckAction ell d u) := by
  simp only [extendedDeckAction_apply, deckGauge_mul, normalFormRotation_mul, extendedGauge_mul]
  rw [extendedGauge_normalFormRotation]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
