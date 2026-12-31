import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalExceptionalNegativeNormal

/-! # Actual canonical blowdown Jacobians and physical radius factors

The chart convention stays base first, fiber second. Determinants are real
Jacobians of actual coordinate maps, with the fixed complexFour real coordinates.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def northCanonicalBlowdown (v : ℂ × ℂ) : ℂ × ℂ := (v.2, v.1 * v.2)
def southCanonicalBlowdown (v : ℂ × ℂ) : ℂ × ℂ := (v.1 * v.2, v.2)

theorem northCanonicalBlowdown_actual (v : ℂ × ℂ) :
    localBlowdown (northBlowupFrom v) = northCanonicalBlowdown v := by
  simp [localBlowdown, northBlowupFrom, northCanonicalBlowdown, mul_comm]

theorem southCanonicalBlowdown_actual (v : ℂ × ℂ) :
    localBlowdown (southBlowupFrom v) = southCanonicalBlowdown v := by
  rfl

def northCanonicalDifferential (v : ℂ × ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    (v.1 • ContinuousLinearMap.snd ℂ ℂ ℂ + v.2 • ContinuousLinearMap.fst ℂ ℂ ℂ)

def southCanonicalDifferential (v : ℂ × ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (v.1 • ContinuousLinearMap.snd ℂ ℂ ℂ + v.2 • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    (ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem northCanonicalBlowdown_hasFDerivAt (v : ℂ × ℂ) :
    HasFDerivAt northCanonicalBlowdown (northCanonicalDifferential v) v :=
  (hasFDerivAt_snd (𝕜 := ℂ)).prodMk ((hasFDerivAt_fst (𝕜 := ℂ)).mul (hasFDerivAt_snd (𝕜 := ℂ)))

theorem southCanonicalBlowdown_hasFDerivAt (v : ℂ × ℂ) :
    HasFDerivAt southCanonicalBlowdown (southCanonicalDifferential v) v :=
  ((hasFDerivAt_fst (𝕜 := ℂ)).mul (hasFDerivAt_snd (𝕜 := ℂ))).prodMk (hasFDerivAt_snd (𝕜 := ℂ))

theorem northCanonicalDifferential_det (v : ℂ × ℂ) :
    LinearMap.det (northCanonicalDifferential v).toLinearMap = -v.2 := by
  rw [complexPairLinearMap_det]
  simp [northCanonicalDifferential]

theorem southCanonicalDifferential_det (v : ℂ × ℂ) :
    LinearMap.det (southCanonicalDifferential v).toLinearMap = v.2 := by
  rw [complexPairLinearMap_det]
  simp [southCanonicalDifferential]

theorem northCanonicalBlowdown_real_jacobian (v : ℂ × ℂ) :
    LinearMap.det (fderiv ℝ northCanonicalBlowdown v).toLinearMap = Complex.normSq v.2 := by
  rw [real_jacobian_of_complex_derivative (northCanonicalBlowdown_hasFDerivAt v),
    northCanonicalDifferential_det, Complex.normSq_neg]

theorem southCanonicalBlowdown_real_jacobian (v : ℂ × ℂ) :
    LinearMap.det (fderiv ℝ southCanonicalBlowdown v).toLinearMap = Complex.normSq v.2 := by
  rw [real_jacobian_of_complex_derivative (southCanonicalBlowdown_hasFDerivAt v), southCanonicalDifferential_det]

theorem northCanonicalBlowdown_smooth : ContDiff ℝ ∞ northCanonicalBlowdown :=
  contDiff_snd.prodMk (contDiff_fst.mul contDiff_snd)

theorem southCanonicalBlowdown_smooth : ContDiff ℝ ∞ southCanonicalBlowdown :=
  (contDiff_fst.mul contDiff_snd).prodMk contDiff_snd

/-- The same Jacobian in literal E4 coordinates, without substituting the product max norm for physical radius. -/
theorem complexFour_coordinate_jacobian (f : (ℂ × ℂ) → (ℂ × ℂ)) (v : E4)
    (hf : DifferentiableAt ℝ f (complexCoordinates v)) :
    LinearMap.det (fderiv ℝ (fun x : E4 => complexFour (f (complexCoordinates x))) v).toLinearMap =
      LinearMap.det (fderiv ℝ f (complexCoordinates v)).toLinearMap := by
  have h := complexFour.hasFDerivAt.comp v (hf.hasFDerivAt.comp v complexCoordinates.hasFDerivAt)
  change HasFDerivAt (fun x : E4 => complexFour (f (complexCoordinates x))) _ v at h
  rw [h.fderiv]
  change LinearMap.det (complexFour.toLinearEquiv.toLinearMap ∘ₗ
    (fderiv ℝ f (complexCoordinates v)).toLinearMap ∘ₗ complexFour.toLinearEquiv.symm.toLinearMap) = _
  exact LinearMap.det_conj _ _

def northPhysicalBlowdown (v : E4) : E4 := realBlowdown (northBlowupFrom (complexCoordinates v))
def southPhysicalBlowdown (v : E4) : E4 := realBlowdown (southBlowupFrom (complexCoordinates v))

theorem northPhysicalBlowdown_formula (v : E4) :
    northPhysicalBlowdown v = complexFour (northCanonicalBlowdown (complexCoordinates v)) :=
  congrArg complexFour (northCanonicalBlowdown_actual _)

theorem southPhysicalBlowdown_formula (v : E4) :
    southPhysicalBlowdown v = complexFour (southCanonicalBlowdown (complexCoordinates v)) := rfl

theorem northPhysicalBlowdown_smooth : ContDiff ℝ ∞ northPhysicalBlowdown := by
  rw [funext northPhysicalBlowdown_formula]
  exact complexFour.contDiff.comp (northCanonicalBlowdown_smooth.comp complexCoordinates.contDiff)

theorem southPhysicalBlowdown_smooth : ContDiff ℝ ∞ southPhysicalBlowdown :=
  complexFour.contDiff.comp (southCanonicalBlowdown_smooth.comp complexCoordinates.contDiff)

theorem northPhysicalBlowdown_jacobian (v : E4) :
    LinearMap.det (fderiv ℝ northPhysicalBlowdown v).toLinearMap = Complex.normSq (complexCoordinates v).2 := by
  rw [funext northPhysicalBlowdown_formula, complexFour_coordinate_jacobian _ _
    (northCanonicalBlowdown_smooth.differentiable (by simp) _), northCanonicalBlowdown_real_jacobian]

theorem southPhysicalBlowdown_jacobian (v : E4) :
    LinearMap.det (fderiv ℝ southPhysicalBlowdown v).toLinearMap = Complex.normSq (complexCoordinates v).2 := by
  rw [funext southPhysicalBlowdown_formula, complexFour_coordinate_jacobian _ _
    (southCanonicalBlowdown_smooth.differentiable (by simp) _), southCanonicalBlowdown_real_jacobian]

theorem northBlowupFrom_physical_radius_sq (v : ℂ × ℂ) :
    ‖realBlowdown (northBlowupFrom v)‖ ^ 2 = (1 + Complex.normSq v.1) * Complex.normSq v.2 := by
  rw [realBlowdown_norm_sq, northCanonicalBlowdown_actual]
  simp only [northCanonicalBlowdown, Complex.normSq_mul]
  ring

theorem southBlowupFrom_physical_radius_sq (v : ℂ × ℂ) :
    ‖realBlowdown (southBlowupFrom v)‖ ^ 2 = (1 + Complex.normSq v.1) * Complex.normSq v.2 := by
  rw [realBlowdown_norm_sq, southCanonicalBlowdown_actual]
  simp only [southCanonicalBlowdown, Complex.normSq_mul]
  ring

end KnotHolonomy.Dots.Development.ImmersedCobordism
