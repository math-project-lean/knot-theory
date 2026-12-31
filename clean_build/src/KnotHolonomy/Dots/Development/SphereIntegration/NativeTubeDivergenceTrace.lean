import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeFrameMatrixCalculus

/-! The actual ordinary divergence coefficient is the negative trace of the genuine frame bracket. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Module Manifold Filter Topology
open scoped Manifold ContDiff Matrix
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection

/-- Actual positive unit volume excludes a singular moving coordinate matrix. -/
theorem nativeTubeFrameMatrix_det_ne_zero (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ ≤ innerRadius K) : (nativeTubeFrameMatrix K nu z₀ p).det ≠ 0 := by
  intro hz
  have h := nativeTubeFrameCoordinates_density_det K hnu z₀ hp hr
  change nativeConeCoordinateDensity K nu z₀ p * (nativeTubeFrameMatrix K nu z₀ p).det = 1 at h
  rw [hz, mul_zero] at h
  exact zero_ne_one h

theorem nativeTubeFrameMatrix_inverse_mul (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ ≤ innerRadius K) :
    (nativeTubeFrameMatrix K nu z₀ p)⁻¹ * nativeTubeFrameMatrix K nu z₀ p = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (nativeTubeFrameMatrix_det_ne_zero K hnu z₀ hp hr))

/-- Actual differentiated density equals the matrix trace forced by D det(C)=1. -/
theorem nativeTubeDensity_coordinate_derivative (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ < innerRadius K) (i : Fin 3) :
    mvfderiv (𝓡 3) (nativeConeCoordinateDensity K nu z₀) p
        (complementCoordinateFrame K z₀ p (Pi.single i 1)) =
      -nativeConeCoordinateDensity K nu z₀ p *
        Matrix.trace ((nativeTubeFrameMatrix K nu z₀ p)⁻¹ * nativeTubeFrameMatrixDerivative K nu z₀ p i) := by
  have hDC : ∀ᶠ q in 𝓝 p, nativeConeCoordinateDensity K nu z₀ q *
      Matrix.det (nativeTubeFrameCoordinates K nu z₀ q) = 1 := by
    filter_upwards [eventually_nativeTube_inner K hp hr] with q hq
    exact nativeTubeFrameCoordinates_density_det K hnu z₀ hq.1 hq.2
  exact native_density_det_derivative K _ _ p
    ((nativeConeCoordinateDensity_contMDiff K hnu.ne' z₀ p).mdifferentiableAt (by simp))
    ((nativeTubeFrameCoordinates_matrix_contMDiffAt K nu z₀ hp).mdifferentiableAt (by simp))
    hDC _ (nativeTubeFrameMatrix_inverse_mul K hnu z₀ hp hr.le) _

/-- Literal native product rule for the density-weighted moving coefficients. -/
theorem nativeTube_weighted_frame_derivative (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) {p : Complement K} (hp : p ∈ puncturedTube K) (j i : Fin 3) :
    mvfderiv (𝓡 3) (fun q => nativeConeCoordinateDensity K nu z₀ q * nativeTubeFrameCoordinates K nu z₀ q j i)
        p (complementCoordinateFrame K z₀ p (Pi.single i 1)) =
      mvfderiv (𝓡 3) (nativeConeCoordinateDensity K nu z₀) p
          (complementCoordinateFrame K z₀ p (Pi.single i 1)) * nativeTubeFrameMatrix K nu z₀ p j i +
        nativeConeCoordinateDensity K nu z₀ p * nativeTubeFrameMatrixDerivative K nu z₀ p i j i := by
  rw [mvfderiv_fun_mul
    ((nativeConeCoordinateDensity_contMDiff K hnu.ne' z₀ p).mdifferentiableAt (by simp))
    ((nativeTubeFrameCoordinates_contMDiffAt K nu z₀ hp j i).mdifferentiableAt (by simp))]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [nativeTubeFrameMatrixDerivative_entry K nu z₀ hp]
  change _ = _ * nativeTubeFrameCoordinates K nu z₀ p j i + _
  ring

/-- Genuine trace characterization of the already constructed scalar frame correction. -/
theorem nativeTubeFrameDivergenceCoefficient_trace (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ < innerRadius K) (j : Fin 3) :
    nativeTubeFrameDivergenceCoefficient K nu z₀ p j =
      -Matrix.trace ((nativeTubeFrameMatrix K nu z₀ p)⁻¹ *
        frameBracketMatrix (nativeTubeFrameMatrix K nu z₀ p) (nativeTubeFrameMatrixDerivative K nu z₀ p) j) := by
  unfold nativeTubeFrameDivergenceCoefficient
  simp only [nativeTube_weighted_frame_derivative K hnu z₀ hp]
  exact frame_density_divergence_trace _ (nativeConeCoordinateDensity_pos K hnu.ne' z₀ p).ne'
    (fun i => mvfderiv (𝓡 3) (nativeConeCoordinateDensity K nu z₀) p
      (complementCoordinateFrame K z₀ p (Pi.single i 1))) _ _ _
    (nativeTubeFrameMatrix_inverse_mul K hnu z₀ hp hr.le)
    (nativeTubeDensity_coordinate_derivative K hnu z₀ hp hr) j

end KnotHolonomy.Dots.Development.SphereIntegration
