import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeFrameBracket
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeHodge

/-! The three actual native curl rows in the positive true-speed tube frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual longitude curl row, with the genuine positive tube orientation. -/
theorem nativeSmoothHodgeD1_tube_longitude (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (α : ConeSmoothOneForm K V) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) :
    nativeSmoothHodgeD1 K hnu.ne' z₀ cov hcov α (nativeTubeParam K x) (nativeTubeConeFrame K nu x 0) =
      cov (fun q => α q (nativeTubeConeVectorField K nu 2 q)) (nativeTubeParam K x) (nativeTubeConeFrame K nu x 1) -
      cov (fun q => α q (nativeTubeConeVectorField K nu 1 q)) (nativeTubeParam K x) (nativeTubeConeFrame K nu x 2) +
      ‖x.1.2‖⁻¹ • α (nativeTubeParam K x) (nativeTubeConeFrame K nu x 2) := by
  rw [nativeSmoothHodgeD1_nativeTubeFrame K hnu z₀ cov hcov α x hx]
  change nativeSmoothD1 cov α (nativeTubeParam K x)
    (nativeTubeConeFrame K nu x 1) (nativeTubeConeFrame K nu x 2) = _
  simpa only [nativeTubeConeVectorField_param, tubeInverse_nativeTubeParam] using
    nativeSmoothD1_tube_radial_angular K nu cov α (nativeTubeParam_mem_puncturedTube K x)

/-- Actual radial curl row, with the genuine positive tube orientation. -/
theorem nativeSmoothHodgeD1_tube_radial (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (α : ConeSmoothOneForm K V) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) :
    nativeSmoothHodgeD1 K hnu.ne' z₀ cov hcov α (nativeTubeParam K x) (nativeTubeConeFrame K nu x 1) =
      cov (fun q => α q (nativeTubeConeVectorField K nu 0 q)) (nativeTubeParam K x) (nativeTubeConeFrame K nu x 2) -
      cov (fun q => α q (nativeTubeConeVectorField K nu 2 q)) (nativeTubeParam K x) (nativeTubeConeFrame K nu x 0) := by
  rw [nativeSmoothHodgeD1_nativeTubeFrame K hnu z₀ cov hcov α x hx]
  change nativeSmoothD1 cov α (nativeTubeParam K x)
    (nativeTubeConeFrame K nu x 2) (nativeTubeConeFrame K nu x 0) = _
  simpa only [nativeTubeConeVectorField_param, tubeInverse_nativeTubeParam] using
    nativeSmoothD1_tube_angular_longitude K nu cov α (nativeTubeParam_mem_puncturedTube K x)

/-- Actual angular curl row, with the genuine positive tube orientation. -/
theorem nativeSmoothHodgeD1_tube_angular (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (α : ConeSmoothOneForm K V) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) :
    nativeSmoothHodgeD1 K hnu.ne' z₀ cov hcov α (nativeTubeParam K x) (nativeTubeConeFrame K nu x 2) =
      cov (fun q => α q (nativeTubeConeVectorField K nu 1 q)) (nativeTubeParam K x) (nativeTubeConeFrame K nu x 0) -
      cov (fun q => α q (nativeTubeConeVectorField K nu 0 q)) (nativeTubeParam K x) (nativeTubeConeFrame K nu x 1) := by
  rw [nativeSmoothHodgeD1_nativeTubeFrame K hnu z₀ cov hcov α x hx]
  change nativeSmoothD1 cov α (nativeTubeParam K x)
    (nativeTubeConeFrame K nu x 0) (nativeTubeConeFrame K nu x 1) = _
  simpa only [nativeTubeConeVectorField_param, tubeInverse_nativeTubeParam] using
    nativeSmoothD1_tube_longitude_radial K nu cov α (nativeTubeParam_mem_puncturedTube K x)

end KnotHolonomy.Dots.Development.SphereIntegration
