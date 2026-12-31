import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeDivergenceCoefficients

/-! The explicit ordinary native codifferential/divergence row in the actual true-speed tube frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual ordinary divergence has exactly its radial inverse-radius correction. -/
theorem coneSmoothCoordinateDivergence_tube_explicit (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (α : ConeSmoothOneForm K V) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ < innerRadius K) :
    coneSmoothCoordinateDivergence K hnu.ne' z₀ cov hcov α p =
      cov (fun q => α q (nativeTubeConeVectorField K nu 0 q)) p (nativeTubeConeVectorField K nu 0 p) +
      cov (fun q => α q (nativeTubeConeVectorField K nu 1 q)) p (nativeTubeConeVectorField K nu 1 p) +
      cov (fun q => α q (nativeTubeConeVectorField K nu 2 q)) p (nativeTubeConeVectorField K nu 2 p) +
      ‖(tubeInverse K p).2‖⁻¹ • α p (nativeTubeConeVectorField K nu 1 p) := by
  rw [coneSmoothCoordinateDivergence_tubeFrame K hnu z₀ cov hcov α hp hr]
  simp [nativeTubeFrameDivergenceCoefficient_eq K hnu z₀ hp hr, Fin.sum_univ_three]

/-- Explicit row at a genuine native tube parameter, with actual radius and normalized fields. -/
theorem coneSmoothCoordinateDivergence_nativeTubeParam (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (α : ConeSmoothOneForm K V) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    coneSmoothCoordinateDivergence K hnu.ne' z₀ cov hcov α (nativeTubeParam K x) =
      cov (fun q => α q (nativeTubeConeVectorField K nu 0 q)) (nativeTubeParam K x) (nativeTubeConeFrame K nu x 0) +
      cov (fun q => α q (nativeTubeConeVectorField K nu 1 q)) (nativeTubeParam K x) (nativeTubeConeFrame K nu x 1) +
      cov (fun q => α q (nativeTubeConeVectorField K nu 2 q)) (nativeTubeParam K x) (nativeTubeConeFrame K nu x 2) +
      ‖x.1.2‖⁻¹ • α (nativeTubeParam K x) (nativeTubeConeFrame K nu x 1) := by
  have h := coneSmoothCoordinateDivergence_tube_explicit K hnu z₀ cov hcov α
    (nativeTubeParam_mem_puncturedTube K x) (by simpa only [tubeInverse_nativeTubeParam] using hx)
  simpa only [nativeTubeConeVectorField_param, tubeInverse_nativeTubeParam] using h

/-- The genuine ordinary divergence is independent of the coordinate anchor on the actual open inner tube. -/
theorem coneSmoothCoordinateDivergence_inner_anchor_independent (K : Representative)
    {nu : ℝ} (hnu : 0 < nu) (z₀ z₁ : Circle)
    (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (α : ConeSmoothOneForm K V) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ < innerRadius K) :
    coneSmoothCoordinateDivergence K hnu.ne' z₀ cov hcov α p =
      coneSmoothCoordinateDivergence K hnu.ne' z₁ cov hcov α p := by
  rw [coneSmoothCoordinateDivergence_tube_explicit K hnu z₀ cov hcov α hp hr,
    coneSmoothCoordinateDivergence_tube_explicit K hnu z₁ cov hcov α hp hr]

end KnotHolonomy.Dots.Development.SphereIntegration
