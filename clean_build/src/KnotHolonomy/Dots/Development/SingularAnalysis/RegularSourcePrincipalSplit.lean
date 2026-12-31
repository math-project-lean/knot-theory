import KnotHolonomy.Dots.Development.SingularAnalysis.RegularLongitudeAction

/-! Literal separation of the actual smooth longitudinal connection from the
same source principal expression, without changing its carrier or frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

/-- All four actual connection rows equal the same zero-connection rows plus
the literal bounded longitude action. This algebraic identity adds no regularity. -/
theorem regularSourceRows_longitude (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (F : Source → RealForm) (x : Source) :
    regularSourceRows K beta F x = regularSourceRows K 0 F x +
      regularLongitudeAction (regularLongitudeCoefficient K beta x.1) (F x) := by
  ext j
  fin_cases j <;>
    simp [regularSourceRows,cartesianRowVector,regularSourceDerivative_principal,
      regularLongitudeAction,regularLongitudeCoefficient] <;> module

/-- The zero-connection expression is the actual true-speed Cartesian
principal derivative, with positive divergence and positive cyclic curl signs. -/
theorem regularSourceRows_zeroConnection (K : Representative) (F : Source → RealForm) (x : Source) :
    regularSourceRows K 0 F x = cartesianRowVector
      (fun i j => mvfderiv sourceModel (fun y => F y j) x (tubeCartesianSourceFrame K x i)) := by
  unfold regularSourceRows
  congr 1
  funext i j
  rw [regularSourceDerivative_principal]
  simp [regularLongitudeCoefficient]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
