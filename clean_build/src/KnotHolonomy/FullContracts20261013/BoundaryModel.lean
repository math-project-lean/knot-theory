import KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularCoverGauge

/-!
Literal normal-form boundary representatives for the four-dimensional model
reference. This is a geometric predicate, not a theorem that every smooth or
completed critical connection has such a representative. The normal form uses
the original full-SU2 killing gauge and retains the regular longitude term.
-/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.FullContracts20261013.BoundaryModel
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone ReferenceConnection
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement

/-- The original diag(i,-i), with the inherited matrix scalar conventions. -/
def generator : Matrix2 := !![Complex.I,0;0,-Complex.I]

/-- In the original regular-cover Cartesian frame, a model representative has
zero normal coefficients and a smooth diagonal longitude coefficient. It may
not replace the full longitude term by zero. Gauge fixing to such a
representative remains a separate output for the actual critical set. -/
def NormalForm (K : Representative) (nu ell : ℕ) (A : Connection K) : Prop :=
  ∃ radius : ℝ, 0 < radius ∧ radius ≤ innerRadius K ∧
    ∃ longitude : Source → ℝ,
      ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞ longitude ∧
      (∀ x : Source, longitude x = longitude (x.1,0)) ∧
      ∀ (x : nativeTubeSourceOpen K) (hx : ‖x.val.2‖ < radius) (i : Fin 3),
        nativeRegularMatrix K nu ell A.val x (nativeTubeCartesianFrame K x i) =
          if i = 0 then longitude x.val • generator else 0

end KnotHolonomy.FullContracts20261013.BoundaryModel
