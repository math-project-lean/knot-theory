import KnotHolonomy.Family.KnotBoundaryTorus
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexMaps

/-!
An actual preferred outgoing phase, independent of any claimed Euler value.
The literal tube push-off bounds an integral singular 2-chain in the SAME
actual knot complement. Smoothness, the complement-valued simplex, and its
bounding chain are construction outputs, not additional original hypotheses.
No arbitrary raw tube frame is declared preferred. The same Output.phase must
be passed to all normal and CP transgression comparisons.
-/
noncomputable section
set_option autoImplicit false
open Set Function Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.FullContracts20261013.PreferredFraming
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotBoundaryTorus
open DifferentialGeometry.Topology

abbrev Phase := C(Circle, Circle)
abbrev EdgeParameter := Convexity.StdSimplex ℝ (Fin 2)

/-- The positive once-around parameter of the actual singular edge. -/
def edgeCircle (t : EdgeParameter) : Circle :=
  Circle.exp (2 * Real.pi * t.weights 1)

/-- The actual fixed-radius tube push-off, not a replacement longitude. -/
def pushOff (K : Representative) (q : Phase) (z : Circle) :=
  tubeMap K (z, tubeRadius K • circleCoordinates (q z))

/-- Data which must be CONSTRUCTED. The boundary equality is in the integral
chain complex of Complement K, never in S3 or an unspecified homology group. -/
structure Output (K : Representative) where
  phase : Phase
  smooth : ContMDiff (𝓡 1) (𝓡 1) ∞ phase
  pushOff_mem : ∀ z : Circle, pushOff K phase z ∈ (Set.range K)ᶜ
  edge : C(EdgeParameter, Complement K)
  edge_actual : ∀ t : EdgeParameter,
    (edge t : KnotHolonomy.Unknotting.KnotType.S3) = pushOff K phase (edgeCircle t)
  spanning : (integralSingularChains (Complement K)).X 2
  boundary_eq : (integralSingularChains (Complement K)).d 2 1 spanning =
    integralSimplexChain 1 ((integralSingularSimplexEquiv 1 (Complement K)).symm edge)

/-- The preferred phase exists for every original smooth oriented knot
representative. This target is NOT proved here and is an explicit DAG supplier. -/
def ConstructionGoal : Prop := ∀ K : Representative, Nonempty (Output K)

end KnotHolonomy.FullContracts20261013.PreferredFraming
