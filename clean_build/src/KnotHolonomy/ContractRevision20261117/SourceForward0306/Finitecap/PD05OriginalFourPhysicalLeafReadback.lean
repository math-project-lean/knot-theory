import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05PrimitiveSignedPhysicalLeaf
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OriginalFourCubePrimitive
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open PD04
variable {X : Type} [TopologicalSpace X] [T2Space X]

abbrev trueFourPointOrientation (a : X → OpenPartialHomeomorph X (V 4)) (ac : ∀ p, p ∈ (a p).source) :=
  primitivePointOrientation 4 literalFourClass a ac

def FourSignedStarGeometry (a : X → OpenPartialHomeomorph X (V 4)) (e : OpenPartialHomeomorph X (V 4))
    (K : Set X) : Prop :=
  IsCompact K ∧ K ⊆ e.source ∧ (0:V 4) ∈ e '' K ∧ StarConvex ℝ 0 (e '' K) ∧
    ∀ p ∈ K, DifferentiableAt ℝ (actualRelativeChartOverlap e (a p)) (e p) ∧
      0 < LinearMap.det (fderiv ℝ (actualRelativeChartOverlap e (a p)) (e p)).toLinearMap

/-- Specialization only: the geometric chart inputs and the original signed
local cube are supplied to the separately checked generic leaf constructor. -/
theorem originalFourPhysicalLeaf (a : X → OpenPartialHomeomorph X (V 4)) (ac : ∀ p, p ∈ (a p).source)
    (e : OpenPartialHomeomorph X (V 4)) (K : Set X) (geom : FourSignedStarGeometry a e K) :
    FiniteSupportFold 4 (trueFourPointOrientation a ac) K := by
  obtain ⟨cal,hcal,_⟩ := four_true_local_calibration
  exact actualPrimitivePhysicalStarLeaf 2 (finrank_euclideanSpace_fin)
    literalFourClass cal hcal a ac e geom.1 geom.2.1 geom.2.2.1 geom.2.2.2.1 geom.2.2.2.2

#print axioms originalFourPhysicalLeaf
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
