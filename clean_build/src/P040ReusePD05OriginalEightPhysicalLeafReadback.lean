-- Original retained source proof, rechecked on fixed V001; import paths and warning policy only adapted.
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05PrimitiveSignedPhysicalLeaf
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OriginalEightCubePrimitive
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open PD04
variable {X : Type} [TopologicalSpace X] [T2Space X]

abbrev trueEightPointOrientation (a : X → OpenPartialHomeomorph X (V 8)) (ac : ∀ p, p ∈ (a p).source) :=
  primitivePointOrientation 8 literalEightClass a ac

def EightSignedStarGeometry (a : X → OpenPartialHomeomorph X (V 8)) (e : OpenPartialHomeomorph X (V 8))
    (K : Set X) : Prop :=
  IsCompact K ∧ K ⊆ e.source ∧ (0:V 8) ∈ e '' K ∧ StarConvex ℝ 0 (e '' K) ∧
    ∀ p ∈ K, DifferentiableAt ℝ (actualRelativeChartOverlap e (a p)) (e p) ∧
      0 < LinearMap.det (fderiv ℝ (actualRelativeChartOverlap e (a p)) (e p)).toLinearMap

/-- Specialization only: the geometric chart inputs and the original signed
local cube are supplied to the separately checked generic leaf constructor. -/
theorem originalEightPhysicalLeaf (a : X → OpenPartialHomeomorph X (V 8)) (ac : ∀ p, p ∈ (a p).source)
    (e : OpenPartialHomeomorph X (V 8)) (K : Set X) (geom : EightSignedStarGeometry a e K) :
    FiniteSupportFold 8 (trueEightPointOrientation a ac) K := by
  obtain ⟨cal,hcal,_⟩ := eight_true_local_calibration
  exact actualPrimitivePhysicalStarLeaf 6 (finrank_euclideanSpace_fin)
    literalEightClass cal hcal a ac e geom.1 geom.2.1 geom.2.2.1 geom.2.2.2.1 geom.2.2.2.2

#print axioms originalEightPhysicalLeaf
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
