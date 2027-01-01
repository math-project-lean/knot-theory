import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05OriginalFourPhysicalLeafReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05PrimitivePhysicalFinitePositive
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open PD04
variable {X I : Type} [TopologicalSpace X] [T2Space X] [DecidableEq I]

def FourFiniteGeometry (a : X → OpenPartialHomeomorph X (V 4)) (K : I → Set X) : Prop :=
  ∀ s : Finset I, s.Nonempty → (closedStarIntersection K s).Nonempty →
    ∃ e : OpenPartialHomeomorph X (V 4), let T := closedStarIntersection K s
      T ⊆ e.source ∧ StarConvex ℝ 0 (e '' T) ∧
      ∀ p ∈ T, DifferentiableAt ℝ (actualRelativeChartOverlap e (a p)) (e p) ∧
        0 < LinearMap.det (fderiv ℝ (actualRelativeChartOverlap e (a p)) (e p)).toLinearMap

theorem originalFourPhysicalFinitePositive
    (a : X → OpenPartialHomeomorph X (V 4)) (ac : ∀ p, p ∈ (a p).source)
    (K : I → Set X) (Kc : ∀ i, IsCompact (K i)) (geom : FourFiniteGeometry a K) (s : Finset I) :
    (∀ n, 4 < n → Subsingleton (supportH n (⋃ i ∈ s, K i))) ∧
      allPointRestrictionInjective 4 (⋃ i ∈ s, K i) ∧
      ∃! z : supportH 4 (⋃ i ∈ s, K i), positiveReadback 4 (trueFourPointOrientation a ac) z := by
  obtain ⟨cal,hcal,_⟩ := four_true_local_calibration
  exact actualPrimitivePhysicalFinitePositive 2 finrank_euclideanSpace_fin
    literalFourClass cal hcal a ac K Kc geom s

#print axioms originalFourPhysicalFinitePositive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
