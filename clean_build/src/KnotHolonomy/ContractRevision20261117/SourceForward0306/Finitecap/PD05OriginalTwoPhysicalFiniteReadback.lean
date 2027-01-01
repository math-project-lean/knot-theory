import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OriginalPlaneCubePrimitive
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

abbrev trueTwoPointOrientation (a : X → OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2))) (ac : ∀ p, p ∈ (a p).source) :=
  primitivePointOrientation 2 literalPlaneTwo a ac

def TwoFiniteGeometry (a : X → OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2))) (K : I → Set X) : Prop :=
  ∀ s : Finset I, s.Nonempty → (closedStarIntersection K s).Nonempty →
    ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), let T := closedStarIntersection K s
      T ⊆ e.source ∧ StarConvex ℝ 0 (e '' T) ∧
      ∀ p ∈ T, DifferentiableAt ℝ (actualRelativeChartOverlap e (a p)) (e p) ∧
        0 < LinearMap.det (fderiv ℝ (actualRelativeChartOverlap e (a p)) (e p)).toLinearMap

theorem originalTwoPhysicalFinitePositive
    (a : X → OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2))) (ac : ∀ p, p ∈ (a p).source)
    (K : I → Set X) (Kc : ∀ i, IsCompact (K i)) (geom : TwoFiniteGeometry a K) (s : Finset I) :
    (∀ n, 2 < n → Subsingleton (supportH n (⋃ i ∈ s, K i))) ∧
      allPointRestrictionInjective 2 (⋃ i ∈ s, K i) ∧
      ∃! z : supportH 2 (⋃ i ∈ s, K i), positiveReadback 2 (trueTwoPointOrientation a ac) z := by
  exact actualPrimitivePhysicalFinitePositive 0 finrank_euclideanSpace_fin
    literalPlaneTwo orientedPlaneClock literal_plane_cube_positive a ac K Kc geom s

#print axioms originalTwoPhysicalFinitePositive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
