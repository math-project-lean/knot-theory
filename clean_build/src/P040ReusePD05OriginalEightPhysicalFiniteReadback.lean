-- Original retained source proof, rechecked on fixed V001; import paths and warning policy only adapted.
import P040ReusePD05OriginalEightPhysicalLeafReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05PrimitivePhysicalFinitePositive
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open PD04
variable {X I : Type} [TopologicalSpace X] [T2Space X] [DecidableEq I]

def EightFiniteGeometry (a : X → OpenPartialHomeomorph X (V 8)) (K : I → Set X) : Prop :=
  ∀ s : Finset I, s.Nonempty → (closedStarIntersection K s).Nonempty →
    ∃ e : OpenPartialHomeomorph X (V 8), let T := closedStarIntersection K s
      T ⊆ e.source ∧ StarConvex ℝ 0 (e '' T) ∧
      ∀ p ∈ T, DifferentiableAt ℝ (actualRelativeChartOverlap e (a p)) (e p) ∧
        0 < LinearMap.det (fderiv ℝ (actualRelativeChartOverlap e (a p)) (e p)).toLinearMap

theorem originalEightPhysicalFinitePositive
    (a : X → OpenPartialHomeomorph X (V 8)) (ac : ∀ p, p ∈ (a p).source)
    (K : I → Set X) (Kc : ∀ i, IsCompact (K i)) (geom : EightFiniteGeometry a K) (s : Finset I) :
    (∀ n, 8 < n → Subsingleton (supportH n (⋃ i ∈ s, K i))) ∧
      allPointRestrictionInjective 8 (⋃ i ∈ s, K i) ∧
      ∃! z : supportH 8 (⋃ i ∈ s, K i), positiveReadback 8 (trueEightPointOrientation a ac) z := by
  obtain ⟨cal,hcal,_⟩ := eight_true_local_calibration
  exact actualPrimitivePhysicalFinitePositive 6 finrank_euclideanSpace_fin
    literalEightClass cal hcal a ac K Kc geom s

#print axioms originalEightPhysicalFinitePositive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
