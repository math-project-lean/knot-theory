import KnotHolonomy.ContractRevision20261020.PositiveWeightCandidateSmooth

/-!
Unconditional supply for the ORIGINAL ordinary end-rescaling condition.

The actual weight on the unchanged completion is ordinarily smooth, lies in
(0,1], and has the exact required t>1 tails for arbitrary positive reducible
rates. This statement uses only the already specified Completion.Geometry.
It does not assert the revised PositiveOrbifoldScalar condition and does not
inhabit either full Task0306 contract.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- The same explicit quotient weight satisfies every ordinary end condition,
including both reducible branches and every original tail point with t>1. -/
theorem actualEndWeight_endRescalingCondition
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    (hdelta : ∀ side, reducible side → 0 < delta side) :
    KnotHolonomy.FullContracts20261013.ASDDomains.EndRescalingCondition
      (G := G) reducible delta (actualEndWeight G reducible delta) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  classical
  refine ⟨actualEndWeight_contMDiff G reducible delta,
    actualEndWeight_bounds G hdelta, hdelta, ?_⟩
  intro side p ht hp
  exact actualEndWeight_exact_tail G reducible delta side p ht hp

/-- Existence is witnessed by actualEndWeight on the same actual complement.
This is only the original ordinary condition, without orbifold admission. -/
theorem exists_endRescalingCondition
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    (hdelta : ∀ side, reducible side → 0 < delta side) :
    ∃ phi : ASDGeometry.Complement G → ℝ,
      KnotHolonomy.FullContracts20261013.ASDDomains.EndRescalingCondition
        (G := G) reducible delta phi :=
  ⟨actualEndWeight G reducible delta, actualEndWeight_endRescalingCondition G hdelta⟩

end KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
