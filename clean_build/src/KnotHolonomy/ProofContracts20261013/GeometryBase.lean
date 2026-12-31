import KnotHolonomy.Handoff20261011.TargetConvention
import KnotHolonomy.Handoff20261011.ProperEmbeddingPersistence
import KnotHolonomy.Geometry.IntrinsicNeatClaspNumber
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramUnknottingEquivalence

/-!
# Frozen geometric conventions and existing comparisons (01.01, 01.03, 01.05)

All carriers and invariants are aliases to existing actual definitions. The
surface regularization statement ranges over embedded surfaces, while the disk
minimum normalization is a different task with a different input carrier.
-/
noncomputable section
open scoped ENat Manifold ContDiff
set_option autoImplicit false
universe u
namespace KnotHolonomy.ProofContracts20261013.GeometryBase
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry
open ClassicalGenusComparison ProperEmbeddingPersistence ProperBoundaryRegularization
open KnotHolonomy.Topology.SignedConwayTwoBox
open ClaspNumber ClaspUpperBound IntrinsicNeatClaspNumber

abbrev targetRepresentative (m : ℕ) : Representative := TargetConvention.targetRepresentative m
abbrev targetKnot (m : ℕ) : Knot := TargetConvention.targetKnot m
abbrev seifertGenus (k : Knot) : ℕ∞ := classicalSeifertGenus.{u} k
abbrev sliceGenus (k : Knot) : ℕ∞ := classicalSliceGenus.{u} k
abbrev unknottingNumber (k : Knot) : ℕ := geometricUnknottingNumber k

/-- Literal Tran positive/negative target; no identification with the source knot. -/
def TargetDefinitionGoal : Prop :=
  ∀ m : ℕ, targetKnot m = signedConwayKnot .tran m m .positive .negative

theorem targetDefinition : TargetDefinitionGoal := TargetConvention.targetKnot_eq_Tran

/-- The existing independent diagram definition gives the same actual unsigned U. -/
def DiagramUnknottingComparisonGoal : Prop :=
  ∀ k : Knot, geometricUnknottingNumber k =
    diagramUnknottingNumber (diagramKnotEquiv.symm k)

theorem diagramUnknottingComparison : DiagramUnknottingComparisonGoal :=
  geometricNumber_eq_diagramNumber

/-- Every actual surface carrier uses topological handle genus and actual singular H1. -/
def SurfaceGenusComparisonGoal : Prop :=
  ∀ (S : CompactOrientedSurface.{u}) (g : ℕ),
    HasClassicalGenus S.core g ↔ SurfaceHomology.HasHomologicalGenus S.core.carrier g

theorem surfaceGenusComparison : SurfaceGenusComparisonGoal.{u} :=
  surface_hasClassicalGenus_iff

/-- All-classical witness infima, in every universe, equal the original native infima. -/
def GenusComparisonGoal : Prop :=
  ∀ k : Knot,
    classicalSeifertGenus.{u} k = homologicalSeifertGenus.{u} k ∧
    classicalSliceGenus.{u} k = homologicalSliceGenus.{u} k

theorem genusComparison : GenusComparisonGoal.{u} := fun k =>
  ⟨classicalSeifertGenus_eq_native k, classicalSliceGenus_eq_native k⟩

/-- Original broad proper EMBEDDINGS are regularized with carrier and boundary fixed. -/
def ProperSurfaceRegularizationGoal : Prop :=
  ∀ (S : CompactOrientedSurface.{u}) (K : Representative)
    (w : ClassicalProperSliceSurface S K),
    ∃ ε : ℝ, 0 < ε ∧ ∃ v : ProperSliceSurface S K,
      (∀ p : S.core.carrier, v.embedding p = radialMap w ε p) ∧
      (∀ p ∈ boundaryModel.boundary S.core.carrier, v.embedding p = w.map p)

theorem properSurfaceRegularization : ProperSurfaceRegularizationGoal.{u} :=
  fun _ _ w => exists_native_regularization w

/-- Only the neat and collared disk minima are identified here. -/
def NeatCollaredComparisonGoal : Prop :=
  ∀ k : Knot,
    intrinsicNeatPositiveClaspCost k = collaredPositiveClaspCost k ∧
    intrinsicNeatClaspCost k = collaredClaspCost k

theorem neatCollaredComparison : NeatCollaredComparisonGoal := fun k =>
  ⟨intrinsicNeatPositiveClaspCost_eq_collared k, intrinsicNeatClaspCost_eq_collared k⟩

def CollaredCostChainGoal : Prop :=
  ∀ k : Knot,
    collaredPositiveClaspCost k ≤ collaredClaspCost k ∧
    collaredClaspCost k ≤ unknottingCost k

theorem collaredCostChain : CollaredCostChainGoal := fun k =>
  ⟨collaredPositiveClaspCost_le_collaredClaspCost k, collaredClaspCost_le_unknottingCost k⟩

end KnotHolonomy.ProofContracts20261013.GeometryBase
