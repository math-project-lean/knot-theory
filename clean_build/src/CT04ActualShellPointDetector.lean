import CT04CanonicalCapRelativeH4Excision
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualShellPointDetector
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01ActualIntegralWToClosedH2 CT09ActualPositiveCapEndpoint
open CategoryTheory.Limits
attribute [local instance] quotientTopology

open CT09SamePrismNaturality
open CT09ActualCapResidualBounds CT01LiteralRetainedW
open CT09SignedActualResidualPrism CT09ActualThetaClip CT09RetainedCappingBoundary
open CT09ActualPositiveCapEndpoint CT09ActualSignedSeamReadback CT09ActualBoundaryCancel
open CT09ExactHsCoreReadback CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01OriginalClockPrismLocalization CT01OriginalIncomingExactSeamFill
open EndpointIndexContracts

open CT09ActualPrismAbsoluteChain CT04ActualPositiveCapFilling
open CT01ActualOutgoingAbsCoordinate CT01LiteralIntegralRationalAbsolute
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

open CT04OriginalSignedCubeCallsite
open KnotHolonomy.Geometry.SurfaceLocalGeometry

open KnotHolonomy.ContractRevision20261029.ActualAmbientCoreTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open CT01CurrentFixedClockSeamHomeomorph
open _root_.Topology


open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261027.NativeActualShellClipping
open KnotHolonomy.ContractRevision20261027.NativeActualShellLocalTransfer

/-- The actual shell-boundary relative group surjects onto the genuine same
Euclidean point-local group. The explicit native original shell transfer
already has closed unit ball support as domain, so no new capping or
retraction geometry is needed. The actual composition is bounded convex
support restriction and is an isomorphism. -/
theorem actual_CT04_original_shell_point_surjectivity {K : Representative}
    (n : ℕ) (d : ImmersedDisk K) (q : ↥(PuncturedSpace d))
    (hq : (𝓡∂ 4).IsInteriorPoint q) :
    Surjective (integralRelativeHomologyMap n
      (singularSubspaceInclusion (PuncturedSpace d))
      (actualShellBoundary_to_EuclideanPoint d q hq)) := by
  let P := actualShellExcisionTransfer n d
  let R := integralRelativeHomologyMap n (singularSubspaceInclusion (PuncturedSpace d))
    (actualShellBoundary_to_EuclideanPoint d q hq)
  have hqB : q.val ∈ Metric.closedBall (0 : E4) (1 : ℝ) := q.property.1
  have hs : StarConvex ℝ q.val (Metric.closedBall (0:E4) (1:ℝ)) :=
    (convex_closedBall _ _).starConvex hqB
  have hb : Bornology.IsBounded (Metric.closedBall (0:E4) (1:ℝ)) :=
    Metric.isBounded_closedBall
  let e := integralBoundedStarConvexLocalHomologyIso n hqB hs hb
  have c := actualShellExcisionTransfer_local_map n d q hq
  have eq : R.comp P = e.hom.hom := c.trans
    (integralBoundedStarConvexLocalHomologyIso_hom n hqB hs hb).symm
  intro z
  obtain ⟨b,eb⟩ := e.toLinearEquiv.surjective z
  exact ⟨P b,(DFunLike.congr_fun eq b).trans eb⟩

#print axioms actual_CT04_original_shell_point_surjectivity
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualShellPointDetector
