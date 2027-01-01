import CT04ActualPuncturedChainReadback
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04OriginalSignedCubeCallsite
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

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "Y" => OriginalSigma x d G
local notation "V" => ambientCapsOpen x d G
local notation "U" => ambientRetainedOpen x d G
local notation "J" => AmbientBoundary d.disk
local notation "R" => originalSurfacePortion x d G
local notation "T" => capAttachmentTimeOpen x d
local notation "W" => GlobalBlowup d.disk
local notation "Out" => outgoingParameterOpen x d




open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
local notation "E" => ct01CurrentRetainedOpenChart x d G
local notation "M" => capAttachmentOriginalPiece x d G

open CT04ActualInteriorPunctureAvoidance CT04ActualAmbientChainClosure

open CT04ActualPuncturedChainReadback

/-- Use precisely the chart, radius, simplices, and orientation sign supplied
by the frozen original ambient cycle at the given genuine interior point.
The signs are not recomputed in independent charts on X. -/
theorem actual_CT04_frozen_positive_cube_on_actual_X_puncture
    (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle) (t : T)
    (q : W) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    let := actualAmbientTopology x d G
    let jW := actualCT09WInX x d G
    ∃ a r g, q ∈ (globalPieceChart d.disk a).source ∧
      (0 : ℝ) < r ∧
      (∀ (π : Equiv.Perm (Fin 4)) (s : Convexity.StdSimplex ℝ (Fin 5)),
        ((globalPieceChart d.disk a).extend (𝓡∂ 4)) q + r • cubeSimplexValue 4 π s ∈
          ((globalPieceChart d.disk a).extend (𝓡∂ 4)).target) ∧
      (∀ (π : Equiv.Perm (Fin 4)) (s : Convexity.StdSimplex ℝ (Fin 5)),
        (g π) s = ((globalPieceChart d.disk a).extend (𝓡∂ 4)).symm
          (((globalPieceChart d.disk a).extend (𝓡∂ 4)) q + r • cubeSimplexValue 4 π s)) ∧
      ∃ Z : (chains X).X 4, (chains X).d 4 3 Z = 0 ∧
        HomologousModulo 4 ({jW q} : Set X)ᶜ Z
          ((push jW).f 4
            ((if 0 < globalOrientationCoefficient d.disk a
              (((globalPieceChart d.disk a).extend (𝓡∂ 4)) q) then 1 else -1) •
              cubeChain 4 g)) := by
  let := actualAmbientTopology x d G
  have b : q ∉ (J : Set W) :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint q).mp hq
  obtain ⟨a,r,g,ha,hr,ht,hg,he⟩ := hz.2 q hq
  exact ⟨a,r,g,ha,hr,ht,hg,actual_CT04_signed_local_readback_transport x d G D hz t q b _ he⟩

#check ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint
#print axioms actual_CT04_frozen_positive_cube_on_actual_X_puncture
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04OriginalSignedCubeCallsite
