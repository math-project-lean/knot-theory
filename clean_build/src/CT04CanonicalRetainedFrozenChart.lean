import CT04ActualOriginalXNamedTop
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04CanonicalRetainedFrozenChart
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





open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientClassNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison
open CT04PhysicalCubeCarrierTransport CT04ActualPhysicalFrozenCube
open CT04OriginalPointExcision CT04ActualXSamePointH4Injectivity CT04ActualSamePointAbsoluteCalibration
open CT04ActualOriginalWRegularPointInjection CT04ActualOriginalWAllPointInjection
open CT04OriginalCubeNativePrimitive CT04SharedLocalAndRelativePrimal
open CT05Packet CT06NativeCapHomology CT06OriginalCapNaturality CT06OriginalFrontCap24
open KnotHolonomy.Unknotting.KnotType


open CT04ActualPhysicalSamePrimal CT04OriginalAmbientAbsoluteLift CT04NativeRelativePairBridge
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology

open CT04ActualOriginalXNamedTop
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualSignedSheetCoreOrientation
open KnotHolonomy.ContractRevision20261029.ActualAmbientC2CoreOrientation

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "W" => GlobalBlowup d.disk
local notation "R" => capAttachmentOriginalPiece x d G
local notation "V4" => E4

/-- In the exact frozen W cube chart, the SAME signed ordered coordinate
basis is positive for the actual completion's pulled-back physical form. -/
theorem frozen_cube_coordinate_sign_matches_actual_G
    (a : GlobalBlowupPieces d.disk) (z : V4)
    (hz : z ∈ ((globalPieceChart d.disk a).extend (𝓡∂ 4)).target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let q := ((globalPieceChart d.disk a).extend (𝓡∂ 4)).symm z
    let v := fun i : Fin 4 => globalExtendedChartTangent d.disk a z
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i)
    let F := G.ambientOrientation.topForm (ambientCore d.disk q)
    0 < globalOrientationCoefficient d.disk a z *
      F (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (ambientCore d.disk) q (v i)) := by
  let := G.ambientCharts
  let := G.ambientManifold
  let q := ((globalPieceChart d.disk a).extend (𝓡∂ 4)).symm z
  let v := fun i : Fin 4 => globalExtendedChartTangent d.disk a z
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i)
  let k := globalOrientationCoefficient d.disk a z
  let B := globalReferenceFourVolume d.disk q
  let A := (G.ambientOrientation.topForm (ambientCore d.disk q)).compContinuousLinearMap
    (mfderiv (𝓡∂ 4) (𝓡 4) (ambientCore d.disk) q)
  have hB : 0 < k * B v := by
    change 0 < globalOrientationCoefficient d.disk a z *
      globalFourFormExtendedChart d.disk (globalReferenceFourVolume d.disk) a z
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    rcases a with a | ⟨y,a⟩
    · exact globalReferenceFourVolume_exterior_orientation d.disk a z hz
    · exact globalReferenceFourVolume_local_orientation d.disk y a z hz
  have hn : B v ≠ 0 := by
    intro h
    rw [h,mul_zero] at hB
    exact (lt_irrefl 0) hB
  have hp : ∀ w, 0 < B w → 0 < A w := fun w hw =>
    G.ambientOrientation_core q w (originalPositiveAmbientFrame_of_reference d.disk q w hw)
  have hr := fourForm_ratio_pos_of_positive A B hp v hn
  have eq : A v / B v * B v = A v := div_mul_cancel₀ _ hn
  change 0 < k * A v
  rw [← eq]
  have prod : 0 < (k * B v) * (A v / B v) := mul_pos hB hr
  convert prod using 1
  ring

/-- Literal original W→extended retained inclusion, on the same physical
core map used to define the original absolute point posting. -/
def frozenCoreInExtendedRetained :
    let := actualAmbientTopology x d G
    C(W,R) := by
  let := actualAmbientTopology x d G
  let := G.ambientCharts
  let := G.ambientManifold
  have mem (q : W) : ambientCore d.disk q ∈ (R : Set (Ambient d.disk)) := by
    change (0:ℝ) < (1 + capAttachmentWidth x d) + 1
    linarith [capAttachmentWidth_pos x d]
  exact ⟨fun q => ⟨ambientCore d.disk q,mem q⟩, G.ambientCore_smooth.continuous.subtype_mk mem⟩

def extendedRetainedPost :
    let := actualAmbientTopology x d G
    C(R,X) := by
  let := actualAmbientTopology x d G
  exact ⟨rightInclusion (actualTwoCapOverlap x d G),
    (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).continuous⟩

theorem frozen_core_post_exact :
    let := actualAmbientTopology x d G
    (extendedRetainedPost x d G).comp (frozenCoreInExtendedRetained x d G) =
      actualCT09WInX x d G := by
  rfl

theorem frozen_core_local_mark_post_exact (q : W) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    let := actualAmbientTopology x d G
    let l := frozenCoreInExtendedRetained x d G
    let p := extendedRetainedPost x d G
    ∃ (hl : MapsTo l ({q}:Set W)ᶜ ({l q}:Set R)ᶜ)
      (hp : MapsTo p ({l q}:Set R)ᶜ ({actualCT09WInX x d G q}:Set X)ᶜ),
      integralRelativeHomologyMap 4 p hp
        (integralRelativeHomologyMap 4 l hl (actualOriginalAmbientLocalFourClass d.disk q hq)) =
      actualRetainedPositivePointMark x d G q hq := by
  let := actualAmbientTopology x d G
  dsimp only
  let l := frozenCoreInExtendedRetained x d G
  let p := extendedRetainedPost x d G
  have r : p.comp l = actualCT09WInX x d G := frozen_core_post_exact x d G
  have h : p (l q) = actualCT09WInX x d G q := DFunLike.congr_fun r q
  have hi : Injective (actualCT09WInX x d G) := actual_CT04_retained_W_injective x d G
  have injl : Injective l := by
    intro z w e
    apply hi
    simpa only [← r,ContinuousMap.comp_apply] using congrArg p e
  have injp : Injective p := (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).injective
  let hl : MapsTo l ({q}:Set W)ᶜ ({l q}:Set R)ᶜ := fun _ hn he => hn (injl he)
  let hp : MapsTo p ({l q}:Set R)ᶜ ({actualCT09WInX x d G q}:Set X)ᶜ :=
    fun _ hn he => hn (injp (he.trans h.symm))
  refine ⟨hl,hp,?_⟩
  let a := actualOriginalAmbientLocalFourClass d.disk q hq
  have comp := DFunLike.congr_fun (integralRelativeHomologyMap_comp 4 l p hl hp) a
  change _ = integralRelativeHomologyMap 4 (actualCT09WInX x d G)
    (retainedPointOriginalMaps x d G q) a
  refine comp.symm.trans ?_
  have compat {F J : C(W,X)} (e : F = J)
      (hF : MapsTo F ({q}:Set W)ᶜ ({actualCT09WInX x d G q}:Set X)ᶜ)
      (hJ : MapsTo J ({q}:Set W)ᶜ ({actualCT09WInX x d G q}:Set X)ᶜ) :
        integralRelativeHomologyMap 4 F hF a = integralRelativeHomologyMap 4 J hJ a := by
    subst J
    rfl
  exact compat r _ _

#print axioms frozen_cube_coordinate_sign_matches_actual_G
#print axioms frozen_core_post_exact
#print axioms frozen_core_local_mark_post_exact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04CanonicalRetainedFrozenChart
