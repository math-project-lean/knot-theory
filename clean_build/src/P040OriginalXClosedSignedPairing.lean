import P040OriginalXAbsoluteSignedSum
import P040DG11OriginalClosedSignedPairing

universe uRaw36
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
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

open CT09ActualPrismAbsoluteChain CT01OriginalCT08SelectedClockReceiver
open CT01ActualOutgoingAbsCoordinate
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle
open CT09SelectedNamedAbsoluteClass
open CT06IntersectionPreservation CT06OriginalCapNaturality CT06NativeCapHomology
open CT06LiteralGlobalPaddingHomotopy CT06ActualIsomorphisms
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "G" => S.completion
local notation "XX" => ActualTwoCapAttachment x d G
local notation "Y" => TopCat.of XX
open DG01 DG01.RationalCap P040DG11 P040OriginalXGeometry TE03.PureAW
variable (C : CT06Data x d n S) (D : CT09Data x d n S C)
variable (T : TopologyData d.disk) (hT : T.Conditions)


local instance : ChartedSpace E4 XX := (actualGP02 x d n S).ordinaryCharts
local instance : IsManifold 𝓘(ℝ,E4) ∞ XX := (actualGP02 x d n S).ordinaryManifold
local instance : T2Space Y := (actualGP02 x d n S).hausdorff
open P040FourOrientation

theorem originalX_surface_signed_pairing
    (X W : TopCat.{0}) [T2Space X] [T2Space W] [CompactSpace X] [CompactSpace W]
    (a : C(X,Y)) (b : C(W,Y))
    (J : ∀ p : pairCoincidences Y (surfacePairLeft (W:=W) a) (surfacePairRight (X:=X) b),
      ActualTransverseChart Y (fourPointChart (originalXPhysicalTopForm x d n S))
        (surfacePairLeft (W:=W) a) (surfacePairRight (X:=X) b) p)
    [Fintype (pairCoincidences Y (surfacePairLeft (W:=W) a) (surfacePairRight (X:=X) b))]
    (c : (awQChains X).X 2) (e : (awQChains W).X 2)
    (hc : ((awQChains X).d 2 1).hom c = 0) (he : ((awQChains W).d 2 1).hom e = 0)
    (hcSig : (HomologicalComplex.homologyMap (qPush (TopCat.ofHom a)) 2).hom
      (absoluteCycleClass X 1 c hc) = originalRationalSigmaClass x d n S C D T hT)
    (heSig : (HomologicalComplex.homologyMap (qPush (TopCat.ofHom b)) 2).hom
      (absoluteCycleClass W 1 e he) = originalRationalSigmaClass x d n S C D T hT)
    (fundamental : ∀ p : pairCoincidences Y (surfacePairLeft (W:=W) a) (surfacePairRight (X:=X) b),
      (PD06.absoluteRestriction (X × W) 4 {p.val}).hom (absoluteShuffleClass22 X W c e hc he) =
      chartPointClass 4 (J p).chart p.val (J p).point_source PD04.literalFourClass) :
    (∑ p : pairCoincidences Y (surfacePairLeft (W:=W) a) (surfacePairRight (X:=X) b),
      (SignType.sign (LinearMap.det (J p).derivative.toLinearMap) : ℤ) : ℤ) =
      NE02.ct09SelfIntersection x d n S C D T hT := by
  have hs := originalX_absolute_signed_sum x d n S (surfacePairLeft (W:=W) a)
    (surfacePairRight (X:=X) b) J (absoluteShuffleClass22 X W c e hc he) fundamental
  have hnat := absoluteShuffleClass22_natural (TopCat.ofHom a) (TopCat.ofHom b) c e hc he
  change (HomologicalComplex.homologyMap
    (qPush (TopCat.ofHom (orderedPairMap (surfacePairLeft (W:=W) a) (surfacePairRight (X:=X) b)))) 4).hom
      (absoluteShuffleClass22 X W c e hc he) = _ at hnat
  rw [hnat] at hs
  have hc' := (absoluteCycleClass_push (TopCat.ofHom a) 1 c hc).symm.trans hcSig
  have he' := (absoluteCycleClass_push (TopCat.ofHom b) 1 e he).symm.trans heSig
  have hp := originalXAmbientThom_surface_pairing x d n S C D T hT
    (((originalChainPush (TopCat.ofHom a)).f 2).hom c)
    (((originalChainPush (TopCat.ofHom b)).f 2).hom e)
    (absolute_push_closed (TopCat.ofHom a) 1 c hc) (absolute_push_closed (TopCat.ofHom b) 1 e he) hc' he'
  exact_mod_cast hs.symm.trans hp

#print axioms originalX_surface_signed_pairing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
