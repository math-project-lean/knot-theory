import P040OriginalXRationalReceiver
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

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "G" => S.completion
local notation "XX" => ActualTwoCapAttachment x d G
local notation "YS" => OriginalSigma x d G

open DG01 DG01.RationalCap

lemma homologyCoefficientMap_restrict (Y : TopCat.{0}) (k : ℕ) (A : Set Y)
    (c : (intChains Y).homology k) :
    (HomologicalComplex.homologyMap (qSubsetπ A) k).hom ((homologyCoefficientMap Y k).hom c) =
      (integerToRationalRelativeH A k).hom (integralAbsoluteToRelative k A c) := by
  let H := integerHomology k
  have hn := congrArg H.map (rationalizeRelative_proj A)
  simp only [Functor.map_comp] at hn
  have he : HomologicalComplex.homologyMap (integralRelativeChainSequence A).g k ≫
      integerToRationalRelativeH A k =
        homologyCoefficientMap Y k ≫ asIntegerModule.map
          (HomologicalComplex.homologyMap (qSubsetπ A) k) := by
    change H.map _ ≫ H.map _ ≫ _ = (H.map _ ≫ _) ≫ _
    rw [←Category.assoc,hn,Category.assoc,Category.assoc]
    exact congrArg (fun t => H.map (basisCoefficientChain Y) ≫ t)
      ((asIntegerHomologyNat k).hom.naturality (qSubsetπ A))
  exact (ConcreteCategory.congr_hom he c).symm

def originalRationalPositiveClass : (awQChains (TopCat.of XX)).homology 4 :=
  (homologyCoefficientMap (TopCat.of XX) 4).hom (CT06OriginalPositiveClass x d n S)

theorem originalRationalPositiveClass_point (C : CT06Data x d n S)
    (T : TopologyData d.disk) (hT : T.Conditions) (p : XX) :
    (CT01LiteralIntegralRationalAbsolute.absoluteRestriction 4 ({p} : Set XX)).hom
      (originalRationalPositiveClass x d n S) =
        (integerToRationalRelativeH ({p}ᶜ : Set XX) 4).hom
          (CT04ActualOriginalXGP02Positive.actualOriginalGP02PhysicalNativeMark x d G p) := by
  exact (homologyCoefficientMap_restrict (TopCat.of XX) 4 ({p}ᶜ : Set XX)
    (CT06OriginalPositiveClass x d n S)).trans
      (congrArg (integerToRationalRelativeH ({p}ᶜ : Set XX) 4).hom (C.positive T hT p))

#print axioms homologyCoefficientMap_restrict
#print axioms originalRationalPositiveClass_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
