import CT04ActualCapAbsoluteDetection
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT05
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04CanonicalCapRelativeH4Excision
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

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "ActualX" => ActualTwoCapAttachment x d G
local notation "W" => GlobalBlowup d.disk
local notation "J" => AmbientBoundary d.disk
local notation "Piece" => capAttachmentOriginalPiece x d G


open CT04ActualInteriorPunctureAvoidance
local notation "V" => ambientCapsOpen x d G


open CT05OriginalWPairIso CT05NativeCompactChain CT05ActualOpenRelativeSmall CT05Packet
local notation "U" => ambientRetainedOpen x d G
private abbrev Z4 := ModuleCat.of ℤ (ULift.{0} ℤ)

/-- On precisely the actual CT05 morphism, integral relative H4
is an isomorphism. Its three exact factors are the original positive seam
pair homeomorphism, actual compact-core chain homotopy equivalence and
native open excision. No comparison is based on rank or on a double. -/
theorem actual_CT04_canonical_cap_relative_h4_excision (K : CT01Data x d G) :
    IsIso (TopPair.singularHomologyMap (actualCT05Data x d G K).relativeExcision Z4 4) := by
  let A := (originalWPositiveSeamPairIso x d G K.clock).hom
  let B := actualCT05CompactPairInclusion x d G K.clock
  let C := TopPair.excisionMap (X := TopCat.of ActualX) U V
  let : IsIso A := inferInstanceAs (IsIso (originalWPositiveSeamPairIso x d G K.clock).hom)
  let : IsIso (TopPair.singularHomologyMap A Z4 4) := by
    let F := (TopPair.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj Z4
    let HF := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 4
    change IsIso (HF.map (F.map A))
    infer_instance
  let H := actualCT05CompactRelativeChainEquiv x d G K.clock
  let : QuasiIso H.hom := H.quasiIso_hom
  let : IsIso (HomologicalComplex.homologyMap H.hom 4) := inferInstance
  let : IsIso (TopPair.singularHomologyMap B Z4 4) :=
    inferInstanceAs (IsIso (HomologicalComplex.homologyMap H.hom 4))
  let : IsIso (TopPair.singularHomologyMap C Z4 4) :=
    actualCT05_open_pair_integral_homology_excision x d G K 4
  change IsIso (TopPair.singularHomologyMap (A ≫ B ≫ C) Z4 4)
  simp only [TopPair.singularHomologyMap_comp]
  infer_instance

#print axioms actual_CT04_canonical_cap_relative_h4_excision
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04CanonicalCapRelativeH4Excision
