import CT01OriginalSignedCT08CycleConstruction
import CT01OriginalOutgoingPositiveIntegralFill
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set CategoryTheory Manifold DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSignedCT08SameCutCycle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01OriginalClockPrismLocalization CT01OriginalRetainedSignedSuppliers CT01OriginalIncomingExactSeamFill
open CT01OriginalRetainedCylinderRestriction CT01OriginalSourceIntegralAnnulusStrip CT01OriginalSourceIntegralAnnulusEnds
open CT01OriginalGivenAnnulusPositiveAngularEndpoint CT01OriginalSignedCT08PositivePointedClass
open CT01OriginalIntegralClockRectangle CT01OriginalOutgoingPointedProduct CT01ActualRetainedClockAngleSquare
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "R" => originalSurfacePortion x d G
local notation "M" => PuncturedSource d.disk
local notation "O" => outgoingParameterOpen x d
local notation "B" => unitInterval × Circle
open SourceActualCapIntrinsicCollar
open CT01OriginalSignedCT08CycleConstruction CT01OriginalOutgoingPositiveIntegralFill

/-- The two native cap fills and pointed positive representative on one and
the same original cut. No outgoing fill is assumed. -/
theorem original_CT08_same_cut_closed_and_positive_pointed
    (t ti : T) (ht : t.val < capCollarWidth x d) (η : ℝ) (hη : 0 < η) (hlt : η<t.val)
    (z : (chains M).X 2) (hz : SourceFundamentalCycle d.disk z)
    (p : M) (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    ∃ a b : (chains Circle).X 1,
      (chains Circle).d 1 0 a = 0 ∧ (chains Circle).d 1 0 b = 0 ∧
      (chains M).d 2 1 z =
        (push (sourceAnnulusSlice d.disk 0)).f 1 a + (push (sourceAnnulusSlice d.disk 1)).f 1 b ∧
      ∃ Pi Po : (chains B).X 2, ∃ i : (chains physicalIncomingDisk).X 2, ∃ o : (chains O).X 2,
        (chains B).d 2 1 Pi = (push (prismEnd 1)).f 1 a - (push (prismEnd 0)).f 1 a ∧
        (chains B).d 2 1 Po = (push (prismEnd 1)).f 1 b - (push (prismEnd 0)).f 1 b ∧
        (chains physicalIncomingDisk).d 2 1 i = -(push (originalIncomingAngleSeam x d ti)).f 1 a ∧
        (chains O).d 2 1 o = (push (outgoingSeam x d G t)).f 1 b ∧
        let r := (push (exactCT08CoreLift x d G)).f 2 z +
          (push (exactCT08IncomingClock x d G ti)).f 2 Pi + (push (outgoingOriginalCylinder x d G t)).f 2 Po
        let Z := (push (retainedMap x d G)).f 2 r + (push (incomingMap x d G)).f 2 i -
          (push (physicalCapMap x d G)).f 2 o
        let q := outwardBand x d G t η hη hlt (bandMidClock,bandAnglePoint)
        let A : Set Y := ({q} : Set Y)ᶜ
        let F := (retainedMap x d G).comp (outgoingRetainedSquare x d G t η hη hlt)
        (chains Y).d 2 1 Z = 0 ∧
        ∃ U : (chains Y).X 3, ∃ V : (chains (↥A)).X 2,
          Z - rectangleZ F = (chains Y).d 3 2 U + (push (subtypeInclusion A)).f 2 V := by
  obtain ⟨oPlus,hPlus⟩ := originalOutgoingTrimPositiveIntegralFill x d G t ht
  exact original_given_CT08_closed_cycle_of_actual_positive_outgoing
    x d G t ti η hη hlt z hz p hp oPlus hPlus

#print axioms original_CT08_same_cut_closed_and_positive_pointed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSignedCT08SameCutCycle
