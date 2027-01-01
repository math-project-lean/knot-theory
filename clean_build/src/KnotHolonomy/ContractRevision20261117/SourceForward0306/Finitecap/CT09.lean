import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT06
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT08
import CT09SelectedNamedAbsoluteClass
import P027CT09Boundary

noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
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
open CT01ActualOutgoingAbsCoordinate CT01LiteralIntegralRationalAbsolute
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


local notation "WW" => GlobalBlowup d.disk
local notation "VV" => ambientCapsOpen x d G
local notation "UU" => ambientRetainedOpen x d G
local notation "KK" => actual_CT01Data x d G

namespace CT09Packet

/-- The literal normalized rational class selected from the already verified
positive CT08 packet, on the original CT01 clock. -/
def selectedClass : AbsoluteH YS 2 :=
  Classical.choose (Classical.choose_spec (actual_CT08Data_fromRaw x d n S).positiveCappings).2

/-- The capping family is the one paired with this exact positive class. -/
theorem selectedFamily :
    LiteralCT08SelectedClockCappingFamily x d G (KK).clock (selectedClass x d n S) := by
  exact (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (actual_CT08Data_fromRaw x d n S).positiveCappings).2)).2.2

/-- Both original choices in h_s are fixed, including its original boundary-
supported remainder. No replacement representative or boundary is selected. -/
def OriginalHs : Prop :=
  ∀ (T : TopologyData d.disk) (hT : T.Conditions),
    let hs := hT.2.2.2
    let cW := Classical.choose hs
    let bW := Classical.choose (Classical.choose_spec hs).2
    RepresentsH2 cW T.surface ∧
    SupportedIn 2 (AmbientBoundary d.disk)
      ((push (globalProperTransform d.disk)).f 2 T.sourceCycle - cW -
        (chains WW).d 3 2 bW)

/-- The same bW appears in the actual retained, signed capping comparison. -/
def RetainedHs : Prop :=
  ∀ (T : TopologyData d.disk) (hT : T.Conditions)
      (pi po : (chains (originalSurfacePortion x d G)).X 2),
    SupportedIn 2 (Set.range (exactCT08IncomingClock x d G (KK).clock)) pi →
    SupportedIn 2 (Set.range (outgoingOriginalCylinder x d G (KK).clock)) po →
    let hs := hT.2.2.2
    let cW := Classical.choose hs
    let bW := Classical.choose (Classical.choose_spec hs).2
    ∃ boundaryCorrection : (chains (AmbientBoundary d.disk)).X 2,
      RepresentsH2 cW T.surface ∧
      (push (actualCT09RetainedToW x d G)).f 2
          ((push (exactCT08CoreLift x d G)).f 2 T.sourceCycle + pi + po) =
        cW + (chains WW).d 3 2 bW +
          (push (singularSubspaceInclusion (AmbientBoundary d.disk))).f 2 boundaryCorrection

/-- Integral vanishing for the actual two cap opens. -/
def CapsH2 : Prop :=
  letI := actualAmbientTopology x d G
  IsZero (ModuleCat.of ℤ (integralSingularHomology 2 VV))

/-- Integral H1 vanishing for the actual retained/cap overlap (two S3 collars). -/
def OverlapH1 : Prop :=
  letI := actualAmbientTopology x d G
  IsZero (ModuleCat.of ℤ (integralSingularHomology 1 ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G)))

/-- A closed actual cap-supported residual is the boundary of an actual
integral cap 3-chain. This retains the geometric cancellation used in r420. -/
def CapResidualBounds : Prop :=
  letI := actualAmbientTopology x d G
  ∀ e : (chains VV).X 2,
    (chains XX).d 2 1 ((push (singularSubspaceInclusion VV)).f 2 e) = 0 →
    ∃ b : (chains VV).X 3, (chains VV).d 3 2 b = e

/-- The original r420 comparison is retained at chain level for the same
selected clock and its actual incoming and outgoing signed cap pieces. -/
def AbsoluteChainComparison : Prop :=
  ∀ (T : TopologyData d.disk) (hT : T.Conditions)
      (pi po : (chains (originalSurfacePortion x d G)).X 2)
      (a b : (chains Circle).X 1)
      (inc : (chains physicalIncomingDisk).X 2)
      (out : (chains (outgoingParameterOpen x d)).X 2),
    SupportedIn 2 (Set.range (exactCT08IncomingClock x d G (KK).clock)) pi →
    SupportedIn 2 (Set.range (outgoingOriginalCylinder x d G (KK).clock)) po →
    letI := actualAmbientTopology x d G
    let r := (push (exactCT08CoreLift x d G)).f 2 T.sourceCycle + pi + po
    let Z := (push (retainedMap x d G)).f 2 r +
      (push (incomingMap x d G)).f 2 inc - (push (physicalCapMap x d G)).f 2 out
    (chains YS).d 2 1 Z = 0 →
    (chains YS).d 2 1 ((push (retainedMap x d G)).f 2 r) =
      (push ((incomingMap x d G).comp (originalIncomingAngleSeam x d (KK).clock))).f 1 a +
      (push ((physicalCapMap x d G).comp (outgoingSeam x d G (KK).clock))).f 1 b →
    ∃ bTotal : (chains XX).X 3,
      (push (actualCT09SigmaInX x d G)).f 2 Z =
        (push (literalOriginalWToX x d G)).f 2 (Classical.choose hT.2.2.2) +
        (chains XX).d 3 2 bTotal

/-- Literal integral class and its original Q_X self-pairing. The rational
class is the fixed positive CT08 choice, rather than an arbitrary witness. -/
def SurfaceMatch (C : CT06Data x d n S) : Prop :=
  ∀ (T : TopologyData d.disk) (hT : T.Conditions),
    letI := actualAmbientTopology x d G
    ∃ (Z : (chains YS).X 2) (hZ : (chains YS).d 2 1 Z = 0),
      (integerToRationalAbsoluteH YS 2).hom
          (classOfActualClosedTwoChain x d G Z hZ) = selectedClass x d n S ∧
      integralSingularHomologyMap 2 (actualCT09SigmaInX x d G)
          (classOfActualClosedTwoChain x d G Z hZ) =
        integralSingularHomologyMap 2 (literalOriginalWToX x d G) T.surface ∧
      ((rationalHomology 2).map
          (qPush (TopCat.ofHom (actualCT09SigmaInX x d G)))).hom (selectedClass x d n S) =
        (integerToRationalAbsoluteH XX 2).hom
          (integralSingularHomologyMap 2 (literalOriginalWToX x d G) T.surface) ∧
      C.form T hT
          (integralSingularHomologyMap 2 (actualCT09SigmaInX x d G)
            (classOfActualClosedTwoChain x d G Z hZ))
          (integralSingularHomologyMap 2 (actualCT09SigmaInX x d G)
            (classOfActualClosedTwoChain x d G Z hZ)) =
        T.pairing T.surface T.surface

end CT09Packet

/-- Full original CT09 provider. Its typed predecessor is the exact CT06
provider. The original cW, bW, selected CT08 clock/class, cap cancellation,
integral comparison and intrinsic Q_X are all retained. -/
structure CT09Data (C : CT06Data x d n S) where
  original_hs : CT09Packet.OriginalHs x d
  retained_hs : CT09Packet.RetainedHs x d n S
  caps_h2_zero : CT09Packet.CapsH2 x d n S
  overlap_h1_zero : CT09Packet.OverlapH1 x d n S
  cap_residual_bounds : CT09Packet.CapResidualBounds x d n S
  absolute_chain_comparison : CT09Packet.AbsoluteChainComparison x d n S
  surface_match : CT09Packet.SurfaceMatch x d n S C

/-- Construction reuses the checked r420 chain proof and selected positive
CT08 packet, then actually calls the provided original CT06 pairing theorem. -/
def actual_CT09Data (C : CT06Data x d n S) : CT09Data x d n S C := by
  refine {
    original_hs := ?_
    retained_hs := ?_
    caps_h2_zero := ?_
    overlap_h1_zero := ?_
    cap_residual_bounds := ?_
    absolute_chain_comparison := ?_
    surface_match := ?_
  }
  · intro T hT
    exact ⟨(Classical.choose_spec hT.2.2.2).1,
      Classical.choose_spec (Classical.choose_spec hT.2.2.2).2⟩
  · intro T hT pi po hi ho
    exact actual_CT09_fixed_hs_capping_chain_comparison x d G T hT.2.2.2 (KK).clock pi po hi ho
  · exact actual_CT01_ambient_caps_positive_integral_zero x d G 2 (by decide)
  · exact actual_CT01_ambient_overlap_low_integral_zero x d G KK 1 (by decide) (by decide)
  · intro e he
    exact actual_CT09_closed_ambient_cap_residual_bounds x d G e he
  · intro T hT pi po a b inc out hi ho
    exact actual_CT09_original_absolute_chain_comparison x d G T hT.2.2.2
      (KK).clock pi po a b inc out hi ho
  · intro T hT
    letI := actualAmbientTopology x d G
    obtain ⟨Z,hZ,hr,hi,hq⟩ :=
      actual_CT09_selected_CT08_actual_absolute_class x d G T hT.2.2.2 hT.2.1
        (KK).clock (CT09Packet.selectedClass x d n S) (CT09Packet.selectedFamily x d n S)
    rw [P027CT09Boundary.actual_CT09_CT06_literal_inclusion x d n S] at hi hq
    refine ⟨Z,hZ,hr,hi,hq,?_⟩
    rw [hi]
    exact C.pairing_preservation T hT T.surface T.surface

/-- The canonical P031 specialization consumes the verified CP015 CT06
output, on the identical original positive fundamental class and T/hT. -/
def actual_CT09Data_fromRaw :
    CT09Data x d n S (actual_CT06Data_fromRaw x d n S) :=
  actual_CT09Data x d n S (actual_CT06Data_fromRaw x d n S)

namespace CT09Data
variable {x d n S} {C : CT06Data x d n S} (D : CT09Data x d n S C)

/-- The integral closed cycle selected from the same fixed positive family. -/
def surfaceCycle (T : TopologyData d.disk) (hT : T.Conditions) :
    (chains (OriginalSigma x d S.completion)).X 2 :=
  Classical.choose (D.surface_match T hT)

def surfaceCycle_closed (T : TopologyData d.disk) (hT : T.Conditions) :
    (chains (OriginalSigma x d S.completion)).d 2 1 (D.surfaceCycle T hT) = 0 :=
  Classical.choose (Classical.choose_spec (D.surface_match T hT))

/-- The actual original integral surface class, before its literal inclusion. -/
def integralSurface (T : TopologyData d.disk) (hT : T.Conditions) :
    integralSingularHomology 2 (OriginalSigma x d S.completion) :=
  classOfActualClosedTwoChain x d S.completion (D.surfaceCycle T hT) (D.surfaceCycle_closed T hT)

theorem integralSurface_coefficient (T : TopologyData d.disk) (hT : T.Conditions) :
    (integerToRationalAbsoluteH (OriginalSigma x d S.completion) 2).hom
        (D.integralSurface T hT) = CT09Packet.selectedClass x d n S :=
  (Classical.choose_spec (Classical.choose_spec (D.surface_match T hT))).1

theorem integralSurface_image (T : TopologyData d.disk) (hT : T.Conditions) :
    letI := actualAmbientTopology x d S.completion
    integralSingularHomologyMap 2 (actualCT09SigmaInX x d S.completion) (D.integralSurface T hT) =
      integralSingularHomologyMap 2 (literalOriginalWToX x d S.completion) T.surface :=
  (Classical.choose_spec (Classical.choose_spec (D.surface_match T hT))).2.1

theorem integralSurface_self_pairing (T : TopologyData d.disk) (hT : T.Conditions) :
    letI := actualAmbientTopology x d S.completion
    let sigma := integralSingularHomologyMap 2 (actualCT09SigmaInX x d S.completion)
      (D.integralSurface T hT)
    C.form T hT sigma sigma = T.pairing T.surface T.surface :=
  (Classical.choose_spec (Classical.choose_spec (D.surface_match T hT))).2.2.2

end CT09Data

#print axioms CT09Packet.selectedClass
#print axioms CT09Packet.selectedFamily
#print axioms actual_CT09Data
#print axioms actual_CT09Data_fromRaw
end KnotHolonomy.ContractRevision20261117.SourceForward0306
