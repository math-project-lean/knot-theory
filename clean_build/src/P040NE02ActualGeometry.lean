import P040NE02PositiveNormalJet
import P040NE02DiagonalGraph
import P040OriginalXAbsoluteSignedSum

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040NE02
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
local notation "YS" => OriginalSigma x d G


open Geometry.GG02 SourceCapBranchedCarrier
local instance : ChartedSpace E2 YS := originalSigmaChartedSpace x d S.completion
local instance : IsManifold (𝓡 2) ∞ YS := (GP031067.actual_closed_surface_law x d n S).2.1

variable (hn : 0 < n) (D7 : GG07Data x d n S hn)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D5 : GG05Data x d n S hn g D7.charts.beta)


open P040DG11 PD05 P040SigmaModel P040OriginalXGeometry P040FourOrientation
local notation "A" => TE09ActualNormal.normalAtlas x d n S hn D7
local instance : T2Space YS := GP031054.originalSigmaHausdorff x d S.completion
local instance : CompactSpace YS := (GP031067.actual_closed_surface_law x d n S).1
local instance : ChartedSpace E4 XX := (actualGP02 x d n S).ordinaryCharts
local instance : IsManifold (𝓡 4) ∞ XX := (actualGP02 x d n S).ordinaryManifold
local instance : T2Space XX := (actualGP02 x d n S).hausdorff

def diagonalPairLeft : C(YS × YS,originalXTop x d n S) :=
  ⟨fun q => actualCT09SigmaInX x d S.completion q.1,
    (actualCT09SigmaInX x d S.completion).continuous.comp continuous_fst⟩

def diagonalPairRight : C(YS × YS,originalXTop x d n S) :=
  ⟨fun q => diagonalGraph x d n S hn D7 g D5 q.2,
    (diagonalGraph x d n S hn D7 g D5).continuous.comp continuous_snd⟩

def diagonalCoincidences : Set (YS × YS) :=
  pairCoincidences (originalXTop x d n S) (diagonalPairLeft x d n S)
    (diagonalPairRight x d n S hn D7 g D5)

theorem diagonalCoincidences_iff (q : YS × YS) :
    q ∈ diagonalCoincidences x d n S hn D7 g D5 ↔
      q.1 = q.2 ∧ q.1 ∈ (TE09.actual x d n S hn D7).2.zeros := by
  change q.1.val = diagonalGraph x d n S hn D7 g D5 q.2 ↔ _
  constructor
  · intro h
    have hh := (diagonalGraph_hits x d n S hn D7 g D5 q.2 q.1).mp h.symm
    exact ⟨hh.1.symm,hh.2⟩
  · intro h
    exact ((diagonalGraph_hits x d n S hn D7 g D5 q.2 q.1).mpr ⟨h.1.symm,h.2⟩).symm

def coincidenceOldZero (p : diagonalCoincidences x d n S hn D7 g D5) :
    (TE09.actual x d n S hn D7).2.Z :=
  ⟨p.val.1, ((TE09.actual x d n S hn D7).2.mem_zeros p.val.1).mp
    ((diagonalCoincidences_iff x d n S hn D7 g D5 p.val).mp p.property).2⟩

theorem coincidenceOldZero_point (p : diagonalCoincidences x d n S hn D7 g D5) :
    p.val = ((coincidenceOldZero x d n S hn D7 g D5 p).val,
      (coincidenceOldZero x d n S hn D7 g D5 p).val) := by
  apply Prod.ext
  · rfl
  · exact ((diagonalCoincidences_iff x d n S hn D7 g D5 p.val).mp p.property).1.symm

def oldZeroCoincidence (y : (TE09.actual x d n S hn D7).2.Z) :
    diagonalCoincidences x d n S hn D7 g D5 :=
  ⟨(y.val,y.val),(diagonalCoincidences_iff x d n S hn D7 g D5 _).mpr
    ⟨rfl,((TE09.actual x d n S hn D7).2.mem_zeros y.val).mpr y.property⟩⟩

def diagonalCoincidencesEquiv :
    diagonalCoincidences x d n S hn D7 g D5 ≃ (TE09.actual x d n S hn D7).2.Z where
  toFun := coincidenceOldZero x d n S hn D7 g D5
  invFun := oldZeroCoincidence x d n S hn D7 g D5
  left_inv p := Subtype.ext (coincidenceOldZero_point x d n S hn D7 g D5 p).symm
  right_inv y := Subtype.ext rfl

def diagonalTransverseChart (p : diagonalCoincidences x d n S hn D7 g D5) :
    ActualTransverseChart (originalXTop x d n S)
      (fourPointChart (originalXPhysicalTopForm x d n S))
      (diagonalPairLeft x d n S) (diagonalPairRight x d n S hn D7 g D5) p := by
  let y := coincidenceOldZero x d n S hn D7 g D5 p
  let r := (diagonalGraphScale x d n S hn D7 g D5).val
  let b := diagonalZeroBalls x d n S hn D7 g D5 y
  have hp : p.val = (y.val,y.val) := coincidenceOldZero_point x d n S hn D7 g D5 p
  refine {
    chart := zeroBallSourceChart x d n S hn D7 g D5 r y b
    point_source := ?_
    centered := ?_
    derivative := zeroBallPositiveDerivative x d n S hn D7 g D5 r y b
    has_derivative := ?_ }
  · rw [hp]
    exact zeroBallSourceChart_mem x d n S hn D7 g D5 r y b
  · rw [hp]
    exact zeroBallSourceChart_zero x d n S hn D7 g D5 r y b
  · exact zeroBallPositiveNormal_hasFDerivAt x d n S hn D7 g D5 r y b

#print axioms diagonalCoincidencesEquiv
#print axioms diagonalTransverseChart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040NE02
