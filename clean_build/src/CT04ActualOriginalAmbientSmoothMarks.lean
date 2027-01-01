import CT04ActualRetainedSmoothMarkWindows
import CT04ActualGP02CenteredMarkCompatibility
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 90000
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualOriginalAmbientSmoothMarks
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


open Metric Filter
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open CT04ExactActualXChartPropagation CT04ActualGP02MarkPatchGlue
open CT04ActualRetainedSmoothMarkWindows CT04ActualGP02CenteredMarkCompatibility
open CT01IntegralPhysicalChartCompatibility CT01ActualSmoothChartOverlap
local notation "I4" => 𝓘(ℝ,E4)
set_option linter.unusedSectionVars false

section Mark
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E4 Y] [IsManifold I4 ∞ Y] [T2Space Y]
variable (R : E4 ≃L[ℝ] E4)
variable (O : SmoothOrientation (n:=4) Y)

def actualPositiveSmoothPointChart (p : Y) : OpenPartialHomeomorph Y E4 :=
  correctedActualFourChart p (actualSmoothFourCorrection R O p)

theorem actualPositiveSmoothPointChart_source (p : Y) :
    p ∈ (actualPositiveSmoothPointChart R O p).source := by
  rw [actualPositiveSmoothPointChart,correctedActualFourChart_source]
  exact mem_chart_source _ _

/-- The independent integral class specified by the actual smooth form,
via excision in an orientation-positive chart centered at this exact point. -/
def actualSmoothNativeFourMark (p : Y) : integralLocalHomology 4 p :=
  (actualNativeChartAtPointEquiv (actualPositiveSmoothPointChart R O p) p
    (actualPositiveSmoothPointChart_source R O p)).symm actualOriginalCubeFourLocalClass

end Mark

section Original
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
variable (R : E4 ≃L[ℝ] E4)

/-- On the actual ambient carrier before capping, this mark is made
from the original G smooth top form, not from any fundamental cycle. -/
def actualOriginalAmbientIndependentSmoothMark (p : Completion.Ambient d.disk) :
    integralLocalHomology 4 p := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  exact actualSmoothNativeFourMark R G.ambientOrientation p

end Original

#print axioms actualPositiveSmoothPointChart_source
#print axioms actualSmoothNativeFourMark
#print axioms actualOriginalAmbientIndependentSmoothMark
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualOriginalAmbientSmoothMarks
