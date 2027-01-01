import SC25CanonicalInteriorSign
import SC25CanonicalClassIdentification
import MakeScalar036
import ThreeTest036
import P040MP07SignedPairing
import StarSlots036
import RetainedLift
import VerticalPart036
import FlatSourceMatch036
import GradientReading036
import FlatClosedSourceFrame036
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import TargetReading036
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import FlatClosedTargetFrame036
import FlatBothSlices036
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Knot036.Membrane
open CategoryTheory CategoryTheory.Limits Topology Set Function
open scoped BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open KnotHolonomy.ProofContracts20261013.Classical
open DifferentialGeometry.Topology
open SourceCapBranchedCarrier SourceActualCapNormalCharts
open SourceCapFiniteLocalNormal SourceCapFiniteRepresentativeLocation SourceCapAngularSphereClass
open SourceCapSmallConePair SourceCapSignedGaussPairing001 SourcePinchedMayerNaturality001
open SourceOriginalCircleTorus001 SourceOriginalRationalTorus001
open SourceIntegralChainQInterface001 SourceOriginalClockProduct001
open SourceOriginalCubeFourClass001 SourceOriginalCubeMayerEvaluation001
open SourceOriginalCubeComplexEvaluation001 SourceAmbientLocalToSphereIso001
open SourceOriginalCubeSphereNormalization001 SourceSquarePositiveClockBoundary001
open SourceCapRawChartPair SourceSphereMembraneCycle001

open KnotHolonomy.Dots.SharedGeometry P040MP07 P040DG11 P040DG11.Coefficient DG01 DG01.RationalCap PD05 PD06 P040DG03 P040DG06 DG07 Metric

theorem norm_same {X : Type} [TopologicalSpace X] [T2Space X]
    (a b : OpenPartialHomeomorph X E4) (q : X) (ha : q ∈ a.source) (hb : q ∈ b.source)
    (he : physicalChartToZero 4 a q ha = physicalChartToZero 4 b q hb) :
    chartPointClass 4 a q ha PD04.literalFourClass = chartPointClass 4 b q hb PD04.literalFourClass := by
  let A := actualPhysicalChartNormalizingIso 4 a q ha
  let B := actualPhysicalChartNormalizingIso 4 b q hb
  have eq : A.hom.hom = B.hom.hom :=
    (actualPhysicalChartNormalizingIso_hom 4 a q ha).trans
      (he.trans (actualPhysicalChartNormalizingIso_hom 4 b q hb).symm)
  have ei : A.inv.hom PD04.literalFourClass = B.inv.hom PD04.literalFourClass := by
    apply A.toLinearEquiv.injective
    change A.hom.hom _ = A.hom.hom _
    rw [eq]
    exact ((congrArg (fun f => f (A.inv.hom PD04.literalFourClass)) eq.symm).trans
      (ConcreteCategory.congr_hom A.inv_hom_id _)).trans
        (ConcreteCategory.congr_hom B.inv_hom_id _).symm
  exact congrArg (integerToRationalRelativeH ({q}ᶜ) 4).hom ei

#print axioms norm_same
end Knot036.Membrane
end
