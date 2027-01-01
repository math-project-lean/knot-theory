import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import EvalT036
import TwoGauge036
import AbsRead036
import MiddleTrace036
import TopLine036
import SquareLaws036
import TraceInduction036
import PrismLifts036
import OffEvaluation036
import SplitTop036
import RelativeSpan036
import LiftCycle036
import ExtendScalar036
import CompactSimplex036
import ExceptionalSquare036
import PathCochain036
import FlatOneForm036
import SignAt036
import FlatTwoForm036
import BilateralDisk036
import WeakClosure036
import GlobalGerm036
import LegSlide036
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

open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open SourceOriginalCubeModelClass001
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {p q : CapSurface x}
    (γ : Path p p) (η : Path q q) (b c : Bool)

def coneDiff : C(E4,E4) :=
  (capActualSmallDifference x d γ η b c).comp ⟨complexStandardCoordinates.symm,complexStandardCoordinates.symm.continuous⟩

theorem coneDiff_read (v : E4) :
    coneDiff x d γ η b c v =
      (capActualSmallDifference x d γ η b c).toFun (leftC v,rightC v) := by
  rw [leftC_apply,rightC_apply]
  rfl

theorem coneDiff_avoid : MapsTo (coneDiff x d γ η b c) {(0:E4)}ᶜ {(0:E4)}ᶜ := by
  intro v hv h
  have hz : complexStandardCoordinates.symm v = 0 :=
    (capActualSmallDifference_zero_iff x d γ η b c _).mp h
  have hz0 : complexStandardCoordinates.symm (0:E4) = 0 := rfl
  exact hv (complexStandardCoordinates.symm.injective (hz.trans hz0.symm))

theorem coneDiff_sign (h : ActualPairingRealizationGoal) :
    supportMap coeff 4 {0} {0} (coneDiff x d γ η b c)
      (coneDiff_avoid x d γ η b c) unitFour =
        (↑(capSignedSourceForm x (!c) (loopClassZ γ) (loopClassZ η)) : ℚ) • unitFour := by
  let M := ambientFourPuncturedPair.singularHomology rationalCoefficient 4
  let H : M →ₗ[ℚ] M := (TopPair.singularHomologyMap
    (complexStandardPairIso.inv ≫ capActualSmallDifferencePair x d γ η b c) rationalCoefficient 4).hom
  let a := (↑(capSignedSourceForm x (!c) (loopClassZ γ) (loopClassZ η)) : ℚ)
  have he : H originalAmbientCubeFourClassQ = a • originalAmbientCubeFourClassQ := by
    unfold H
    rw [TopPair.singularHomologyMap_comp]
    exact small_degree x d h γ η b c
  have hall (u : M) : H u = a • u := by
    rw [originalCubeFourClassQ_spans u,map_smul,he,smul_comm]
  exact hall unitFour

#print axioms coneDiff
#print axioms coneDiff_read
#print axioms coneDiff_avoid
#print axioms coneDiff_sign
end Knot036.Membrane
end
