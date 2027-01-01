import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import SliceGreen036
import CoordinateSymbol
import AddedMove
import NorthFrame036
import ClosedCoreDiagonal
import StereoSlope036
import PeriodExact036
import PeriodSum036
import PositiveChart036
import RationalAbs036
import TwoLog036
import MiddleSign036
import RationalReps036
import CastRead036
import RawTests036
import ThomSign036
import ChainSupport036
import ConeRegularSite036
import SurfaceMarks036
import TopAdditive036
import FinitePositive036
import CoherentSign036
import LiftIndependence036
import SmallPrism036
import PrismAffine036
import VolumeWitness036
import TestDensity036
import PairRepresentative036
import SquareRead036
import SegmentEdge036
import TestStokes036
import NativeDifferential036
import NativeStokes036
import GaussDegree036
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

open KnotHolonomy.Handoff20261011 IntegralHurewiczSphereOutwardAtlas IntegralHurewiczSphereSouthChart IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation IntegralHurewiczSphereChartCoherence IntegralHurewiczSphereHalfTurn
open KnotHolonomy.Dots.SharedGeometry
open P040Sphere P040MP07
open scoped RealInnerProductSpace
local notation "Sph" => (↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))


def slopeSign (p : Sph) : ℝ := if sphereChartIndex p then -1 else 1

theorem slope_ne (p : Sph) : slopeSign p = 1 ∨ slopeSign p = -1 := by
  unfold slopeSign; split <;> simp

theorem pole_read (x p : Sph) (b : Bool) (v : ℂ) (hv : x.val = poleModel b v) :
    (spherePositiveChart p) x = stereoValue b (slopeSign p) v := by
  let k := sphereChartIndex p
  change spherePositiveCoordinates ((sphereOutwardAtlasZ k) x) = stereoValue b
    (if k then (-1 : ℝ) else 1) v
  have ht : (sphereHalfTurnZ x).val =
      !₂[x.val 0,-x.val 1,-x.val 2] := rfl
  apply (WithLp.ext_iff 2).mpr
  funext j
  cases k
  · have h := north_coords x j
    change (spherePositiveCoordinates (northStereographicZ x)) j = _
    rw [h,hv]
    fin_cases j <;> simp [stereoValue]
  · change (spherePositiveCoordinates (northStereographicZ (sphereHalfTurnZ x))) j = _
    have h := north_coords (sphereHalfTurnZ x) j
    rw [h,ht,hv]
    fin_cases j <;> simp [stereoValue]

#print axioms slopeSign
#print axioms slope_ne
#print axioms pole_read
end Knot036.Membrane
end
