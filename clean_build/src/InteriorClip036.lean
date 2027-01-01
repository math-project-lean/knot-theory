import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import SliceGreen036
import CoordinateSymbol
import AddedMove
import AlignNorm036
import SignedGerm036
import InteriorPoint036
import ComposeGerms036
import ClosedCoreDiagonal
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
import LegGeometry036
import PolarSlide036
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

open KnotHolonomy.Dots.SharedGeometry P040MP07 P040DG11 P040DG11.Coefficient DG01 DG01.RationalCap PD05 PD06 P040DG03 P040DG06 DG07 Metric

open GC01 SC25
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Y₀" => (doubleTop x d n hn)
local notation "B₀" => (actualBoundary x d n hn)
local notation "I₀" => (GC01.inclusion B₀ true)
local notation "G₀" => (canonicalDoubleGenerators x d n hn)
local notation "law₀" => (canonicalDoubleGenerators_laws x d n hn)


theorem clip_same (p : CapFilledCarrier x d n) (hp : p ∉ B₀) :
    letI := actualAuxiliaryDouble_hausdorff x d n hn
    ∀ (i : ActualDoubleGenerator x d n hn) (hi : I₀ p ∈ (G₀ i).source),
    chartPointClass (X:=ActualAuxiliaryDouble x d n hn) (E:=E4) 4 (originalPositiveChart x d n hn (I₀ p)) (I₀ p)
      (originalPositiveChart_mem x d n hn _) PD04.literalFourClass =
    chartPointClass (X:=ActualAuxiliaryDouble x d n hn) (E:=E4) 4 (correctedGeneratorChart x d n hn G₀ law₀ i (I₀ p)) (I₀ p)
      (correctedGeneratorChart_mem x d n hn G₀ law₀ i _ hi) PD04.literalFourClass := by
  letI := actualAuxiliaryDouble_hausdorff x d n hn
  intro i hi
  obtain ⟨k,ac,v,_,pos,clip⟩ := exists_original_canonicalComparison x d n hn
  let q := I₀ p
  let D := Set.range I₀
  let z : ↥D := ⟨q,⟨p,rfl⟩⟩
  let j := k q
  let a := correctedGeneratorChart x d n hn G₀ law₀ j q
  have hj : q ∈ (G₀ j).source := (ac q).1.1
  have ha : q ∈ a.source := ac q
  refine (original_point x d n hn q).symm.trans ?_
  refine (clip_point_eq x d n hn p hp v clip).trans ?_
  refine (absoluteRestriction_support_point Y₀ D z 4 v).symm.trans ?_
  have hm : chartPointClass (X:=ActualAuxiliaryDouble x d n hn) (E:=E4) 4 a q ha PD04.literalFourClass =
      chartPointClass (X:=ActualAuxiliaryDouble x d n hn) (E:=E4) 4
        (correctedGeneratorChart x d n hn G₀ law₀ i q) q
        (correctedGeneratorChart_mem x d n hn G₀ law₀ i q hi) PD04.literalFourClass :=
    norm_same (X:=ActualAuxiliaryDouble x d n hn) a _ q ha _
      (correctedGeneratorChart_normalization_eq x d n hn G₀ law₀ j i q hj hi)
  exact (pos z).trans hm

#print axioms clip_same
end Knot036.Membrane
end
