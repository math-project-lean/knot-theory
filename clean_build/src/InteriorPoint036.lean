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

open GC01 SC25
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Y₀" => (doubleTop x d n hn)
local notation "B₀" => (actualBoundary x d n hn)
local notation "I₀" => (GC01.inclusion B₀ true)


theorem clip_point_eq (p : CapFilledCarrier x d n) (hp : p ∉ B₀)
    (v : AbsoluteH (ActualAuxiliaryDouble x d n hn) 4)
    (clip : rationalFundamental x d n hn =
      (clipToRelative x d n hn 4).hom
        ((absoluteRestriction (ActualAuxiliaryDouble x d n hn) 4 (range I₀)).hom v)) :
    (absoluteRestriction (ActualAuxiliaryDouble x d n hn) 4 {I₀ p}).hom
      (PD11.originalDoubleFundamentalClass x d n hn) =
    (absoluteRestriction (ActualAuxiliaryDouble x d n hn) 4 {I₀ p}).hom v := by
  let D := Set.range I₀
  let res := absoluteRestriction (ActualAuxiliaryDouble x d n hn) 4 D
  let w := PD11.originalDoubleFundamentalClass x d n hn
  let z : ↥D := ⟨I₀ p,⟨p,rfl⟩⟩
  let L := TopPair.singularHomologyMap
    (capLocalize x d n hn p hp ≫ firstCopyLocalPair x d n hn p) coeff 4
  have hr (a : AbsoluteH (ActualAuxiliaryDouble x d n hn) 4) :
      L.hom ((clipToRelative x d n hn 4).hom (res.hom a)) =
      (absoluteRestriction (ActualAuxiliaryDouble x d n hn) 4 {I₀ p}).hom a := by
    refine (ConcreteCategory.congr_hom (clipToRelative_point x d n hn 4 p hp) (res.hom a)).trans ?_
    exact absoluteRestriction_support_point Y₀ D z 4 a
  have hc := congrArg L.hom ((rationalFundamental_clip x d n hn).symm.trans clip)
  exact (hr w).symm.trans (hc.trans (hr v))

theorem original_point (q : Y₀) :
    letI : T2Space (↥Y₀) := actualAuxiliaryDouble_hausdorff x d n hn
    (absoluteRestriction (↥Y₀) 4 {q}).hom (PD11.originalDoubleFundamentalClass x d n hn) =
    chartPointClass (X:=↥Y₀) (E:=E4) 4 (originalPositiveChart x d n hn q) q
      (originalPositiveChart_mem x d n hn q) PD04.literalFourClass := by
  exact originalPositiveChart_same_fundamental x d n hn ⟨q,Set.mem_univ _⟩

#print axioms clip_point_eq
#print axioms original_point
end Knot036.Membrane
end
