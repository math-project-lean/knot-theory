import K036PhysicalReturn
import PulseShift
import CutResidual
import FrozenContinuous
import NeutralFourier036
import PlaneThom036
import NormalAxis036
import FullGreen036
import ScalarCohomology036
import PositiveClass036
import OppositeExact036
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


theorem vertical_value (raw : ASDSetup.Raw d.disk n ↑x.omega) (p : Y₀) :
    letI : T2Space (↥Y₀) := actualAuxiliaryDouble_hausdorff x d n hn
    originalAmbientThomEvaluation x d n hn raw
      (supportMap coeff 4 {p} actualDiagonal (baseVert p) (baseVert_avoid p)
        (chartPointClass (X:=↥Y₀) (E:=E4) 4 (originalPositiveChart x d n hn p) p
          (originalPositiveChart_mem x d n hn p) PD04.literalFourClass)) = 1 := by
  letI : T2Space (↥Y₀) := actualAuxiliaryDouble_hausdorff x d n hn
  let e : Y₀ → OpenPartialHomeomorph Y₀ E4 := originalPositiveChart x d n hn
  let G := NormalBoxGeometry.normalFiberGeometry Y₀ e (originalPositiveChart_mem x d n hn)
    (originalTubeBoxGeometry x d n hn raw)
  have he := normal_positive Y₀ e G p (originalPositiveChart_mem x d n hn)
  have hw := support_comp _ _ (normal_avoid Y₀ e G p) (baseVert_avoid p) unitFour
  rw [he] at hw
  exact (congrArg (originalAmbientThomEvaluation x d n hn raw) hw.symm).trans
    (originalAmbient_normal_value x d n hn raw G p)

#print axioms vertical_value
end Knot036.Membrane
end
