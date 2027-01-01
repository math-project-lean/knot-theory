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

open KnotHolonomy.Handoff20261011 IntegralHurewiczSphereOutwardAtlas IntegralHurewiczSphereSouthChart IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation IntegralHurewiczSphereChartCoherence IntegralHurewiczSphereHalfTurn
open KnotHolonomy.Dots.SharedGeometry
open P040Sphere P040MP07
open scoped RealInnerProductSpace
local notation "Sph" => (↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "N" => (NorthEquatorPlaneZ)

private theorem from_north (x : N) (j : Fin 2) :
    (spherePositiveCoordinates x) j = (x.val : E₃) j.castSucc := by
  let w := complexNorthEquatorIsometryZ.symm x
  have h : (spherePositiveCoordinates x) j = Complex.orthonormalBasisOneI.repr w j := rfl
  rw [h]
  have hx := complexNorthEquatorIsometryZ_coordinates w j.castSucc
  have he : complexNorthEquatorIsometryZ w = x := complexNorthEquatorIsometryZ.apply_symm_apply _
  rw [he] at hx
  rw [hx]
  fin_cases j
  · simp [OrthonormalBasis.repr_apply_apply]
  · simp [OrthonormalBasis.repr_apply_apply]

private theorem project_north (x : E₃) (j : Fin 2) :
    spherePositiveCoordinates ((N).orthogonalProjectionOnto x) j = x j.castSucc := by
  let u := northEquatorVectorZ j
  have he : (u.val : E₃) = (EuclideanSpace.basisFun (Fin 3) ℝ) j.castSucc := rfl
  have ht := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left u x
  change inner ℝ u.val (((N).orthogonalProjectionOnto x).val) = inner ℝ u.val x at ht
  rw [he,EuclideanSpace.basisFun_inner,EuclideanSpace.basisFun_inner] at ht
  exact (from_north _ _).trans ht

theorem north_coords (x : Sph) (j : Fin 2) :
    spherePositiveCoordinates (northStereographicZ x) j =
      2 / (1 + x.val 2) * x.val j.castSucc := by
  unfold northStereographicZ
  rw [stereographic_apply,map_smul,PiLp.smul_apply,smul_eq_mul]
  have hh : inner ℝ (↑(-standardNorthPoleZ) : E₃) x.val = -(x.val 2) := by
    change inner ℝ (-((EuclideanSpace.basisFun (Fin 3) ℝ) 2)) x.val = _
    rw [inner_neg_left,EuclideanSpace.basisFun_inner] <;> rfl
  rw [project_north,hh,sub_neg_eq_add]

#print axioms north_coords
end Knot036.Membrane
end
