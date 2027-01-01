import OutgoingRetainedCross
import MapEvaluation036
import NativeComparison036
import FullGreen036
import BoxInteger036
import BoxEvaluation036
import BoxCenter036
import PositiveBox036
import ScalarCohomology036
import PairMaps036

universe uRaw36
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

open SourceCapAngularNormalBox SourceCapSmallRadialBody SourceActualCapSlitSheets SourceCapOriginBall
open KnotHolonomy.Dots.SharedGeometry
local notation "Σ₂" => (↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

@[reducible] private def sphereTopologyM : TopologicalSpace TauCeti.Sphere2 :=
  inferInstanceAs (TopologicalSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
@[reducible] private def coreTopologyM (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    TopologicalSpace (CapInteriorCore x d) :=
  inferInstanceAs (TopologicalSpace ↥(SourceIntrinsicCollarClamp.capClampCore x d))

attribute [local instance] sphereTopologyM coreTopologyM

open P040Sphere

open SourceCapClockwiseDeck SourceActualCapMembraneCycle
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (e f : CapSlitCoverFiber x d n) {p q : CapSurface x} (γ : Path p p) (η : Path q q)
local notation "amp₀" => (capIntersectionAmplitude x d)
local notation "φ₀" => (capFiniteAngularSphereMap x d n hn e amp₀
  (capIntersectionAmplitude_pos x d) (capIntersectionAmplitude_bound x d) γ)
local notation "ψ₀" => (capFiniteAngularSphereMap x d n hn f (2 * amp₀)
  (capIntersectionDouble_pos x d) (capIntersectionDouble_bound x d) η)

variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "σ₀" => (capClockwiseSlitIndex x d n)
open scoped Classical
@[reducible] private def sphereT1M : T1Space TauCeti.Sphere2 :=
  inferInstanceAs (T1Space Σ₂)
attribute [local instance] sphereT1M

def capCycle : (awQChains (capTop x d n)).homology 2 :=
  (capMembraneDifferenceClass x d n hn (σ₀ e) e γ).hom (ULift.up (1:ℚ))

theorem cap_cycle_eq (a : ℝ) (ha : 0 < a) (haw : a ≤ capAngularBoxWidth x d) :
    let f : C(Σ₂,CapFilledCarrier x d n) := capFiniteAngularSphereMap x d n hn e a ha haw γ
    (HomologicalComplex.homologyMap (qPush (TopCat.ofHom ((capLift x d n hn).comp f))) 2).hom
       DG08.currentPositiveSphereGenerator =
      (HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom (capCycle x d n hn e γ) := by
  let f : C(Σ₂,CapFilledCarrier x d n) := capFiniteAngularSphereMap x d n hn e a ha haw γ
  have hm : TopCat.ofHom ((capLift x d n hn).comp f) = TopCat.ofHom f ≫ firstCopyTop x d n hn := rfl
  have h : (HomologicalComplex.homologyMap (qPush (TopCat.ofHom f)) 2).hom
      DG08.currentPositiveSphereGenerator = capCycle x d n hn e γ := by
    exact ConcreteCategory.congr_hom (capFiniteAngularSphereClass_original x d n hn e a ha haw γ)
      (ULift.up (1:ℚ))
  dsimp only
  rw [hm,rationalChainPush_comp,HomologicalComplex.homologyMap_comp,← h]
  rfl

#print axioms capCycle
#print axioms cap_cycle_eq
end Knot036.Membrane
end
