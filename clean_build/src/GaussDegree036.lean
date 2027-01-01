import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import TrivialKernel036
import SlidePoint036
import SignedWedge036
import AbsolutePair036
import ChangeMark036
import LiftingForms036
import OneTest036
import SurfaceJoin036
import SectionPath036
import ClassEquivalence036
import ClockNormalization036
import ProjectedWedge036
import NativeChain036
import SurfaceRep036
import TestCoefficient036
import RawSquare036
import RawTest036
import TopPatch036
import TwoThom036
import ModelPairing036
import TwoLinearAction036
import CrossInduction036
import CastTwo036
import FrameMarked036
import UnitCup036
import ChartRay036
import ChartDivergence036
import ExceptionalMatrix036
import RealTopCup036
import RationalAW036
import BallAngles036
import RatKronecker036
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

open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
local notation "R" => rationalCoefficient
local notation "c₄" => originalComplexCubeFourClassQ
local notation "d₄" => originalAmbientCubeFourClassQ

private theorem natural_degree
    {D E S T : ModuleCat.{0} ℚ}
    (f : D ⟶ E) (g : S ⟶ T) (i : D ⟶ S) (j : E ≅ T)
    (u : D) (v : E) (t : S) (s : T) (a : ℚ)
    (hi : i.hom u = -t) (hj : j.hom.hom v = -s) (hh : i ≫ g = f ≫ j.hom)
    (hg : g.hom t = a • s) : f.hom u = a • v := by
  apply j.toLinearEquiv.injective
  change j.hom.hom (f.hom u) = j.hom.hom (a • v)
  have he : g.hom (i.hom u) = j.hom.hom (f.hom u) := ConcreteCategory.congr_hom hh u
  rw [← he,hi,map_neg,hg,map_smul,hj,smul_neg]

theorem small_degree (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (h : ActualPairingRealizationGoal) {p q : CapSurface x}
    (γ : Path p p) (η : Path q q) (positive other : Bool) :
    (TopPair.singularHomologyMap (capActualSmallDifferencePair x d γ η positive other) (R) 4).hom (c₄) =
      (↑(capSignedSourceForm x (!other) (loopClassZ γ) (loopClassZ η)) : ℚ) • (d₄) := by
  have hn := capActual_relative_Gauss_naturality (R) x d γ η positive other
  have ht := originalAmbientCubeFourClassQ_original_sphere
  rw [← ambientRelativeToSphereIso_hom] at hn ht
  have hg := capCircleGaussMap_original_pushforward x d h γ η (!other)
  exact natural_degree _ _ _ (ambientRelativeToSphereIso (R)) _ _ _ _ _
    clock_normal ht hn hg

#print axioms small_degree
end Knot036.Membrane
end
