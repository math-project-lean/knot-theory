import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import TrivialKernel036
import SlidePoint036
import SignedWedge036
import AngularLocations036
import AbsolutePair036
import ChangeMark036
import LiftingForms036
import OneTest036
import SurfaceJoin036
import SectionPath036
import ClassEquivalence036
import ClockNormalization036
import ComposeGerms036
import PolarReference036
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
import PolarLifting036
import CrossInduction036
import CastTwo036
import FrameMarked036
import AngularLeg036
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

open KnotHolonomy.Dots.SharedGeometry P040MP07 P040DG11 P040DG11.Coefficient DG01 DG01.RationalCap PD05 PD06 P040DG03 P040DG06 DG07 Metric

variable {X Y : Type} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y]
    (Z : Set X) (fin : Z.Finite) [DecidableEq ↥Z]

theorem point_readback (p : ↥Z) (i : C(E4,X))
    (hi : ∀ v, i v ∈ Z ↔ v = 0) (h0 : i 0 = p.val)
    (σ : ℤ) (hs : σ * σ = 1) (u : Coefficient.supportH coeff 4 {p.val})
    (hu : ∀ ha : MapsTo i {(0:E4)}ᶜ {p.val}ᶜ, supportMap coeff 4 {0} {p.val} i ha unitFour = σ • u)
    (D : Set Y) (f : C(X,Y)) (hf : MapsTo f Zᶜ Dᶜ)
    (he : MapsTo (f.comp i) {(0:E4)}ᶜ Dᶜ) :
    supportMap coeff 4 Z D f hf (finitePointContribution coeff 4 Z fin p u) =
      σ • supportMap coeff 4 {0} D (f.comp i) he unitFour := by
  have hv : MapsTo i {(0:E4)}ᶜ Zᶜ := fun v hv h => hv ((hi v).mp h)
  have h := pointParamPush_eq_contribution coeff 4 Z fin 0 i hi p h0 unitFour
  rw [hu] at h
  have hlin : ∀ v : Coefficient.supportH coeff 4 {p.val}, ∀ n : ℤ,
      finitePointContribution coeff 4 Z fin p (n • v) =
      n • finitePointContribution coeff 4 Z fin p v := by
    intro v n
    unfold finitePointContribution
    have hk : (Pi.single p (n • v) : ∀ p : ↥Z, Coefficient.supportH coeff 4 {p.val}) = n • Pi.single p v := by
      funext j
      by_cases hj : j = p
      · subst j
        simp
      · simp [hj]
    rw [hk,map_zsmul]
  rw [hlin] at h
  have ht := support_comp i f hv hf unitFour
  change supportMap coeff 4 {0} D (f.comp i) he unitFour =
    supportMap coeff 4 Z D f hf (pointParamPush coeff 4 Z 0 i hi unitFour) at ht
  rw [ht,h,map_zsmul,smul_smul,hs,one_smul]

#print axioms point_readback
end Knot036.Membrane
end
