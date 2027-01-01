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

variable {W X Y : Type} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set W} {B : Set X} {D : Set Y}

theorem support_comp (f : C(W,X)) (g : C(X,Y)) (hf : MapsTo f Aᶜ Bᶜ) (hg : MapsTo g Bᶜ Dᶜ)
    (a : Coefficient.supportH coeff 4 A) :
    supportMap coeff 4 A D (g.comp f) (hg.comp hf) a =
      supportMap coeff 4 B D g hg (supportMap coeff 4 A B f hf a) := by
  exact ConcreteCategory.congr_hom (TopPair.singularHomologyMap_comp
    (supportMapPair A B f hf) coeff (supportMapPair B D g hg) 4) a

theorem support_homotopy (f g : C(W,X)) (hf : MapsTo f Aᶜ Bᶜ) (hg : MapsTo g Aᶜ Bᶜ)
    (H : C(unitInterval × W,X)) (h0 : ∀ w, H (0,w) = f w) (h1 : ∀ w, H (1,w) = g w)
    (ha : ∀ s, ∀ w ∈ Aᶜ, H (s,w) ∈ Bᶜ) :
    supportMap coeff 4 A B f hf = supportMap coeff 4 A B g hg := by
  let h : f.Homotopy g := {
    toFun := H
    continuous_toFun := H.continuous
    map_zero_left := h0
    map_one_left := h1 }
  have hh := TopPair.ofSubsetHomotopy (X:=TopCat.of W) (Y:=TopCat.of X) (B:=Aᶜ) (B':=Bᶜ)
    (g₀:=TopCat.ofHom f) (g₁:=TopCat.ofHom g) h ha
  exact congrArg ModuleCat.Hom.hom (hh.congr_singularHomologyMap coeff 4)

def unitFour : Coefficient.supportH coeff 4 {(0:E4)} :=
  rationalizeSupport 4 _ nativePositiveFour

theorem import_ball (r : ℝ) (hr : 0 < r) :
    supportMap coeff 4 {(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)} {0}
        (singularSubspaceInclusion (ball (0:E4) r)) (DG11R1005.ball_inclusion_avoids r hr)
        (rationalizeSupport 4 _ (positiveBallClass r hr)) = unitFour := by
  rw [← rationalizeSupport_natural,positiveBallClass_inclusion]
  rfl

#print axioms support_comp
#print axioms support_homotopy
#print axioms unitFour
#print axioms import_ball
end Knot036.Membrane
end
