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

variable {X : Type} [TopologicalSpace X] [T2Space X]

theorem small_signed_germ (H : E4 → E4) (U : Set E4)
    (op : IsOpen U) (oo : (0:E4) ∈ U) (hc : ContinuousOn H U)
    (L : E4 ≃L[ℝ] E4) (hh : H 0 = 0) (hd : HasFDerivAt H L.toContinuousLinearMap 0) :
    ∃ r : ℝ, ∃ hr : 0 < r, ball (0:E4) r ⊆ U ∧
    ∀ (e : OpenPartialHomeomorph X E4) (p : X) (hp : p ∈ e.source)
      (f : C(ball (0:E4) r,X))
      (hf : MapsTo f ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ) ({p}ᶜ))
      (_ : ∀ w, f w ∈ e.source) (_ : ∀ w, e (f w) - e p = H w),
      supportMap coeff 4 {(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)} {p} f hf
        (rationalizeSupport 4 _ (positiveBallClass r hr)) =
          (SignType.sign (LinearMap.det L.toLinearMap) : ℤ) •
            chartPointClass 4 e p hp PD04.literalFourClass := by
  obtain ⟨r,hr,hu,F,hF,havoid,hmap⟩ :=
    DG11R1005.local_derivative_relative_sign H U op oo hc L hh hd
  refine ⟨r,hr,hu,?_⟩
  intro e p hp f hf inside coordinates
  let J := integralLocalHomologyNeighborhoodIso 4 (0:E4) (ball (0:E4) r)
    isOpen_ball (mem_ball_self hr)
  let A := literalRelativeHIso 4 ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ)
  let a := A.hom.hom (positiveBallClass r hr)
  let μ := PD04.literalFourClass
  let σ := (SignType.sign (LinearMap.det L.toLinearMap) : ℤ)
  have ha' : a = J.inv.hom μ := ConcreteCategory.congr_hom A.inv_hom_id _
  have ha : J.hom.hom a = μ := by
    rw [ha']
    exact ConcreteCategory.congr_hom J.inv_hom_id μ
  let q := chartAfter (recenteredLocalChart e p) f (fun w => ⟨inside w,trivial⟩)
  have qavoid : MapsTo q ({(⟨0,mem_ball_self hr⟩ : ball (0:E4) r)}ᶜ) ({(0:E4)}ᶜ) := by
    intro w hw he
    exact (hf hw) (e.injOn (inside w) hp (sub_eq_zero.mp he))
  have heq : q = F := ContinuousMap.ext (fun w => (coordinates w).trans (hF w).symm)
  have hq : integralRelativeHomologyMap 4 q qavoid a = σ • μ := by
    have eq : integralRelativeHomologyMap 4 q qavoid = integralRelativeHomologyMap 4 F havoid := by
      subst F
      rfl
    rw [eq, hmap]
    exact congrArg (σ • ·) ha
  let E := actualPhysicalChartNormalizingIso 4 e p hp
  have hInt : integralRelativeHomologyMap 4 f hf a = σ • E.inv.hom μ := by
    apply E.toLinearEquiv.injective
    rw [map_zsmul]
    exact ((physicalChart_map 4 e p hp _ f inside hf a).trans hq).trans
      (congrArg (σ • ·) (ConcreteCategory.congr_hom E.inv_hom_id μ)).symm
  refine (DG01.actual_integral_pair_map_readback f hf 4 a).trans ?_
  rw [hInt, map_zsmul]
  rfl

#print axioms small_signed_germ
end Knot036.Membrane
end
