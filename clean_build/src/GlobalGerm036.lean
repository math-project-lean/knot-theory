import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import SliceGreen036
import CoordinateSymbol
import AddedMove
import SignedGerm036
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

variable {X : Type} [TopologicalSpace X] [T2Space X]

theorem signed_germ (f : C(E4,X)) (p : X) (hf : MapsTo f {(0:E4)}ᶜ {p}ᶜ)
    (h0 : f 0 = p) (e : OpenPartialHomeomorph X E4) (hp : p ∈ e.source)
    (L : E4 ≃L[ℝ] E4) (hd : HasFDerivAt (fun v => e (f v)) L.toContinuousLinearMap 0) :
    supportMap coeff 4 {0} {p} f hf unitFour =
      (SignType.sign (LinearMap.det L.toLinearMap) : ℤ) •
        chartPointClass 4 e p hp PD04.literalFourClass := by
  let U := f ⁻¹' e.source
  have hu : (0:E4) ∈ U := show f 0 ∈ e.source by rwa [h0]
  let H : E4 → E4 := fun v => e (f v) - e p
  have hc : ContinuousOn H U :=
    (e.continuousOn.comp f.continuous.continuousOn (mapsTo_preimage _ _)).sub continuousOn_const
  have hH : H 0 = 0 := sub_eq_zero.mpr (congrArg e h0)
  obtain ⟨r,hr,hrU,he⟩ := small_signed_germ (X:=X) H U (e.open_source.preimage f.continuous)
    hu hc L hH (hd.sub_const _)
  let i := singularSubspaceInclusion (ball (0:E4) r)
  have hi := DG11R1005.ball_inclusion_avoids r hr
  rw [← import_ball r hr,← support_comp]
  exact he e p hp (f.comp i) (hf.comp hi) (fun w => hrU w.property) (fun _ => rfl)

theorem local_transport {Z : Set X} (f g : C(E4,X))
    (hf : MapsTo f {(0:E4)}ᶜ Zᶜ) (hg : MapsTo g {(0:E4)}ᶜ Zᶜ)
    (H : C(unitInterval × E4,X))
    (h : ∀ᶠ w in 𝓝 (0:E4), H (0,w) = f w ∧ H (1,w) = g w ∧
      (w ≠ 0 → ∀ s, H (s,w) ∈ Zᶜ)) :
    supportMap coeff 4 {0} Z f hf unitFour = supportMap coeff 4 {0} Z g hg unitFour := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp h
  let i := singularSubspaceInclusion (ball (0:E4) r)
  have hi := DG11R1005.ball_inclusion_avoids r hr
  let J : C(unitInterval × ball (0:E4) r, X) := ⟨fun t => H (t.1,i t.2),
    H.continuous.comp (continuous_fst.prodMk (i.continuous.comp continuous_snd))⟩
  rw [← import_ball r hr,← support_comp,← support_comp]
  apply DFunLike.congr_fun
  refine support_homotopy (f.comp i) (g.comp i) (hf.comp hi) (hg.comp hi) J
    (fun w => (hh w.property).1) (fun w => (hh w.property).2.1) ?_
  intro s w hw
  exact (hh w.property).2.2 (fun h0 => hw (Subtype.ext h0)) s

#print axioms signed_germ
#print axioms local_transport
end Knot036.Membrane
end
