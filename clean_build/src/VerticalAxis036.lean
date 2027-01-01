import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import EvalT036
import TwoGauge036
import AbsRead036
import MiddleTrace036
import TopLine036
import SquareLaws036
import TraceInduction036
import PrismLifts036
import OffEvaluation036
import SplitTop036
import RelativeSpan036
import LiftCycle036
import ExtendScalar036
import CompactSimplex036
import ExceptionalSquare036
import PathCochain036
import FlatOneForm036
import SignAt036
import FlatTwoForm036
import WeakClosure036
import GlobalGerm036
import LegSlide036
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

open GC01
variable {X : Type} [TopologicalSpace X]

def baseVert (p : X) : C(X,X × X) :=
  ⟨fun q => (p,q), continuous_const.prodMk continuous_id⟩

theorem baseVert_avoid (p : X) : MapsTo (baseVert p) {p}ᶜ actualDiagonalᶜ :=
  fun _ h he => h (Eq.symm (show p = _ from he))

theorem positive_local [T2Space X] (f : C(E4,X)) (p : X) (hf : MapsTo f {(0:E4)}ᶜ {p}ᶜ)
    (h0 : f 0 = p) (e : OpenPartialHomeomorph X E4) (hp : p ∈ e.source)
    (L : E4 →L[ℝ] E4) (pos : 0 < LinearMap.det L.toLinearMap)
    (hd : HasFDerivAt (fun v => e (f v)) L 0) :
    supportMap coeff 4 {0} {p} f hf unitFour = chartPointClass 4 e p hp PD04.literalFourClass := by
  have hk : L.toLinearMap.ker = ⊥ := by
    by_contra h
    exact pos.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  have hr := LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp
    (LinearMap.ker_eq_bot.mp hk))
  let J := ContinuousLinearEquiv.ofBijective L hk hr
  have h := signed_germ f p hf h0 e hp J hd
  have hj : SignType.sign (LinearMap.det J.toLinearMap) = 1 := sign_eq_one_iff.mpr pos
  simpa only [hj, SignType.coe_one, one_smul] using h

theorem clamp_near : ∀ᶠ v in 𝓝 (0:E4), (show C(E4,E4) from clamped4) v = v := by
  have h : ∀ᶠ v in 𝓝 (0:E4), ∀ i : Fin 4, v i ∈ Ioo (-1 : ℝ) 1 := by
    apply Filter.eventually_all.mpr
    intro i
    exact (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).continuous.continuousAt
      (Ioo_mem_nhds (by simp) (by simp))
  filter_upwards [h] with v hv
  change (WithLp.toLp 2 (fun i : Fin 4 => unitClamp (v i)) : E4) = v
  apply (WithLp.ext_iff 2).mpr
  funext i
  change max (-1) (min 1 (v i)) = v i
  rw [min_eq_right (hv i).2.le,max_eq_right (hv i).1.le]

#print axioms baseVert
#print axioms baseVert_avoid
#print axioms positive_local
#print axioms clamp_near
end Knot036.Membrane
end
