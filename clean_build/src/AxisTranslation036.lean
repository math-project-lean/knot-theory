import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OriginShift036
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

open SourceCapAngularNormalBox SourceCapSmallRadialBody SourceActualCapSlitSheets SourceCapOriginBall
open KnotHolonomy.Dots.SharedGeometry P040DG11 P040DG11.Coefficient


variable {X : Type} [TopologicalSpace X] [T2Space X]

open DG01
def shiftPair (i : C(↥OriginBall,X)) (A B : C(E4,↥OriginBall)) : C(E4,X × X) where
  toFun v := (i (A v),i (B v))
  continuous_toFun := (i.continuous.comp A.continuous).prodMk (i.continuous.comp B.continuous)

def originVertical (i : C(↥OriginBall,X)) : C(E4,X × X) where
  toFun v := (i (intoOrigin 0),i (intoOrigin v))
  continuous_toFun := continuous_const.prodMk (i.continuous.comp intoOrigin.continuous)

theorem originVertical_avoid (i : C(↥OriginBall,X)) (hi : Function.Injective i) :
    MapsTo (originVertical i) {(0 : E4)}ᶜ actualDiagonalᶜ := by
  intro v hv
  change v ≠ 0 at hv
  change i (intoOrigin 0) ≠ i (intoOrigin v)
  intro he
  apply hv
  apply (intoOrigin_zero v).mp
  exact (congrArg (fun u : ↥OriginBall => u.val) (hi he)).symm.trans
    ((intoOrigin_zero 0).mpr rfl)

private theorem near_origin (A : C(E4,↥OriginBall)) (hA : (A 0).val = 0) :
    ∀ᶠ v in 𝓝 (0 : E4), ‖(A v).val‖ < 1 / 8 := by
  have hAc : Continuous (fun v : E4 => ‖(A v).val‖) :=
    (continuous_subtype_val.comp A.continuous).norm
  have hzero : ‖(A 0).val‖ < 1 / 8 := by rw [hA, norm_zero]; norm_num
  exact (isOpen_lt hAc continuous_const).mem_nhds hzero

theorem shift_support (i : C(↥OriginBall,X)) (hi : Function.Injective i)
    (A B : C(E4,↥OriginBall)) (f : C(E4,E4)) (hf : MapsTo f {0}ᶜ {0}ᶜ)
    (hA : (A 0).val = 0) (hB : (B 0).val = 0)
    (he : ∀ᶠ v in 𝓝 (0 : E4), f v = (B v).val - (A v).val)
    (ha : MapsTo (shiftPair i A B) {0}ᶜ actualDiagonalᶜ) :
    supportMap coeff 4 {0} actualDiagonal (shiftPair i A B) ha unitFour =
      supportMap coeff 4 {0} actualDiagonal (originVertical i) (originVertical_avoid i hi)
        (supportMap coeff 4 {0} {0} f hf unitFour) := by
  let J : C(unitInterval × E4, unitInterval × (E4 × E4)) :=
    ⟨fun p => (p.1, ((A p.2).val, (B p.2).val)),
      continuous_fst.prodMk
        ((continuous_subtype_val.comp (A.continuous.comp continuous_snd)).prodMk
          (continuous_subtype_val.comp (B.continuous.comp continuous_snd)))⟩
  let H : C(unitInterval × E4, X × X) :=
    ⟨fun p => (i (shiftFirst (J p)), i (shiftSecond (J p))),
      (i.continuous.comp (shiftFirst.continuous.comp J.continuous)).prodMk
        (i.continuous.comp (shiftSecond.continuous.comp J.continuous))⟩
  have hg := originVertical_avoid i hi
  refine (local_transport (shiftPair i A B) ((originVertical i).comp f)
    ha (hg.comp hf) H ?_).trans (support_comp f (originVertical i) hf hg unitFour)
  filter_upwards [near_origin A hA, near_origin B hB, he] with v hAv hBv hev
  have hIA : intoOrigin (A v).val = A v :=
    Subtype.ext (intoOrigin_val _ (by linarith))
  have hIB : intoOrigin (B v).val = B v :=
    Subtype.ext (intoOrigin_val _ (by linarith))
  refine ⟨?_, ?_, ?_⟩
  · change (i (intoOrigin ((A v).val - (0 : ℝ) • (A v).val)),
      i (intoOrigin ((B v).val - (0 : ℝ) • (A v).val))) = (i (A v), i (B v))
    simp only [zero_smul, sub_zero, hIA, hIB]
  · change (i (intoOrigin ((A v).val - (1 : ℝ) • (A v).val)),
      i (intoOrigin ((B v).val - (1 : ℝ) • (A v).val))) =
      (i (intoOrigin 0), i (intoOrigin (f v)))
    simp only [one_smul, sub_self, hev]
  · intro hv s
    change i (shiftFirst (s, ((A v).val, (B v).val))) ≠
      i (shiftSecond (s, ((A v).val, (B v).val)))
    apply hi.ne
    refine shift_ne s _ _ hAv hBv ?_
    intro hab
    apply ha hv
    change i (A v) = i (B v)
    exact congrArg i (Subtype.ext hab)

end Knot036.Membrane

#print axioms Knot036.Membrane.shiftPair
#print axioms Knot036.Membrane.originVertical
#print axioms Knot036.Membrane.originVertical_avoid
#print axioms Knot036.Membrane.shift_support
