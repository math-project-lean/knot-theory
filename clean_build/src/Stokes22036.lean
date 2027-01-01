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
import GlobalStokes036
import FlatOneForm036
import SignAt036
import FlatTwoForm036
import BilateralDisk036
import SphereSlope036
import WeakClosure036
import SheetCalibrate036
import PoleSummation036
import GlobalGerm036
import LegSlide036
import CoefficientSeparation036
import ConjugateD036
import WedgeD036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open SC01 Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M] {ι : Type v}
variable (C : ι → Patch M) (ρ : ι → Plane → ℝ)

theorem conjugate_support (a : NForm M k) : supportF (conjugate a) ⊆ supportF a := by
  refine closure_minimal (fun p hp => Classical.byContradiction fun hx => hp ?_) isClosed_closure
  apply ContinuousAlternatingMap.ext
  intro v
  rw [conj_at,zero_outside a hx]
  exact star_zero _

def pair22 (a b : NForm M 2) : NForm M 4 := wedge22 (conjugate a) b

theorem pair22_support (a b : NForm M 2) : supportF (pair22 a b) ⊆ supportF a := by
  refine closure_minimal (fun p hp => Classical.byContradiction fun hx => hp ?_) isClosed_closure
  apply ContinuousAlternatingMap.ext
  intro v
  change SC03.complexWedge₂₂ ((conjugate a).val p) (b.val p) v = 0
  rw [zero_outside _ (show p ∉ supportF (conjugate a) from fun h => hx (conjugate_support a h))]
  simp [SC03.complexWedge₂₂_apply]

theorem stokes22 [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (h : positive_coords C ρ) (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (hv : volume_charts C ρ μ) (a : NForm M 1) (b : NForm M 2) (ha : IsCompact (supportF a))
    (hb : dForm b = 0) :
    (∫ p, top_reading C ρ (pair22 (dForm a) b).val p ∂μ) = 0 := by
  have hh := global_stokes C ρ h μ hv (wedge1 (conjugate a) b)
    (ha.of_isClosed_subset isClosed_closure ((wedge1_support _ _).trans (conjugate_support _)))
  rw [wedge1_closed _ _ hb,conjugate_d] at hh
  exact hh

#print axioms conjugate_support
#print axioms pair22
#print axioms pair22_support
#print axioms stokes22
end Knot036.Tail
end
