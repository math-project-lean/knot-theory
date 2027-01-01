import FlatPatch036
import FrameFactsCap036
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
import PlusPhysical036
import SixComplex036
import ConjugateD036
import WedgeD036
import ChartIntegrable036
import CutScalar036
import SignalConstant036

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
open Knot036.Coh Knot036.Gaussian

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
local notation "TT" => W × NativeAlternating 4 2 W
variable {U : Set Plane} {ρ : Plane → ℝ} {R : Plane → Frame4} {Γ : TangentConn}
    {H : Plane → NativeAlternating 4 2 W →L[ℝ] NativeAlternating 4 2 W}
    {P : (Plane → NativeOrdered 4 1 W) → Plane → W × NativeAlternating 4 2 W}
    {T : Plane → (W × NativeAlternating 4 2 W) →L[ℝ] Fibre}


/-- The weighted pairing with a real test one-form is its exterior
pairing in the standard coordinate basis. -/
theorem weak_pair (d : flat_patch U ρ R Γ H P T) (b : Plane → TT)
    (hb : ∀ z ∈ U, H z (b z).2 = (b z).2) (h0 : ∀ z ∈ U, (b z).1 = 0)
    (w : W) (β : Plane → PE 2)
    (hβ : ∀ z ∈ U, ∀ u v, β z ![u, v] = (↑(inner ℝ w ((b z).2 ![u, v])) : ℂ))
    (α : Plane → PE 1) (ha : ContDiff ℝ ∞ α) (hr : ∀ z v, (α z ![v]).im = 0)
    (z : Plane) (hz : z ∈ U) :
    ρ z * inner ℝ (T z (b z)) (T z (P (testCoefficient w α) z)) =
      Real.sqrt 2 * (SC03.complexWedge₂₂ (extDerivWithin α U z) (β z) unit).re := by
  let s := testCoefficient w α
  let e := frameVector (R z)
  let B : PE 4 := SC03.complexWedge₂₂ (extDerivWithin α U z) (β z)
  obtain ⟨t, ht, hout⟩ := (d.2 z hz).2.2.1.2.1 s
  have hAlt (u v : Plane) := testCoefficient_alt w α ha hr U d.1.domain z hz u v
  have hfixed (k : Fin 6) :
      (b z).2 ![e (pairFirst (complementaryPair k)), e (pairSecond (complementaryPair k))] =
        (b z).2 ![e (pairFirst k), e (pairSecond k)] := by
    have h := (d.2 z hz).2.2.2 (b z).2 k
    change H z (b z).2 ![e (pairFirst k), e (pairSecond k)] =
      (b z).2 ![e (pairFirst (complementaryPair k)), e (pairSecond (complementaryPair k))] at h
    rw [hb z hz] at h
    exact h.symm
  have hwedge := projected_wedge (b z).2 t (H z t) (β z) (extDerivWithin α U z) e w
    (hβ z hz) (fun u v => (ht u v).trans (hAlt u v).1) (fun u v => (hAlt u v).2)
    hfixed ((d.2 z hz).2.2.2 t)
  have hinner := test_slots d s hz (b z) (hb z hz)
  change inner ℝ (T z (b z)) (T z (P s z)) =
    inner ℝ (b z).1 (P s z).1 + (1 / 2 : ℝ) *
      ∑ k : Fin 2 → Fin 4, inner ℝ ((b z).2 (fun j => e (k j)))
        ((P s z).2 (fun j => e (k j))) at hinner
  rw [h0 z hz, inner_zero_left, zero_add, hout] at hinner
  have hframe : B e = (R z).toContinuousLinearMap.det • B unit :=
    top_transform B (R z).toContinuousLinearMap unit
  have hre : (B e).re = (R z).toContinuousLinearMap.det * (B unit).re := by
    simpa only [Complex.smul_re, smul_eq_mul] using congrArg Complex.re hframe
  change ρ z * inner ℝ (T z (b z)) (T z (P s z)) = Real.sqrt 2 * (B unit).re
  calc
    _ = ρ z * (Real.sqrt 2 * (B e).re) :=
      congrArg (fun x : ℝ => ρ z * x) (hinner.trans hwedge)
    _ = (ρ z * (R z).toContinuousLinearMap.det) * (Real.sqrt 2 * (B unit).re) := by
      rw [hre]
      ring
    _ = _ := by rw [(d.2 z hz).2.1, one_mul]

/-- The local dual equation gives the weak exterior equation on compactly
supported real test one-forms. -/
theorem test_weak_two (d : flat_patch U ρ R Γ H P T) (b : Plane → TT)
    (hb : ∀ z ∈ U, H z (b z).2 = (b z).2) (h0 : ∀ z ∈ U, (b z).1 = 0)
    (w : W) (β : Plane → PE 2)
    (hβ : ∀ z ∈ U, ∀ u v, β z ![u, v] = (↑(inner ℝ w ((b z).2 ![u, v])) : ℂ))
    (hsm : ContDiffOn ℝ ∞ β U) (hp : local_dual_eq U ρ P T b) : WeakTwo U β := by
  intro α ha hr hk hs
  refine ⟨wedge_integrable U d.1.domain α β ha hsm hk hs, ?_⟩
  let s := testCoefficient w α
  have hsub : tsupport s ⊆ tsupport α := testCoefficient_support w α
  have hk' : HasCompactSupport s := hk.of_isClosed_subset (isClosed_tsupport s) hsub
  have htest := hp s (testCoefficient_smooth w α ha) hk' (hsub.trans hs)
  have hpair : (∫ z in U, ρ z * inner ℝ (T z (b z)) (T z (P s z))) =
      ∫ z in U, Real.sqrt 2 * (SC03.complexWedge₂₂ (extDerivWithin α U z) (β z) unit).re :=
    setIntegral_congr_fun d.1.domain.measurableSet
      (fun z hz => weak_pair d b hb h0 w β hβ α ha hr z hz)
  rw [htest, integral_const_mul] at hpair
  have hsqrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  exact (mul_eq_zero.mp hpair.symm).resolve_left hsqrt

#print axioms weak_pair
#print axioms test_weak_two

end Knot036.Tail
