import ThreeTest036
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import CoordinateSymbol
import AddedMove
import OneTest036
import TestCoefficient036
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
import PairRepresentative036
import SegmentEdge036
import TestStokes036
import NativeDifferential036
import NativeStokes036
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 335000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false

namespace Knot036.Coh
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace
open Knot036.Chart Knot036.Trivial Knot036.Forms OX07
open GG29Construction

universe u v

def WeakTwo (U : Set Plane) (β : Plane → Plane [⋀^Fin 2]→L[ℝ] ℂ) : Prop :=
  ∀ α : Plane → Plane [⋀^Fin 1]→L[ℝ] ℂ, ContDiff ℝ ∞ α →
    (∀ z v, (α z ![v]).im = 0) → HasCompactSupport α → tsupport α ⊆ U →
    IntegrableOn (fun z => (SC03.complexWedge₂₂ (extDerivWithin α U z) (β z) unit).re) U ∧
    (∫ z in U, (SC03.complexWedge₂₂ (extDerivWithin α U z) (β z) unit).re) = 0

theorem weak_closed (U : Set Plane) (hu : IsOpen U) (β : Plane → Plane [⋀^Fin 2]→L[ℝ] ℂ)
    (hb : ContDiffOn ℝ ∞ β U) (hw : WeakTwo U β)
    (hβ : ∀ z ∈ U, ∀ w, (extDerivWithin β U z w).im = 0) :
    ∀ z ∈ U, extDerivWithin β U z = 0 := by
  let Λ := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=2) ℝ Plane ℂ
  have hd : ContDiffOn ℝ ∞ (extDerivWithin β U) U := by
    have he : ContDiffOn ℝ ∞ (Λ ∘ (fderiv ℝ β)) U :=
      Λ.contDiff.comp_contDiffOn (hb.fderiv_of_isOpen (m := ∞) hu (by simp))
    exact he.congr fun z hz => Knot036.Forms.d_open hu hz β
  refine detect_three U hu (extDerivWithin β U) hd hβ ?_
  intro k φ hφ hk hs
  have ha := testOne_smooth k φ hφ
  have hr : ∀ z v, (testOne k φ z ![v]).im = 0 := by
    intro z v
    rw [testOne_apply, Complex.ofReal_im]
  have hc := testOne_support k φ
  have ht := hk.of_isClosed_subset (isClosed_tsupport _) hc
  have hh := hw _ ha hr ht (hc.trans hs)
  have h0 := test_stokes U hu (testOne k φ) β ha.contDiffOn hb ht (hc.trans hs) hh.1 hh.2
  exact (setIntegral_congr_fun hu.measurableSet
    (fun z _ => (testOne_wedge k φ z (extDerivWithin β U z)).symm)).trans h0

theorem integral_cancel (U : Set Plane) (hu : IsOpen U) (r : ℝ) (hr : r ≠ 0)
    (a b : Plane → ℝ) (hi : IntegrableOn a U) (h0 : (∫ z in U, a z) = 0)
    (he : ∀ z ∈ U, a z = r * b z) : IntegrableOn b U ∧ (∫ z in U, b z) = 0 := by
  have eq : EqOn (fun z => r⁻¹ * a z) b U := fun z hz => by
    dsimp
    rw [he z hz,inv_mul_cancel_left₀ hr]
  exact ⟨(hi.const_mul r⁻¹).congr (ae_restrict_of_forall_mem hu.measurableSet eq),
    (setIntegral_congr_fun hu.measurableSet eq.symm).trans (by rw [integral_const_mul,h0,mul_zero])⟩

#print axioms WeakTwo
#print axioms weak_closed
#print axioms integral_cancel
end Knot036.Coh
end
