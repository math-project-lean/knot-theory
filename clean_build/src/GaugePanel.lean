import Intertwiner
import NativeBlend
import SaturatedSets
import LocalCoefficient
import SeriesDiagonal
import SeriesSector
import PlainOff
import MixedPanel
import IntegralIndex
import OutgoingWindow
import PostedDerivative
import OutsideRule
import CapGapOutside
import RetainedEndIntegral
import CapCylinderIntegral
import CapClosedIntegral
import K036IncomingRetainedRegular
import IncomingProjected
import IncomingWeighted
import OutgoingBackEnergy
import K036AtlasHomAlgebra
import K036IncomingRegularEstimate
import PhysicalTargetBack
import IncomingSlots
import IncomingZone
import TargetMatch
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import CoordinateSymbol
import K036GapAlgebra
import K036SelectedIncomingFields
import OrdinarySlots
import K036CylinderAlgebra
import K036SelectedOutgoingFields
import IncomingReadPair
import RetainedClosedOutside
import OutgoingPoint
import OriginalDiagonal
import PhysicalEscapes
import OutgoingEndpointSymbol
import AddedBridge
import CapDiagonal
import OutgoingReadPair
import WindowPanel

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian


variable {U V : Set Plane} {R : Plane → Frame4} {b c : Plane → ℝ}

def SymmetricProduct (U : Set Plane) (A : FirstMatrix) (B : ZeroMatrix)
    (a : FirstMatrix) (C : ZeroMatrix) : Prop :=
  ∀ f g : Plane → Fibre, TestIn U f → TestIn U g →
    inner ℝ (bin (operate A B (operate a C f))) (bin g) =
      inner ℝ (bin f) (bin (operate A B (operate a C g)))

namespace Window
variable (d : Window U R b) (e : Window V R c)
  (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (C : ZeroMatrix)
  (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
  (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U) (hC : ContDiffOn ℝ ∞ C U)
  (A' : FirstMatrix) (B' : ZeroMatrix) (a' : FirstMatrix) (C' : ZeroMatrix)
  (hA' : ∀ j, ContDiffOn ℝ ∞ (A' j) V) (hB' : ContDiffOn ℝ ∞ B' V)
  (ha' : ∀ j, ContDiffOn ℝ ∞ (a' j) V) (hC' : ContDiffOn ℝ ∞ C' V)
  (hs : V ⊆ U) (T : ZeroMatrix) (hT : ContDiffOn ℝ ∞ T U)
  (houter : Conjugates V T A B A' B') (hinner : Conjugates V T a C a' C')
  (hSym : SymmetricProduct U A B a C)
  (k l : Fin 12) (p q : Plane → WavePoly)
  (hp : d.Works A B a C k p) (hq : e.Works A' B' a' C' l q)
include hA hB ha hC hA' hB' ha' hC' hs hT houter hinner hSym hp hq

theorem compared :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ y z,
      |b y * T y (pulse R c e.η q t z y) k -
        c z * adjointField T z (pulse R b d.η p t y z) l| ≤ M*t := by
  have hF := d.panel A B a C hA hB ha hC k p hp
  have hG := e.panel A' B' a' C' hA' hB' ha' hC' l q hq
  refine mixed_panel hF hG d.domain e.domain hs T hT ?_
  intro t ht r hr y z
  have hf := hF.test t y
  have hg := hG.test r z
  have h := hSym _ _ hf ((hg.deform_by e.domain T (hT.mono hs)).enlarge hs)
  rw [houter.twice hinner e.domain (hT.mono hs) ha' hC' _ hg] at h
  exact h

theorem compared_centre (y : Plane) (hb : b y ≠ 0) (hc : c y ≠ 0) (ht : T y = 1) :
    ∀ m ≤ 4, MvPolynomial.eval (0 : Rect) (q y m k) = MvPolynomial.eval (0 : Rect) (p y m l) := by
  obtain ⟨M,hM,hm⟩ := d.compared e A B a C hA hB ha hC A' B' a' C' hA' hB' ha' hC'
    hs T hT houter hinner hSym k l p q hp hq
  apply local_coefficient d e p q y hb hc k l
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim : Tendsto (fun t => M*t) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    simpa only [mul_zero,id_eq] using (tendsto_const_nhds (x:=M)).mul (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0))
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t h
  simpa only [adjointField, ht, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.one_apply,
    Real.norm_eq_abs] using hm t h y y

end Window

#print axioms SymmetricProduct
#print axioms Window.compared
#print axioms Window.compared_centre
end Knot036.Chart
end
