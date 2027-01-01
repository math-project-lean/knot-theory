import NativeBlend
import SaturatedSets
import PlainOff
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


structure GaussianAtlas (U : Set Plane) (R : Plane → Frame4) (b : Plane → ℝ)
    (A : FirstMatrix) (B : ZeroMatrix) where
  win : Window U R b
  p : Fin 12 → Plane → WavePoly
  q : Fin 12 → Plane → WavePoly
  ok : ∀ k, win.Both A B k (p k) (q k)

namespace GaussianAtlas
variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ}
    {A : FirstMatrix} {B : ZeroMatrix}

theorem exists_for (U : Set Plane) (R : Plane → Frame4) (b : Plane → ℝ)
    (A : FirstMatrix) (B : ZeroMatrix)
    (hu : IsOpen U) (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b)
    (hku : tsupport b ⊆ U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    (H : ContDiffOn ℝ ∞ (fun z => (R z).toContinuousLinearMap) U ∧
      ContDiffOn ℝ ∞ (fun z => (R z).symm.toContinuousLinearMap) U ∧
      ∀ y ∈ U, ∀ (k : Fin 4) (v : Fibre),
        changeA A (R y) y k 0 v =
          P046.SymbolMatrix.asdEuclidean (Pi.single k (1 : ℝ)) v) :
    Nonempty (GaussianAtlas U R b A B) := by
  obtain ⟨w⟩ := window_exists hu hb hk hku H.1 H.2.1
  choose p q h using w.both_exists A B hA hB H.2.2
  exact ⟨⟨w,p,q,h⟩⟩

variable (r : GaussianAtlas U R b A B)

def F (k : Fin 12) : Kernel := pulse R b r.win.η (r.p k)
def G (k : Fin 12) : Kernel := pulse R b r.win.η (r.q k)

theorem tests (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U) (k : Fin 12) :
    HeatTests U r.win.L b k A B (r.F k) (r.G k) :=
  r.win.heat_tests A B hA hB k (r.p k) (r.q k) (r.ok k)

theorem p_solved (k : Fin 12) (y : Plane) :
    solved 5 (affineJet (oppA A) (oppB A B) A B R y).correct (unitMass k) (r.p k y) :=
  (r.ok k).1.1 y

theorem q_solved (k : Fin 12) (y : Plane) :
    solved 5 (affineJet A B (oppA A) (oppB A B) R y).correct (unitMass k) (r.q k y) :=
  (r.ok k).2.1 y

theorem p_continuous (k : Fin 12) (m : ℕ) (i : Fin 12) :
    ParamPoly r.win.V (fun y => r.p k y m i) := (r.ok k).1.2.1 m i
theorem q_continuous (k : Fin 12) (m : ℕ) (i : Fin 12) :
    ParamPoly r.win.V (fun y => r.q k y m i) := (r.ok k).2.2.1 m i
end GaussianAtlas

#print axioms GaussianAtlas
#print axioms GaussianAtlas.exists_for
#print axioms GaussianAtlas.F
#print axioms GaussianAtlas.G
#print axioms GaussianAtlas.tests
#print axioms GaussianAtlas.p_solved
#print axioms GaussianAtlas.q_solved
#print axioms GaussianAtlas.p_continuous
#print axioms GaussianAtlas.q_continuous
end Knot036.Chart
end
