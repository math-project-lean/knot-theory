import TubeContinuity
import TubeDecay
import PhysicalUpper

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


namespace Window
variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ} (d : Window U R b)

variable (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (c : ZeroMatrix)
  (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
  (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U) (hc : ContDiffOn ℝ ∞ c U)

def Works (k : Fin 12) (p : Plane → WavePoly) : Prop :=
  (∀ y, solved 5 (affineJet A B a c R y).correct (unitMass k) (p y)) ∧
  (∀ m i, ParamPoly d.V (fun y => p y m i)) ∧ d.LocalError A B a c p

include hA hB ha hc in
theorem panel (k : Fin 12) (p : Plane → WavePoly) (hs : d.Works A B a c k p) :
    let F := pulse R b d.η p
    let C := runField a c F
    let L := runField A B C
    GaussianPanel U d.L b k F C L (heatError F L) := by
  obtain ⟨hof,hp,he⟩ := hs
  obtain ⟨hC,hL⟩ := d.run_confined A B a c hA hB ha hc p hp
  refine ⟨d.inside,d.foot,d.pulse_confined p hp,hC,hL,
    add_confined (d.velocity_confined p hp) hL,d.pulse_test p,?_,?_,
    d.basic_decay p hp,d.first_decay A B a c hA hB ha hc p hp,
    d.error_decay A B a c hA hB ha hc p hp he,
    d.initial p k (fun y => (hof y).1)⟩
  · intro t ht y
    have h := d.pulse_test p t y
    exact add_test (d.velocity_test p t ht y)
      ((h.forward a c d.domain ha hc).forward A B d.domain hA hB)
  · intro t ht y z
    unfold heatError
    rw [add_sub_cancel_right]
    exact (d.pulse_time p t ht y z).hasDerivAt

def Both (k : Fin 12) (p q : Plane → WavePoly) : Prop :=
  d.Works (oppA A) (oppB A B) A B k p ∧ d.Works A B (oppA A) (oppB A B) k q

include hA hB in
theorem both_exists (hn : ∀ y ∈ U, ∀ j v, changeA A (R y) y j 0 v =
      P046.SymbolMatrix.asdEuclidean (Pi.single j (1:ℝ)) v)
    (k : Fin 12) : ∃ p q, d.Both A B k p q := by
  have h1 := oppA_smooth A U d.domain hA
  have h2 := oppB_smooth A B U d.domain hA hB
  have hn' (y : Plane) (hy : y ∈ tsupport b) :=
    normal_pair A R y (hn y (d.inU (d.inV hy)))
  obtain ⟨p,hp⟩ := d.wave_family (oppA A) (oppB A B) A B h1 h2 hA hB
    (fun y hy => (hn' y hy).1) k
  obtain ⟨q,hq⟩ := d.wave_family A B (oppA A) (oppB A B) hA hB h1 h2
    (fun y hy => (hn' y hy).2) k
  exact ⟨p,q,hp,hq⟩

include hA hB in
theorem heat_tests (k : Fin 12) (p q : Plane → WavePoly) (h : d.Both A B k p q) :
    HeatTests U d.L b k A B (pulse R b d.η p) (pulse R b d.η q) := by
  have h1 := oppA_smooth A U d.domain hA
  have h2 := oppB_smooth A B U d.domain hA hB
  constructor
  · rw [back_run U d.domain A B hA (runField A B (pulse R b d.η p))
      (fun t y => (d.pulse_test p t y).forward A B d.domain hA hB)]
    exact d.panel (oppA A) (oppB A B) A B h1 h2 hA hB k p h.1
  · rw [back_run U d.domain A B hA (pulse R b d.η q) (d.pulse_test q)]
    exact d.panel A B (oppA A) (oppB A B) hA hB h1 h2 k q h.2

end Window
#print axioms Window.Works
#print axioms Window.panel
#print axioms Window.Both
#print axioms Window.both_exists
#print axioms Window.heat_tests
end Knot036.Chart
end
