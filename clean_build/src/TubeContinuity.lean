import PulseTube
import PanelAlgebra
import WaveFamily
import FrozenContinuous
import PulseShift
import NeckSurjective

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

private abbrev Args := ℝ × Plane × Plane

theorem tube_confined {F : Kernel} (h : d.Tube F) (G : Kernel)
    (he : ∀ t, 0 < t → ∀ y ∈ d.V, ∀ x ∈ d.box,
      F t y (y + R y x) = (b y * volumeFactor (R y)) • G t y x)
    (hG : ContinuousOn (fun q : Args => G q.1 q.2.1 q.2.2)
      (Ioi (0:ℝ) ×ˢ (d.V ×ˢ d.box))) :
    Confined d.L F := by
  refine d.confine_local F ?_ (d.tube_left h) (d.tube_right h)
  intro q hq
  have ht : 0 < q.1 := hq.1
  have hy : q.2.1 ∈ d.V := hq.2.1
  let X (v : Args) := (R v.2.1).symm (v.2.2 - v.2.1)
  have hY : ContinuousAt (fun v : Args => v.2.1) q :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hZ : ContinuousAt (fun v : Args => v.2.2) q :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hi := d.inverse.continuousOn.continuousAt (d.domain.mem_nhds (d.inU hy))
  have hx : ContinuousAt X q :=
    (hi.comp (f := fun v : Args => v.2.1) hY).clm_apply (hZ.sub hY)
  have hTime : ∀ᶠ v : Args in 𝓝 q, 0 < v.1 :=
    continuous_fst.continuousAt.eventually (isOpen_Ioi.mem_nhds ht)
  apply ContinuousAt.continuousWithinAt
  by_cases hs : X q ∈ d.slab
  · let P (v : Args) := (v.1,v.2.1,X v)
    have hP : ContinuousAt P q := continuous_fst.continuousAt.prodMk (hY.prodMk hx)
    have hD : ContinuousAt (fun v : Args => G v.1 v.2.1 v.2.2) (P q) :=
      hG.continuousAt ((isOpen_Ioi.prod (d.opened.prod d.open_box)).mem_nhds
        ⟨ht,hy,d.slab_box hs⟩)
    have hw := (d.weight_continuous.continuousAt (d.opened.mem_nhds hy)).comp (f := fun v : Args => v.2.1) hY
    apply (hw.smul (hD.comp (f := P) hP)).congr_of_eventuallyEq
    filter_upwards [hTime, hY.eventually (d.opened.mem_nhds hy),
      hx.eventually (d.open_box.mem_nhds (d.slab_box hs))] with v vt vy vx
    have hn := he v.1 vt v.2.1 vy (X v) vx
    have heq : v.2.1 + R v.2.1 (X v) = v.2.2 := by
      rw [show X v = (R v.2.1).symm (v.2.2-v.2.1) from rfl,
        ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
    rw [heq] at hn
    exact hn
  · apply (continuousAt_const (y := (0 : Fibre))).congr_of_eventuallyEq
    filter_upwards [hTime, hx.eventually (d.compact_slab.isClosed.isOpen_compl.mem_nhds hs)]
      with v vt vx
    exact d.tube_out h v.1 vt v.2.1 v.2.2 vx

variable (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (c : ZeroMatrix)
  (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
  (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U) (hc : ContDiffOn ℝ ∞ c U)

include hA hB ha hc in
theorem run_confined (p : Plane → WavePoly)
    (hp : ∀ m i, ParamPoly d.V (fun y => p y m i)) :
    Confined d.L (runField a c (pulse R b d.η p)) ∧
    Confined d.L (runField A B (runField a c (pulse R b d.η p))) := by
  let G : Kernel := fun t y => operate (changeA a (R y) y) (changeB c (R y) y)
    (cutWave d.η (p y) t)
  let H : Kernel := fun t y => operate (changeA A (R y) y) (changeB B (R y) y) (G t y)
  obtain ⟨hG,hH⟩ := d.frozen_continuous A B a c hA hB ha hc p hp
  have hg := d.tube_run (d.tube_pulse p) a c
  refine ⟨d.tube_confined hg G ?_ hG,d.tube_confined (d.tube_run hg A B) H ?_ hH⟩
  · exact fun t ht y _ x _ => d.pulse_first a c p t ht y x
  · exact fun t ht y hy x hx => d.pulse_second A B a c ha hc p t ht y x (d.move_box y hy x hx)

end Window
#print axioms Window.tube_confined
#print axioms Window.run_confined
end Knot036.Chart
end
