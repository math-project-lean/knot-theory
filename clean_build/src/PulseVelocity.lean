import ObservationBound
import ObservationLimit
import RowEvolution
import WaveJoint
import MoveDecay
import PulseWindow
import PrimalAverage

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

open Set
open Filter
open Topology
open scoped ContDiff Topology

namespace Knot036.Chart.Window

open Knot036.Gaussian

variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ} (d : Window U R b)

local notation "Args" => (ℝ × Plane × Plane)
local notation "Dom" => (Ioi (0 : ℝ) ×ˢ (d.V ×ˢ U))


theorem confine_local (F : Kernel)
    (h : ContinuousOn (fun q : ℝ × Plane × Plane => F q.1 q.2.1 q.2.2)
      (Ioi (0 : ℝ) ×ˢ (d.V ×ˢ U)))
    (hy : ∀ t, 0 < t → ∀ y ∉ tsupport b, ∀ z, F t y z = 0)
    (hz : ∀ t, 0 < t → ∀ y, ∀ z ∉ d.L, F t y z = 0) :
    Confined d.L F := by
  refine ⟨d.compact, ?_, ?_, hz⟩
  · intro q hq
    have ht : 0 < q.1 := hq.1
    have hNear : ∀ᶠ v : Args in 𝓝 q, 0 < v.1 :=
      continuous_fst.continuousAt.eventually (isOpen_Ioi.mem_nhds ht)
    have hLocal : ContinuousAt (fun v : Args => F v.1 v.2.1 v.2.2) q := by
      by_cases hleft : q.2.1 ∈ tsupport b
      · by_cases hright : q.2.2 ∈ d.L
        · exact h.continuousAt ((isOpen_Ioi.prod (d.opened.prod d.domain)).mem_nhds
            ⟨ht, d.inV hleft, d.inside hright⟩)
        · have hFar : ∀ᶠ v : Args in 𝓝 q, v.2.2 ∉ d.L :=
            (continuous_snd.comp continuous_snd).continuousAt.eventually
              (d.compact.isClosed.isOpen_compl.mem_nhds hright)
          apply (continuousAt_const (y := (0 : Fibre))).congr_of_eventuallyEq
          filter_upwards [hNear, hFar] with v hv hvr
          exact hz v.1 hv v.2.1 v.2.2 hvr
      · have hFar : ∀ᶠ v : Args in 𝓝 q, v.2.1 ∉ tsupport b :=
          (continuous_fst.comp continuous_snd).continuousAt.eventually
            ((isClosed_tsupport b).isOpen_compl.mem_nhds hleft)
        apply (continuousAt_const (y := (0 : Fibre))).congr_of_eventuallyEq
        filter_upwards [hNear, hFar] with v hv hvl
        exact hy v.1 hv v.2.1 hvl v.2.2
    exact hLocal.continuousWithinAt
  · intro t ht y hyl z
    exact hy t ht y (fun hys => hyl (d.contain hys)) z

private theorem moved_joint (G : Args → Fibre)
    (hG : ContinuousOn G (Ioi (0 : ℝ) ×ˢ (d.V ×ˢ (univ : Set Plane)))) :
    ContinuousOn (fun q : Args =>
      (b q.2.1 * volumeFactor (R q.2.1)) • (d.η ((R q.2.1).symm (q.2.2 - q.2.1)) •
        G (q.1, q.2.1, (R q.2.1).symm (q.2.2 - q.2.1)))) (Dom) := by
  let y : Args → Plane := fun q => q.2.1
  let z : Args → Plane := fun q => q.2.2
  let x : Args → Plane := fun q => (R (y q)).symm (z q - y q)
  have hy : Continuous y := continuous_fst.comp continuous_snd
  have hz : Continuous z := continuous_snd.comp continuous_snd
  have hYMaps : MapsTo y (Dom) U := fun _ hq => d.inU hq.2.1
  have hx : ContinuousOn x (Dom) :=
    (d.inverse.continuousOn.comp hy.continuousOn hYMaps).clm_apply (hz.sub hy).continuousOn
  have hMove : ContinuousOn (fun q : Args => (q.1, y q, x q)) (Dom) :=
    continuous_fst.continuousOn.prodMk (hy.continuousOn.prodMk hx)
  have hMoveMaps : MapsTo (fun q : Args => (q.1, y q, x q)) (Dom)
      (Ioi (0 : ℝ) ×ˢ (d.V ×ˢ (univ : Set Plane))) :=
    fun _ hq => ⟨hq.1, hq.2.1, mem_univ _⟩
  have hVol := (volumeFactor_continuous R U d.direct.continuousOn).comp hy.continuousOn hYMaps
  have hWeight := (d.weight.continuous.comp hy).continuousOn.mul hVol
  have hEta := d.smooth.continuous.comp_continuousOn hx
  exact hWeight.smul (hEta.smul (hG.comp hMove hMoveMaps))

variable (p : Plane → WavePoly)

local notation "P" => pulse R b d.η p

private theorem pulse_hasDerivAt (t : ℝ) (ht : 0 < t) (y z : Plane) :
    HasDerivAt (fun s => (P) s y z)
      ((b y * volumeFactor (R y)) • (d.η ((R y).symm (z - y)) •
        deriv (fun s => wave (p y) s ((R y).symm (z - y))) t)) t := by
  let x := (R y).symm (z - y)
  have hWave := (wave_time (p y) t ht x).hasDerivAt
  apply ((hWave.const_smul (d.η x)).const_smul (b y * volumeFactor (R y))).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  exact pulse_at R b d.η p s hs y z

theorem pulse_time (t : ℝ) (ht : 0 < t) (y z : Plane) :
    DifferentiableAt ℝ (fun s => pulse R b d.η p s y z) t :=
  (d.pulse_hasDerivAt p t ht y z).differentiableAt

theorem pulse_velocity (t : ℝ) (ht : 0 < t) (y z : Plane) :
    deriv (fun s => pulse R b d.η p s y z) t =
      (b y * volumeFactor (R y)) • (d.η ((R y).symm (z - y)) •
        deriv (fun s => wave (p y) s ((R y).symm (z - y))) t) :=
  (d.pulse_hasDerivAt p t ht y z).deriv

private theorem velocity_out (t : ℝ) (y z : Plane) (hz : z ∉ d.L) :
    deriv (fun s => pulse R b d.η p s y z) t = 0 := by
  have he : (fun s => pulse R b d.η p s y z) = fun _ => 0 :=
    funext (fun s => d.pulse_out p s y z hz)
  rw [he, deriv_const]

private theorem velocity_centre_zero (t : ℝ) (y z : Plane) (hy : y ∉ tsupport b) :
    deriv (fun s => pulse R b d.η p s y z) t = 0 := by
  have hb : b y = 0 := image_eq_zero_of_notMem_tsupport hy
  have he : (fun s => pulse R b d.η p s y z) = fun _ => 0 := by
    funext s
    rw [pulse_centre_zero R b d.η p s y hb]
    rfl
  rw [he, deriv_const]


theorem velocity_test (t : ℝ) (ht : 0 < t) (y : Plane) :
    TestIn U (fun z => deriv (fun s => pulse R b d.η p s y z) t) := by
  have hs : tsupport (fun z => deriv (fun s => pulse R b d.η p s y z) t) ⊆ d.L := by
    apply closure_minimal _ d.compact.isClosed
    intro z hz
    exact Classical.byContradiction (fun hn => hz (d.velocity_out p t y z hn))
  refine ⟨?_, d.compact.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans d.inside⟩
  have hx : ContDiff ℝ ∞ (fun z => (R y).symm (z - y)) :=
    (R y).symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  have he := funext (d.pulse_velocity p t ht y)
  rw [he]
  exact ((d.smooth.comp hx).smul ((wave_velocity_smooth (p y) t ht).comp hx)).const_smul
    (b y * volumeFactor (R y))

theorem pulse_confined (hp : ∀ m i, ParamPoly d.V (fun y => p y m i)) :
    Confined d.L (pulse R b d.η p) := by
  refine d.confine_local (pulse R b d.η p) ?_ ?_ (fun t _ y z hz => d.pulse_out p t y z hz)
  · exact (d.moved_joint _ (wave_joint d.V p hp)).congr
      (fun q hq => pulse_at R b d.η p q.1 hq.1 q.2.1 q.2.2)
  · intro t _ y hy z
    have hb : b y = 0 := image_eq_zero_of_notMem_tsupport hy
    rw [pulse_centre_zero R b d.η p t y hb]
    rfl

theorem velocity_confined (hp : ∀ m i, ParamPoly d.V (fun y => p y m i)) :
    Confined d.L (fun t y z => deriv (fun s => pulse R b d.η p s y z) t) := by
  refine d.confine_local _ ?_ (fun t _ y hy z => d.velocity_centre_zero p t y z hy)
    (fun t _ y z hz => d.velocity_out p t y z hz)
  exact (d.moved_joint _ (wave_velocity_joint d.V p hp)).congr
    (fun q hq => d.pulse_velocity p q.1 hq.1 q.2.1 q.2.2)

#print axioms confine_local
#print axioms pulse_time
#print axioms pulse_velocity
#print axioms velocity_test
#print axioms pulse_confined
#print axioms velocity_confined


end Knot036.Chart.Window
end
