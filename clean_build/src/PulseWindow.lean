import ParamSolution
import FreezeChart
import CompactWindow
import PulseInitial
import WaveDerivatives
import MatrixSquare
import FlatNormal

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff
namespace Knot036.Chart
open Gaussian

structure Window (U : Set Plane) (R : Plane → Frame4) (b : Plane → ℝ) where
  V : Set Plane
  L : Set Plane
  a : ℝ
  η : Plane → ℝ
  domain : IsOpen U
  opened : IsOpen V
  support : HasCompactSupport b
  inV : tsupport b ⊆ V
  inU : V ⊆ U
  compact : IsCompact L
  inside : L ⊆ U
  contain : tsupport b ⊆ L
  positive : 0 < a
  weight : ContDiff ℝ ∞ b
  direct : ContDiffOn ℝ ∞ (fun y => (R y).toContinuousLinearMap) U
  inverse : ContDiffOn ℝ ∞ (fun y => (R y).symm.toContinuousLinearMap) U
  smooth : ContDiff ℝ ∞ η
  one : EqOn η (fun _ => 1) (Metric.ball 0 a)
  small : tsupport η ⊆ Metric.closedBall 0 (2*a)
  move : ∀ y ∈ V, ∀ z ∈ Metric.closedBall 0 (4*a), y + R y z ∈ U
  guard : ∀ y ∈ tsupport b, ∀ z ∈ Metric.closedBall 0 (2*a), y + R y z ∈ L

variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ}

theorem window_exists (hu : IsOpen U) (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b)
    (hku : tsupport b ⊆ U)
    (hr : ContDiffOn ℝ ∞ (fun y => (R y).toContinuousLinearMap) U)
    (hi : ContDiffOn ℝ ∞ (fun y => (R y).symm.toContinuousLinearMap) U) :
    Nonempty (Window U R b) := by
  obtain ⟨V,L,a,η,hv,hKV,hVU,hL,hLU,hKL,ha,hη,h1,h2,h3,h4⟩ :=
    compact_window U hu (tsupport b) hk hku R hr.continuousOn
  exact ⟨⟨V,L,a,η,hu,hv,hk,hKV,hVU,hL,hLU,hKL,ha,hb,hr,hi,hη,h1,h2,h3,h4⟩⟩

namespace Window
variable (d : Window U R b)

theorem cutoff_compact : HasCompactSupport d.η :=
  (isCompact_closedBall (0:Plane) (2*d.a)).of_isClosed_subset (isClosed_tsupport _) d.small

include d in
theorem foot (y : Plane) (hy : b y ≠ 0) : y ∈ U :=
  d.inU (d.inV (subset_tsupport b hy))

theorem shift (y : Plane) (hy : b y ≠ 0) (x : Plane) (hx : x ∈ tsupport d.η) :
    y + R y x ∈ U :=
  d.inside (d.guard y (subset_tsupport b hy) x (d.small hx))

theorem initial (p : Plane → WavePoly) (k : Fin 12)
    (hp : ∀ y, p y 0 = Gaussian.initial (unitMass k))
    (y : Plane) (r : Plane → Fibre) (hr : ContDiffOn ℝ ∞ r U) :
    Tendsto (fun t => ∫ z in U, inner ℝ (r z) (pulse R b d.η p t y z))
      (𝓝[>] (0:ℝ)) (𝓝 (b y * r y k)) :=
  pulse_initial U d.domain R b d.η p k y (d.foot y) d.smooth.continuous
    (d.one (Metric.mem_ball_self d.positive)) d.cutoff_compact (d.shift y) (hp y) r hr

theorem pulse_out (p : Plane → WavePoly) (t : ℝ) (y z : Plane) (hz : z ∉ d.L) :
    pulse R b d.η p t y z = 0 := by
  by_cases ht : 0 < t
  · by_cases hy : b y = 0
    · rw [pulse_centre_zero R b d.η p t y hy]; rfl
    let x := (R y).symm (z-y)
    have he : y + R y x = z := by simp only [x, ContinuousLinearEquiv.apply_symm_apply]; abel
    have hx : d.η x = 0 := by
      by_contra hn
      exact hz (he ▸ d.guard y (subset_tsupport b hy) x (d.small (subset_tsupport d.η hn)))
    rw [pulse_at R b d.η p t ht, hx, zero_smul, smul_zero]
  rw [pulse_zero R b d.η p t (not_lt.mp ht)]; rfl

theorem pulse_supported (p : Plane → WavePoly) (t : ℝ) (y : Plane) :
    tsupport (pulse R b d.η p t y) ⊆ d.L := by
  refine closure_minimal (fun z hz => ?_) d.compact.isClosed
  exact Classical.byContradiction fun h => hz (d.pulse_out p t y z h)

theorem pulse_test (p : Plane → WavePoly) (t : ℝ) (y : Plane) :
    TestIn U (pulse R b d.η p t y) := by
  have hs := d.pulse_supported p t y
  refine ⟨?_,d.compact.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans d.inside⟩
  by_cases ht : 0 < t
  · have hc : ContDiff ℝ ∞ (fun z => (R y).symm (z-y)) :=
      (R y).symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
    have h := ((d.smooth.comp hc).smul ((wave_smooth (p y) t ht).comp hc)).const_smul
      (b y * volumeFactor (R y))
    have eq := funext (pulse_at R b d.η p t ht y)
    rw [eq]
    exact h
  · rw [pulse_zero R b d.η p t (not_lt.mp ht)]; exact contDiff_const

end Window
#print axioms Window
#print axioms window_exists
#print axioms Window.cutoff_compact
#print axioms Window.foot
#print axioms Window.shift
#print axioms Window.initial
#print axioms Window.pulse_out
#print axioms Window.pulse_supported
#print axioms Window.pulse_test
end Knot036.Chart
end
