import KnotHolonomy.ProofExecution20261018.Task0302FlattenedGaussFiber

/-!
# The actual whole Gauss difference in each original ordered root chart

The raw difference is pulled back through the inverse of the very chart
used to calibrate the original B-minus-A source class. Its central value
uses the actual finite-width amplitude, and a positive-height chart ball
is supplied from the genuine whole-map continuity. No derivative, framing,
local integer or desired isolation condition is taken as input.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.RootChartDifference

open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open ActualStandardBandRoots CollaredStandardRoots StandardClosedRootPoints
open FlattenedGaussFiber VerticalPhaseGauss
open UniformPhaseBowlAvoidance PhaseBandSeparation

local notation "P" => NorthEquatorPlaneZ
variable (m : ℕ) (hm : 0 < m) (k : Fin m)
local notation "w" => rootPhysicalWidth m hm

/-- The actual normalized Gauss model's raw SECOND-minus-FIRST difference,
pulled back through the original calibrated chart. -/
def difference (v : P) : TargetLinkingGaussMap.E3 :=
  r3ToE3 (rootDifference m hm ((rootChart m hm k).symm v))

theorem difference_eq_flattenedDifference (v : P) :
    difference m hm k v = flattenedDifference m hm (rootWidthBound m hm)
      (rootWidthBound_pos m hm) ((rootChart m hm k).symm v) := rfl

theorem rootChart_symm_zero : (rootChart m hm k).symm 0 = rootPoint m hm k := by
  rw [← rootChart_center m hm k]
  exact (rootChart m hm k).left_inv (rootPoint_mem_chart_source m hm k)

theorem zero_mem_rootChart_target : (0 : P) ∈ (rootChart m hm k).target := by
  rw [← rootChart_center m hm k]
  exact (rootChart m hm k).map_source (rootPoint_mem_chart_source m hm k)

theorem difference_continuousOn : ContinuousOn (difference m hm k) (rootChart m hm k).target := by
  change ContinuousOn
    (fun v => flattenedDifference m hm (rootWidthBound m hm) (rootWidthBound_pos m hm)
      ((rootChart m hm k).symm v)) (rootChart m hm k).target
  exact (flattenedDifference m hm (rootWidthBound m hm) (rootWidthBound_pos m hm)).continuous.comp_continuousOn
    (rootChart m hm k).symm.continuousOn

theorem difference_continuousAt_zero : ContinuousAt (difference m hm k) (0 : P) :=
  ((difference_continuousOn m hm k) 0 (zero_mem_rootChart_target m hm k)).continuousAt
    ((rootChart m hm k).open_target.mem_nhds (zero_mem_rootChart_target m hm k))

/-- The central displacement has exactly the original positive finite amplitude. -/
theorem difference_zero :
    difference m hm k 0 = r3ToE3 ![0, 0, phaseAmplitude m hm (standardRoot m hm k) (w : ℝ)] := by
  unfold difference
  rw [rootChart_symm_zero]
  have hp : rootPoint m hm k =
      ((((standardRoot m hm k : ℝ) / 2 : ℝ) : LoopCircle),
        (((secondRootTime m hm k : ℝ) / 2 : ℝ) : LoopCircle)) := rfl
  rw [hp, rootDifference_half]
  exact congrArg r3ToE3 (bandCoreDifference_at_root m hm k (w : ℝ) (rootPhysicalWidth_bound m hm))

theorem difference_zero_height_pos : 0 < difference m hm k 0 2 := by
  rw [difference_zero]
  change 0 < phaseAmplitude m hm (standardRoot m hm k) (w : ℝ)
  exact phaseAmplitude_pos m hm _ w (rootPhysicalWidth_pos m hm)

theorem difference_zero_horizontal (i : Fin 2) : difference m hm k 0 i.castSucc = 0 := by
  rw [difference_zero]
  fin_cases i <;> rfl

theorem difference_eventually_positive : ∀ᶠ v in 𝓝 (0 : P), 0 < difference m hm k v 2 := by
  have hc : ContinuousAt (fun v : P => difference m hm k v 2) 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).continuousAt.comp
      (difference_continuousAt_zero m hm k)
  exact hc.eventually (isOpen_Ioi.mem_nhds (difference_zero_height_pos m hm k))

/-- A genuine open ball in the actual ordered source chart, with strict
north-hemisphere displacement throughout. -/
theorem exists_positive_chart_ball :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : P) r ⊆ (rootChart m hm k).target ∧
      ∀ v ∈ Metric.ball (0 : P) r, 0 < difference m hm k v 2 := by
  have ht : ∀ᶠ v in 𝓝 (0 : P), v ∈ (rootChart m hm k).target :=
    (rootChart m hm k).open_target.mem_nhds (zero_mem_rootChart_target m hm k)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (ht.and (difference_eventually_positive m hm k))
  exact ⟨r, hr, fun v hv => (hball v hv).1, fun v hv => (hball v hv).2⟩

end KnotHolonomy.ProofExecution20261018.Task0302.RootChartDifference
