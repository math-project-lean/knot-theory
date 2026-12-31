import KnotHolonomy.ProofExecution20261018.Task0302ElevenActualRawRootDirections
import KnotHolonomy.ProofExecution20261018.Task0302NorthChartFormula

/-!
# Actual north-chart signs in every original ordered root neighborhood

The chart is the literal original south-puncture chart applied to the actual
whole comparison Gauss map.  Positive radius and all directional inequalities
are supplied internally from its true raw difference.  The source windows
are open subsets of the same ordered point charts used to calibrate the
original integral B-minus-A class.  No numerical local degree is an input.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ElevenRootNorthChart

open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap (Torus Sphere2)
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open DifferentialGeometry.Topology
open ElevenClosedRootPoints ElevenGaussFiber ElevenRootChartDifference
open NorthChartFormula ElevenActualRawRootDirections

local notation "P" => NorthEquatorPlaneZ
local notation "E3" => TargetLinkingGaussMap.E3
variable (m : ℕ) (hm : 0 < m) (k : Fin m)

/-- The exact original north-chart expression of the same raw difference. -/
def chartFormula (v : P) : P :=
  northChartFormula (difference m hm k v)

theorem chartFormula_zero : chartFormula m hm k 0 = 0 := by
  rw [chartFormula, formula_decomposition]
  have h0 := difference_zero_horizontal m hm k (0 : Fin 2)
  have h1 := difference_zero_horizontal m hm k (1 : Fin 2)
  change difference m hm k 0 0 = 0 at h0
  change difference m hm k 0 1 = 0 at h1
  simp only [h0, h1, zero_smul, add_zero, smul_zero]

/-- Normalization and the exact original target homeomorphism, with no
target rotation or replacement map. -/
theorem chartFormula_normalized (v : P) (hz : 0 < difference m hm k v 2) :
    ∃ hs : rootGauss m hm ((rootChart m hm k).symm v) ∈ SouthComplementZ,
      spherePunctureHomeomorph (-standardNorthPoleZ)
        ⟨rootGauss m hm ((rootChart m hm k).symm v), hs⟩ = chartFormula m hm k v := by
  exact normalized_north_chart (difference m hm k v)
    (rootGauss m hm ((rootChart m hm k).symm v)) rfl hz

theorem chartFormula_eq_actual (v : P) (hz : 0 < difference m hm k v 2)
    (hs : rootGauss m hm ((rootChart m hm k).symm v) ∈ SouthComplementZ) :
    spherePunctureHomeomorph (-standardNorthPoleZ)
      ⟨rootGauss m hm ((rootChart m hm k).symm v), hs⟩ = chartFormula m hm k v := by
  obtain ⟨hs', he⟩ := chartFormula_normalized m hm k v hz
  exact he

/-- The two triangular signs in the native FIRST, SECOND coordinates,
obtained by multiplying the actual raw signs by the actual positive scale. -/
theorem chartFormula_eventually_positive_directional_sign :
    ∀ᶠ v : P in 𝓝 0,
      0 < difference m hm k v 2 ∧
      ((v : E3) 0 ≠ 0 → 0 < (v : E3) 0 * (chartFormula m hm k v : E3) 1) ∧
      ((v : E3) 0 = 0 → (v : E3) 1 ≠ 0 →
        0 < (v : E3) 1 * (chartFormula m hm k v : E3) 0) := by
  filter_upwards [difference_eventually_positive_directional_sign m hm k] with v hv
  have hs := northChartFormula_scale_pos (difference m hm k v) hv.1
  have h0 := formula_coordinate (difference m hm k v) (0 : Fin 2)
  have h1 := formula_coordinate (difference m hm k v) (1 : Fin 2)
  change (chartFormula m hm k v : E3) 0 =
    (2 / (‖difference m hm k v‖ + difference m hm k v 2)) * difference m hm k v 0 at h0
  change (chartFormula m hm k v : E3) 1 =
    (2 / (‖difference m hm k v‖ + difference m hm k v 2)) * difference m hm k v 1 at h1
  refine ⟨hv.1, ?_, ?_⟩
  · intro hx
    rw [h1]
    calc
      0 < (2 / (‖difference m hm k v‖ + difference m hm k v 2)) *
          ((v : E3) 0 * difference m hm k v 1) := mul_pos hs (hv.2.1 hx)
      _ = (v : E3) 0 *
          ((2 / (‖difference m hm k v‖ + difference m hm k v 2)) * difference m hm k v 1) := by ring
  · intro hx hy
    rw [h0]
    calc
      0 < (2 / (‖difference m hm k v‖ + difference m hm k v 2)) *
          ((v : E3) 1 * difference m hm k v 0) := mul_pos hs (hv.2.2 hx hy)
      _ = (v : E3) 1 *
          ((2 / (‖difference m hm k v‖ + difference m hm k v 2)) * difference m hm k v 0) := by ring

/-- A common genuine chart ball for height and both actual signs. -/
theorem exists_root_sign_ball :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : P) r ⊆ (rootChart m hm k).target ∧
      ∀ v ∈ Metric.ball (0 : P) r,
        0 < difference m hm k v 2 ∧
        ((v : E3) 0 ≠ 0 → 0 < (v : E3) 0 * (chartFormula m hm k v : E3) 1) ∧
        ((v : E3) 0 = 0 → (v : E3) 1 ≠ 0 →
          0 < (v : E3) 1 * (chartFormula m hm k v : E3) 0) := by
  have ht : ∀ᶠ v in 𝓝 (0 : P), v ∈ (rootChart m hm k).target :=
    (rootChart m hm k).open_target.mem_nhds (zero_mem_rootChart_target m hm k)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp
    (ht.and (chartFormula_eventually_positive_directional_sign m hm k))
  exact ⟨r, hr, fun v hv => (hb v hv).1, fun v hv => (hb v hv).2⟩

def rootSignRadius : ℝ := (exists_root_sign_ball m hm k).choose

theorem rootSignRadius_pos : 0 < rootSignRadius m hm k :=
  (exists_root_sign_ball m hm k).choose_spec.1

theorem rootSignRadius_spec :
    Metric.ball (0 : P) (rootSignRadius m hm k) ⊆ (rootChart m hm k).target ∧
      ∀ v ∈ Metric.ball (0 : P) (rootSignRadius m hm k),
        0 < difference m hm k v 2 ∧
        ((v : E3) 0 ≠ 0 → 0 < (v : E3) 0 * (chartFormula m hm k v : E3) 1) ∧
        ((v : E3) 0 = 0 → (v : E3) 1 ≠ 0 →
          0 < (v : E3) 1 * (chartFormula m hm k v : E3) 0) :=
  (exists_root_sign_ball m hm k).choose_spec.2

/-- The actual source window is the preimage of the internally chosen ball
inside the same original ordered chart source. -/
def rootWindow : Set Torus :=
  (rootChart m hm k).source ∩
    (rootChart m hm k) ⁻¹' Metric.ball (0 : P) (rootSignRadius m hm k)

theorem rootWindow_isOpen : IsOpen (rootWindow m hm k) :=
  (rootChart m hm k).isOpen_inter_preimage Metric.isOpen_ball

theorem rootPoint_mem_rootWindow : rootPoint m hm k ∈ rootWindow m hm k := by
  refine ⟨rootPoint_mem_chart_source m hm k, ?_⟩
  change rootChart m hm k (rootPoint m hm k) ∈ Metric.ball (0 : P) (rootSignRadius m hm k)
  rw [rootChart_center]
  exact Metric.mem_ball_self (rootSignRadius_pos m hm k)

theorem rootWindow_subset_source : rootWindow m hm k ⊆ (rootChart m hm k).source :=
  inter_subset_left

theorem rootWindow_south (q : Torus) (hq : q ∈ rootWindow m hm k) :
    rootGauss m hm q ∈ SouthComplementZ := by
  have hv := (rootSignRadius_spec m hm k).2 _ hq.2
  obtain ⟨hs, _⟩ := chartFormula_normalized m hm k ((rootChart m hm k) q) hv.1
  rwa [(rootChart m hm k).left_inv hq.1] at hs

/-- Literal actual target-chart equality on the actual source window. -/
theorem rootWindow_chart_eq (q : Torus) (hq : q ∈ rootWindow m hm k)
    (hs : rootGauss m hm q ∈ SouthComplementZ) :
    spherePunctureHomeomorph (-standardNorthPoleZ) ⟨rootGauss m hm q, hs⟩ =
      chartFormula m hm k ((rootChart m hm k) q) := by
  have hv := (rootSignRadius_spec m hm k).2 _ hq.2
  obtain ⟨hs', he⟩ := chartFormula_normalized m hm k ((rootChart m hm k) q) hv.1
  simpa only [(rootChart m hm k).left_inv hq.1] using he

/-- Each finite localization may choose any smaller source neighborhood;
the signs still concern its exact original Gauss target chart. -/
theorem rootWindow_chart_signs (q : Torus) (hq : q ∈ rootWindow m hm k)
    (hs : rootGauss m hm q ∈ SouthComplementZ) :
    let v := (rootChart m hm k) q
    let z := spherePunctureHomeomorph (-standardNorthPoleZ) ⟨rootGauss m hm q, hs⟩
    ((v : E3) 0 ≠ 0 → 0 < (v : E3) 0 * (z : E3) 1) ∧
      ((v : E3) 0 = 0 → (v : E3) 1 ≠ 0 → 0 < (v : E3) 1 * (z : E3) 0) := by
  dsimp only
  rw [rootWindow_chart_eq m hm k q hq hs]
  exact ((rootSignRadius_spec m hm k).2 _ hq.2).2

end KnotHolonomy.ProofExecution20261018.Task0302.ElevenRootNorthChart
