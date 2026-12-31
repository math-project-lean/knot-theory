import KnotHolonomy.Dots.Development.FlatCorrespondence.RepresentationBundle
import KnotHolonomy.Dots.Development.ManifoldConnections.ComplementCharts
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology

/-!
# Actual simply connected chart neighborhoods

A normed real model gives genuine convex balls inside chart targets. Transporting
those balls by the actual chart homeomorphisms constructs an open simply connected
cover. This discharges the local-cover input on the actual knot complement without
asserting global path connectedness or identifying its fundamental group.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology ChartedSpace
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- A positive radius whose actual chart ball remains inside the chart target. -/
theorem exists_chartBall_radius (x : M) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (chartAt E x x) r ⊆ (chartAt E x).target :=
  Metric.mem_nhds_iff.mp ((chartAt E x).open_target.mem_nhds
    ((chartAt E x).map_source (mem_chart_source E x)))

def chartBallRadius (x : M) : ℝ := (exists_chartBall_radius (E := E) x).choose

theorem chartBallRadius_pos (x : M) : 0 < chartBallRadius (E := E) x :=
  (exists_chartBall_radius (E := E) x).choose_spec.1

theorem chartBall_subset_target (x : M) :
    Metric.ball (chartAt E x x) (chartBallRadius (E := E) x) ⊆ (chartAt E x).target :=
  (exists_chartBall_radius (E := E) x).choose_spec.2

/-- Actual inverse chart restricted to an actual open convex ball. -/
def chartBallParametrization (x : M) : OpenPartialHomeomorph E M :=
  (chartAt E x).symm.restrOpen
    (Metric.ball (chartAt E x x) (chartBallRadius (E := E) x)) Metric.isOpen_ball

@[simp] theorem chartBallParametrization_source (x : M) :
    (chartBallParametrization (E := E) x).source =
      Metric.ball (chartAt E x x) (chartBallRadius (E := E) x) := by
  simp only [chartBallParametrization, OpenPartialHomeomorph.restrOpen_source,
    OpenPartialHomeomorph.symm_source]
  exact inter_eq_right.mpr (chartBall_subset_target x)

theorem mem_chartBall_target (x : M) :
    x ∈ (chartBallParametrization (E := E) x).target := by
  have hx : chartAt E x x ∈ (chartBallParametrization (E := E) x).source := by
    rw [chartBallParametrization_source]
    exact Metric.mem_ball_self (chartBallRadius_pos x)
  have hh := (chartBallParametrization (E := E) x).map_source hx
  change (chartAt E x).symm (chartAt E x x) ∈ _ at hh
  rwa [(chartAt E x).left_inv (mem_chart_source E x)] at hh

/-- Contractibility and simple connectivity are transported by the actual local homeomorphism. -/
theorem chartBall_target_simplyConnected (x : M) :
    IsSimplyConnected (chartBallParametrization (E := E) x).target := by
  have hc : ContractibleSpace (chartBallParametrization (E := E) x).source := by
    rw [chartBallParametrization_source]
    exact (convex_ball (chartAt E x x) (chartBallRadius (E := E) x)).contractibleSpace
      ⟨chartAt E x x, Metric.mem_ball_self (chartBallRadius_pos x)⟩
  let := hc
  let : ContractibleSpace (chartBallParametrization (E := E) x).target :=
    (chartBallParametrization (E := E) x).toHomeomorphSourceTarget.symm.contractibleSpace
  change SimplyConnectedSpace (chartBallParametrization (E := E) x).target
  infer_instance

/-- The actual chart-ball cover of any manifold modeled on a real normed vector space. -/
def manifoldSimplyConnectedOpenCover : SimplyConnectedOpenCover M M where
  baseSet x := (chartBallParametrization (E := E) x).target
  isOpen_baseSet x := (chartBallParametrization (E := E) x).open_target
  simplyConnected := chartBall_target_simplyConnected
  indexAt := id
  mem_baseSet_at := mem_chartBall_target

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ManifoldConnections

/-- This is the actual existing Complement K and its actual inherited chart structure. -/
def complementSimplyConnectedOpenCover (K : Representative) :
    SimplyConnectedOpenCover (Complement K) (Complement K) :=
  manifoldSimplyConnectedOpenCover (E := ComplementCoordinates)

/-- Actual local path connectivity of the existing knot complement. -/
theorem complement_locallyPathConnected (K : Representative) :
    LocallyPathConnectedSpace (Complement K) :=
  ChartedSpace.locallyPathConnectedSpace ComplementCoordinates (Complement K)

end KnotHolonomy.Dots.Development.FlatCorrespondence
