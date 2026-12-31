import KnotHolonomy.Dots.Development.ImmersedCobordism.DoublePointNormalForm

/-! # Positive disjoint closed neighborhoods of an actual finite metric set -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

/-- A finite metric set admits positive pairwise-disjoint closed balls centered
at its literal points. This includes the empty and singleton cases. -/
theorem finite_exists_disjoint_closedBalls {X : Type*} [MetricSpace X]
    (S : Set X) (hS : S.Finite) :
    ∃ r : S → ℝ, (∀ x, 0 < r x) ∧
      Pairwise (fun x y : S => Disjoint (Metric.closedBall (x : X) (r x))
        (Metric.closedBall (y : X) (r y))) := by
  have hsep : ∀ x : S, ∃ a : ℝ, 0 < a ∧ ∀ y : S, x ≠ y → a ≤ dist (x : X) y := by
    intro x
    have hopen : IsOpen (S \ {(x : X)})ᶜ := (hS.sdiff).isClosed.isOpen_compl
    have hx : (x : X) ∈ (S \ {(x : X)})ᶜ := by simp
    obtain ⟨a, ha, hsub⟩ := Metric.isOpen_iff.mp hopen _ hx
    refine ⟨a, ha, ?_⟩
    intro y hxy
    by_contra h
    have hyball : (y : X) ∈ Metric.ball (x : X) a := by
      simpa only [Metric.mem_ball, dist_comm] using lt_of_not_ge h
    have hynot := hsub hyball
    exact hynot ⟨y.property, fun heq => hxy (Subtype.ext heq.symm)⟩
  choose a ha hdist using hsep
  refine ⟨fun x => a x / 3, fun x => div_pos (ha x) (by norm_num), ?_⟩
  intro x y hxy
  apply Metric.closedBall_disjoint_closedBall
  have hx := hdist x y hxy
  have hy := hdist y x hxy.symm
  rw [dist_comm (y : X) (x : X)] at hy
  have hpos : 0 < dist (x : X) (y : X) := dist_pos.mpr (fun heq => hxy (Subtype.ext heq))
  dsimp
  linarith

end KnotHolonomy.Dots.Development.ImmersedCobordism
