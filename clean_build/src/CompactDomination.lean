import Mathlib.Analysis.Normed.Operator.Compact.Basic

noncomputable section

open Set Filter
open scoped Topology

set_option autoImplicit false

namespace Knot036.Excision

theorem compact_on_core {X Y Z ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X →L[ℝ] Y) (K : X →L[ℝ] Z) (hk : IsCompactOperator K)
    (a : ι → X) (ha : DenseRange a) (C : ℝ)
    (h : ∀ i, ‖F (a i)‖ ≤ C * ‖K (a i)‖) : IsCompactOperator F := by
  classical
  let dominated : Set X := {x | ‖F x‖ ≤ C * ‖K x‖}
  have hClosed : IsClosed dominated :=
    isClosed_le F.continuous.norm (continuous_const.mul K.continuous.norm)
  have hCore : range a ⊆ dominated := by
    rintro _ ⟨i, rfl⟩
    exact h i
  have hAll (x : X) : ‖F x‖ ≤ C * ‖K x‖ :=
    closure_minimal hCore hClosed (ha x)
  let c : ℝ := max C 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right C 1)
  have hDistance (x x' : X) : dist (F x) (F x') ≤ c * dist (K x) (K x') := by
    rw [dist_eq_norm_sub, dist_eq_norm_sub, ← F.map_sub, ← K.map_sub]
    exact (hAll (x - x')).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _))
  let U : Set X := Metric.ball 0 1
  obtain ⟨S, hS, hKU⟩ := hk.image_ball_subset_compact (f := K.toLinearMap) 1
  have hBoundedK : TotallyBounded (K '' U) := hS.totallyBounded.subset hKU
  have hBoundedF : TotallyBounded (F '' U) := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨t, ht, hFinite, hCover⟩ :=
      Metric.finite_approx_of_totallyBounded hBoundedK (ε / c) (div_pos hε hc)
    have hLift (y : t) : ∃ x ∈ U, K x = (y : Z) := ht y.property
    choose rep _hRepMem hRep using hLift
    let centres : t → Y := fun y => F (rep y)
    letI : Finite t := hFinite.to_subtype
    refine ⟨range centres, finite_range centres, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hCover ⟨x, hx, rfl⟩)
    let z : t := ⟨y, hy⟩
    refine mem_iUnion₂.mpr ⟨centres z, mem_range_self z, ?_⟩
    have hNear : dist (K x) (K (rep z)) < ε / c := by
      rw [hRep z]
      exact hxy
    change dist (F x) (F (rep z)) < ε
    calc
      _ ≤ c * dist (K x) (K (rep z)) := hDistance _ _
      _ < c * (ε / c) := mul_lt_mul_of_pos_left hNear hc
      _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hc.ne']
  refine ⟨closure (F '' U), hBoundedF.closure.isCompact_of_isClosed isClosed_closure, ?_⟩
  exact mem_of_superset (Metric.ball_mem_nhds (0 : X) zero_lt_one)
    (fun x hx => subset_closure ⟨x, hx, rfl⟩)

#print axioms compact_on_core

end Knot036.Excision

end
