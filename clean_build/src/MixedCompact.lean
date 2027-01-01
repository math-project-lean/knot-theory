import GraphBounds
import CompactDomination
import Mathlib.Tactic.Ring

noncomputable section

open Set Filter
open scoped Topology

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace Knot036.Excision

theorem compact_small_on_core {X Y Z ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X →L[ℝ] Y) (K : X →L[ℝ] Z) (hk : IsCompactOperator K)
    (a : ι → X) (ha : DenseRange a)
    (h : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 ≤ c ∧ ∀ i,
      ‖F (a i)‖ ≤ ε * ‖a i‖ + c * ‖K (a i)‖) :
    IsCompactOperator F := by
  classical
  let U : Set X := Metric.ball 0 1
  obtain ⟨S, hS, hKU⟩ := hk.image_ball_subset_compact (f := K.toLinearMap) 1
  have hBoundedK : TotallyBounded (K '' U) := hS.totallyBounded.subset hKU
  have hBoundedF : TotallyBounded (F '' U) := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    have hε₄ : 0 < ε / 4 := div_pos hε (by norm_num)
    obtain ⟨c, hc, hCore⟩ := h (ε / 4) hε₄
    let dominated : Set X := {x | ‖F x‖ ≤ ε / 4 * ‖x‖ + c * ‖K x‖}
    have hClosed : IsClosed dominated := isClosed_le F.continuous.norm
      ((continuous_const.mul continuous_norm).add (continuous_const.mul K.continuous.norm))
    have hCoreSet : range a ⊆ dominated := by
      rintro _ ⟨i, rfl⟩
      exact hCore i
    have hDistance (x y : X) : dist (F x) (F y) ≤
        ε / 4 * dist x y + c * dist (K x) (K y) := by
      rw [dist_eq_norm_sub, dist_eq_norm_sub, dist_eq_norm_sub, ← F.map_sub, ← K.map_sub]
      exact closure_minimal hCoreSet hClosed (ha (x - y))
    have hc₁ : 0 < c + 1 := add_pos_of_nonneg_of_pos hc zero_lt_one
    let δ := (ε / 2) / (c + 1)
    have hδ : 0 < δ := div_pos (div_pos hε (by norm_num)) hc₁
    have hRadius : (c + 1) * δ = ε / 2 := by
      dsimp only [δ]
      rw [mul_comm, div_mul_cancel₀ _ hc₁.ne']
    obtain ⟨t, ht, hFinite, hCover⟩ := Metric.finite_approx_of_totallyBounded hBoundedK δ hδ
    have hLift (y : t) : ∃ x ∈ U, K x = (y : Z) := ht y.property
    choose rep hRepMem hRep using hLift
    let centres : t → Y := fun y => F (rep y)
    letI : Finite t := hFinite.to_subtype
    refine ⟨range centres, finite_range centres, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hCover ⟨x, hx, rfl⟩)
    let z : t := ⟨y, hy⟩
    refine mem_iUnion₂.mpr ⟨centres z, mem_range_self z, ?_⟩
    have hNear : dist (K x) (K (rep z)) < δ := by
      rw [hRep z]
      exact hxy
    have hUnit : dist x (rep z) < 2 := by
      calc
        _ ≤ dist x (0 : X) + dist (0 : X) (rep z) := dist_triangle _ _ _
        _ = dist x (0 : X) + dist (rep z) (0 : X) := by rw [dist_comm (0 : X) (rep z)]
        _ < 1 + 1 := add_lt_add hx (hRepMem z)
        _ = 2 := by norm_num
    have hTail : c * dist (K x) (K (rep z)) ≤ (c + 1) * δ :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1))
        dist_nonneg).trans (mul_le_mul_of_nonneg_left hNear.le hc₁.le)
    change dist (F x) (F (rep z)) < ε
    calc
      _ ≤ ε / 4 * dist x (rep z) + c * dist (K x) (K (rep z)) := hDistance _ _
      _ < ε / 4 * 2 + (c + 1) * δ :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hUnit hε₄) hTail
      _ = ε := by rw [hRadius]; ring
  refine ⟨closure (F '' U), hBoundedF.closure.isCompact_of_isClosed isClosed_closure, ?_⟩
  exact mem_of_superset (Metric.ball_mem_nhds (0 : X) zero_lt_one)
    (fun x hx => subset_closure ⟨x, hx, rfl⟩)

theorem compact_mixed_on_core {X Y Z ι W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : X →L[ℝ] Y) (K : X →L[ℝ] Z) (hk : IsCompactOperator K)
    (a : ι → X) (ha : DenseRange a) (J : X →L[ℝ] W) (C : ℝ)
    (h : ∀ i, ‖F (a i)‖ ^ 2 ≤ C * ‖J (a i)‖ * ‖K (a i)‖) :
    IsCompactOperator F := by
  apply compact_small_on_core F K hk a ha
  intro ε hε
  let D := max C 0 * ‖J‖
  have hD : 0 ≤ D := mul_nonneg (le_max_right C 0) (norm_nonneg _)
  have hDiv : 0 ≤ D / ε := div_nonneg hD hε.le
  refine ⟨D / ε, hDiv, ?_⟩
  intro i
  let x := ‖a i‖
  let y := ‖K (a i)‖
  have hSquared : ‖F (a i)‖ ^ 2 ≤ D * x * y := by
    calc
      _ ≤ C * ‖J (a i)‖ * y := h i
      _ ≤ max C 0 * ‖J (a i)‖ * y :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ max C 0 * (‖J‖ * x) * y :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (J.le_opNorm (a i)) (le_max_right C 0)) (norm_nonneg _)
      _ = D * x * y := by dsimp only [D]; ring
  have hScale : ε * (D / ε) = D := by rw [mul_comm, div_mul_cancel₀ _ hε.ne']
  have hProduct : D * x * y = (ε * x) * (D / ε * y) := by
    calc
      _ = (ε * (D / ε)) * x * y := by rw [hScale]
      _ = _ := by ring
  have hx : 0 ≤ ε * x := mul_nonneg hε.le (norm_nonneg _)
  have hy : 0 ≤ D / ε * y := mul_nonneg hDiv (norm_nonneg _)
  have hsum : 0 ≤ ε * x + D / ε * y := add_nonneg hx hy
  apply (sq_le_sq₀ (norm_nonneg _) hsum).mp
  calc
    _ ≤ D * x * y := hSquared
    _ = (ε * x) * (D / ε * y) := hProduct
    _ ≤ (ε * x + D / ε * y) * (ε * x + D / ε * y) :=
      mul_le_mul (le_add_of_nonneg_right hy) (le_add_of_nonneg_left hx) hy hsum
    _ = _ := (pow_two _).symm

#print axioms compact_small_on_core
#print axioms compact_mixed_on_core

end Knot036.Excision
end
