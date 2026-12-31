import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Physical E3 geometry for a clustered tuple BEFORE its first floor rounding.
Every point of the literal finite floor-coordinate box stays in the SAME
r+3δ carrier; a stronger r+5δ/2 norm bound is supplied. Repeated vertices,
all dimensions n (including zero), and degenerate tuples are included.
This Type0 auxiliary does not replace any ULiftu singular-chain model.
SOURCE-ONLY before future Root gate/registration; no native/import/probe run.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace M736FloorWordBoxMarginSource

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

private lemma coordinate_abs_le_norm (x : E3) (j : Fin 3) :
    |x j| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x j)

private lemma norm_le_two_mul_of_coords (x : E3) (d : ℝ) (hd : 0 ≤ d)
    (hx : ∀ j : Fin 3, |x j| ≤ d) : ‖x‖ ≤ 2 * d := by
  have hsq : ∀ j : Fin 3, (x j) ^ 2 ≤ d ^ 2 := by
    intro j
    have h := (sq_le_sq₀ (abs_nonneg (x j)) hd).2 (hx j)
    simpa only [sq_abs] using h
  have hnorm_sq : ‖x‖ ^ 2 ≤ 3 * d ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      (∑ j : Fin 3, (x j) ^ 2) ≤ ∑ j : Fin 3, d ^ 2 :=
        Finset.sum_le_sum (fun j _ => hsq j)
      _ = 3 * d ^ 2 := by simp [nsmul_eq_mul]
  apply (sq_le_sq₀ (norm_nonneg x) (by positivity : 0 ≤ 2 * d)).mp
  nlinarith [sq_nonneg d]

/-- The floor estimates are one-sided in the original coordinate. -/
private lemma scalar_floor_bounds (δ a : ℝ) (hδ : 0 < δ) :
    a - δ ≤ δ * (Int.floor (a / δ) : ℝ) ∧
      δ * (Int.floor (a / δ) : ℝ) ≤ a := by
  have hlow : (Int.floor (a / δ) : ℝ) * δ ≤ a :=
    (le_div_iff₀ hδ).mp (Int.floor_le (a / δ))
  have hupp : a < ((Int.floor (a / δ) : ℝ) + 1) * δ :=
    (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (a / δ))
  constructor <;> nlinarith [hlow, hupp]

private lemma floor_vertex_cluster_bound (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (v : Fin (n + 1) → E3)
    (hcluster : ∀ i : Fin (n + 1), ‖v i - v 0‖ ≤ δ / 4)
    (j : Fin 3) (i : Fin (n + 1)) :
    v 0 j - (δ + δ / 4) ≤ δ * (Int.floor (v i j / δ) : ℝ) ∧
      δ * (Int.floor (v i j / δ) : ℝ) ≤ v 0 j + (δ + δ / 4) := by
  have hcoord : |v i j - v 0 j| ≤ δ / 4 := by
    have h := (coordinate_abs_le_norm (v i - v 0) j).trans (hcluster i)
    change |v i j - v 0 j| ≤ δ / 4 at h
    exact h
  obtain ⟨hleft, hright⟩ := abs_le.mp hcoord
  obtain ⟨hlow, hupp⟩ := scalar_floor_bounds δ (v i j) hδ
  constructor <;> linarith

/-- Common lower/upper bounds survive finite min/max, for every n. -/
private lemma floor_box_displacement (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (v : Fin (n + 1) → E3)
    (hcluster : ∀ i : Fin (n + 1), ‖v i - v 0‖ ≤ δ / 4) (x : E3)
    (hx : ∀ j : Fin 3,
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin (n + 1) => δ * (Int.floor (v i j / δ) : ℝ)) ≤ x j ∧
      x j ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (n + 1) => δ * (Int.floor (v i j / δ) : ℝ))) :
    ∀ j : Fin 3, |(x - v 0) j| ≤ δ + δ / 4 := by
  intro j
  have hmin : v 0 j - (δ + δ / 4) ≤
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin (n + 1) => δ * (Int.floor (v i j / δ) : ℝ)) :=
    Finset.le_inf' Finset.univ_nonempty
      (fun i : Fin (n + 1) => δ * (Int.floor (v i j / δ) : ℝ))
      (fun i _ => (floor_vertex_cluster_bound δ hδ n v hcluster j i).1)
  have hmax : Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (n + 1) => δ * (Int.floor (v i j / δ) : ℝ)) ≤
        v 0 j + (δ + δ / 4) :=
    Finset.sup'_le Finset.univ_nonempty
      (fun i : Fin (n + 1) => δ * (Int.floor (v i j / δ) : ℝ))
      (fun i _ => (floor_vertex_cluster_bound δ hδ n v hcluster j i).2)
  change |x j - v 0 j| ≤ δ + δ / 4
  apply abs_le.mpr
  obtain ⟨hxlo, hxhi⟩ := hx j
  constructor <;> linarith

private lemma floor_box_margin (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (v : Fin (n + 1) → E3) (c : E3) (r : ℝ)
    (hv : ∀ i : Fin (n + 1), ‖v i - c‖ ≤ r)
    (hcluster : ∀ i : Fin (n + 1), ‖v i - v 0‖ ≤ δ / 4) (x : E3)
    (hx : ∀ j : Fin 3,
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin (n + 1) => δ * (Int.floor (v i j / δ) : ℝ)) ≤ x j ∧
      x j ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (n + 1) => δ * (Int.floor (v i j / δ) : ℝ))) :
    ‖x - c‖ ≤ r + 5 * δ / 2 := by
  have hdis : ‖x - v 0‖ ≤ 2 * (δ + δ / 4) :=
    norm_le_two_mul_of_coords (x - v 0) (δ + δ / 4) (by positivity)
      (floor_box_displacement δ hδ n v hcluster x hx)
  calc
    ‖x - c‖ = ‖(x - v 0) + (v 0 - c)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖x - v 0‖ + ‖v 0 - c‖ := norm_add_le _ _
    _ ≤ 2 * (δ + δ / 4) + r := add_le_add hdis (hv 0)
    _ = r + 5 * δ / 2 := by linarith

end M736FloorWordBoxMarginSource

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualFloorWordBoxMargin

open M736FloorWordBoxMarginSource in
/-- Entire literal floor-coordinate boxes have genuine room in the carrier. -/
theorem actual_floor_word_box_margin :
let E := EuclideanSpace ℝ (Fin 3)
∀ (δ : ℝ), 0 < δ → ∀ (n : ℕ) (v : Fin (n + 1) → E) (c : E) (r : ℝ),
  (∀ i : Fin (n + 1), ‖v i - c‖ ≤ r) →
  (∀ i : Fin (n + 1), ‖v i - v 0‖ ≤ δ / 4) →
  let lo : Fin 3 → ℝ := fun j =>
    Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin (n + 1) => δ * (Int.floor (v i j / δ) : ℝ))
  let hi : Fin 3 → ℝ := fun j =>
    Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (n + 1) => δ * (Int.floor (v i j / δ) : ℝ))
  let B : Set E := Set.ofPred (fun x => ∀ j : Fin 3, lo j ≤ x j ∧ x j ≤ hi j)
  (∀ (x : E), x ∈ B → ‖x - c‖ ≤ r + 5 * δ / 2) ∧
  (∀ (O : Set E), Metric.closedBall c (r + 3 * δ) ⊆ O → B ⊆ O) := by
  dsimp only
  intro δ hδ n v c r hv hcluster
  constructor
  · intro x hx
    exact floor_box_margin δ hδ n v c r hv hcluster x hx
  · intro O hO x hx
    apply hO
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hstrong := floor_box_margin δ hδ n v c r hv hcluster x hx
    linarith

end KnotHolonomy.ProofExecution20261021.Task0304ActualFloorWordBoxMargin
