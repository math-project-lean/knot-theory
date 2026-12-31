import KnotHolonomy.ProofExecution20261113.OriginalOneRealSignKeepsTheWholeRampAwayFromZero
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
open Set Filter
open scoped ContDiff
open KnotHolonomy.ProofExecution20261113.OriginalOneRealSignKeepsTheWholeRampAwayFromZero
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Quat" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalOneTriangularSequenceControlsEveryLastWindowWithACommonSign

universe u

private lemma triangle_tendsto (n₀ : ℕ) :
    Tendsto (fun r : ℕ => max n₀ (max (Nat.unpair r).1 (Nat.unpair r).2))
      atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro a
  filter_upwards [eventually_ge_atTop (Nat.pair a a)] with r hr
  by_contra! h
  have hmax := lt_of_le_of_lt (le_max_right _ _) h
  have hleft : (Nat.unpair r).1 < a :=
    lt_of_le_of_lt (le_max_left _ _) hmax
  have hright : (Nat.unpair r).2 < a :=
    lt_of_le_of_lt (le_max_right _ _) hmax
  have hsmall : r < Nat.pair a a := by
    calc
      r = Nat.pair (Nat.unpair r).1 (Nat.unpair r).2 := (Nat.pair_unpair r).symm
      _ < Nat.pair a (Nat.unpair r).2 := Nat.pair_lt_pair_left _ hleft
      _ < Nat.pair a a := Nat.pair_lt_pair_right _ hright
  exact (not_lt_of_ge hr) hsmall

private lemma triangle_valid (n₀ r : ℕ) :
    let i := max n₀ (max (Nat.unpair r).1 (Nat.unpair r).2)
    n₀ ≤ i ∧ (Nat.unpair r).2 < i + 1 := by
  exact ⟨le_max_left _ _, Nat.lt_succ_of_le
    ((le_max_right _ _).trans (le_max_right _ _))⟩

private lemma triangle_recovers (n₀ i : ℕ) (hi : n₀ ≤ i) (d : Fin (i + 1)) :
    let r := Nat.pair i d.val
    max n₀ (max (Nat.unpair r).1 (Nat.unpair r).2) = i ∧
      (Nat.unpair r).2 = d.val := by
  have hd : d.val ≤ i := Nat.le_of_lt_succ d.isLt
  intro r
  have hu : Nat.unpair r = (i, d.val) := Nat.unpair_pair i d.val
  rw [hu]
  exact ⟨by rw [max_eq_left hd, max_eq_right hi], rfl⟩

private lemma pair_cofinal (σ d : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) :
    Tendsto (fun i => Nat.pair (σ i) (d i)) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro a
  filter_upwards [hσ.eventually (eventually_ge_atTop a)] with i hi
  exact le_trans hi (Nat.left_le_pair _ _)

private lemma eventual_budget (m : ℕ) (K : ℝ) :
    ∀ᶠ i : ℕ in atTop, 192 * (m : ℝ) * K < ((i + 1 : ℕ) : ℝ) := by
  obtain ⟨a, ha⟩ := exists_nat_gt (192 * (m : ℝ) * K)
  filter_upwards [eventually_ge_atTop a] with i hi
  have hai : a ≤ i + 1 := hi.trans (Nat.le_succ i)
  exact ha.trans_le (Nat.cast_le.mpr hai)

private lemma product_budget (m l : ℕ) (K : ℝ) (hl : 0 < l)
    (h : 192 * (m : ℝ) * K < (l : ℝ)) :
    48 * ((m * l : ℕ) : ℝ) * K < (l : ℝ) ^ 2 / 4 := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  rw [Nat.cast_mul]
  calc
    48 * ((m : ℝ) * l) * K = 192 * (m : ℝ) * K * l / 4 := by ring
    _ < (l : ℝ) * l / 4 := div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right h hl') (by norm_num)
    _ = (l : ℝ) ^ 2 / 4 := by rw [sq]

/-- Flatten the balls of a single row, keeping their slot in each of the four fields. -/
private lemma sign_for_product
    (X : Type u) [TopologicalSpace X] (Y : Set X) (w : X → Quat)
    (m l : ℕ) (K : ℝ) (hK : 0 ≤ K) (hl : 0 < l)
    (hbudget : 192 * (m : ℝ) * K < (l : ℝ))
    (c : Fin m → E4) (ρ : Fin m → ℝ) (O : Fin m → Set E4)
    (W : Fin l → Fin m → E4 → Quat)
    (B T A : Fin l → Fin m → Fin 4 → E4 → Quat)
    (hregular : ∀ d j, IsOpen (O j) ∧ ρ j ≤ 1 ∧
      Metric.closedBall (c j) (ρ j) ⊆ O j ∧ ContDiffOn ℝ 1 (W d j) (O j))
    (hrows : ∀ d j, ∀ z ∈ Metric.closedBall (c j) (ρ j), ‖W d j z‖ ≤ 2 ∧
      ∀ k, ‖((l : ℝ) ^ 2) • T d j k z‖ ≤ K ∧ ‖((l : ℝ) ^ 2) • A d j k z‖ ≤ K ∧
        fderiv ℝ (W d j) z (EuclideanSpace.single k (1 : ℝ)) =
          T d j k z - B d j k z * W d j z + W d j z * (B d j k z + A d j k z))
    (hY : IsPreconnected Y)
    (hcont : ContinuousOn (fun y => (w y).re) Y)
    (hnorm : ∀ y ∈ Y, 1 / 2 ≤ ‖w y‖ ∧ ‖w y‖ ≤ 2)
    (hlift : ∀ y ∈ Y, ∃ d : Fin l, ∃ j : Fin m, ∃ z ∈ Metric.closedBall (c j) (ρ j),
      (w y).re = (W d j z).re) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ y ∈ Y, ∀ q : ℝ, q ∈ Icc 0 1 →
        let V : Quat := (1 - q) • (ε • w y) + q • (1 : Quat)
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := by
  let p : Fin m × Fin l ≃ Fin (m * l) := finProdFinEquiv
  let ball := fun a => (p.symm a).1
  let slot := fun a => (p.symm a).2
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  refine one_real_sign_keeps_the_whole_ramp_away_from_zero
    X Y w hY hcont l K hl' hK (m * l) (product_budget m l K hl hbudget)
    (fun a => c (ball a))
    (fun a => ρ (ball a))
    (fun a => O (ball a))
    (fun a => W (slot a) (ball a))
    (fun a => B (slot a) (ball a))
    (fun a => T (slot a) (ball a))
    (fun a => A (slot a) (ball a))
    (fun a => hregular (slot a) (ball a))
    (fun a => hrows (slot a) (ball a)) ?_ hnorm
  intro y hy
  obtain ⟨d, j, z, hz, heq⟩ := hlift y hy
  refine ⟨p (j, d), z, ?_, ?_⟩
  · simpa only [ball, Equiv.symm_apply_apply] using hz
  · simpa only [ball, slot, Equiv.symm_apply_apply] using heq

private lemma extend_signs (P : ℕ → ℝ → Prop)
    (h : ∀ᶠ i in atTop, ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ P i t) :
    ∃ ε : ℕ → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ᶠ i in atTop, P i (ε i) := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  have hall : ∀ i, ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ (a ≤ i → P i t) := by
    intro i
    by_cases hi : a ≤ i
    · obtain ⟨t, ht, hp⟩ := ha i hi
      exact ⟨t, ht, fun _ => hp⟩
    · exact ⟨1, Or.inl rfl, fun hle => (hi hle).elim⟩
  choose ε hε hp using hall
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop a] with i hi
  exact hp i hi

theorem one_triangular_sequence_controls_every_last_window_with_a_common_sign :
    ∀ (n₀ : ℕ),
    let n := fun r : ℕ => max n₀ (max (Nat.unpair r).1 (Nat.unpair r).2)
    let L := fun i : ℕ => i + 1
    Tendsto n atTop atTop ∧
    (∀ r, n₀ ≤ n r ∧ (Nat.unpair r).2 < L (n r)) ∧
    (∀ i ≥ n₀, ∀ d : Fin (L i), n (Nat.pair i d.val) = i ∧
      (Nat.unpair (Nat.pair i d.val)).2 = d.val) ∧
    (∀ σ d : ℕ → ℕ, Tendsto σ atTop atTop →
      Tendsto (fun i => Nat.pair (σ i) (d i)) atTop atTop) ∧
    ∀ (X : Type u) [TopologicalSpace X] (Y : ℕ → Set X) (w : ℕ → X → Quat)
      (m : ℕ) (K : ℝ), 0 ≤ K →
    ∀ (c : Fin m → E4) (ρ : Fin m → ℝ) (O : Fin m → Set E4)
      (W : ℕ → Fin m → E4 → Quat) (B T A : ℕ → Fin m → Fin 4 → E4 → Quat),
    (∀ r j, IsOpen (O j) ∧ ρ j ≤ 1 ∧
      Metric.closedBall (c j) (ρ j) ⊆ O j ∧ ContDiffOn ℝ 1 (W r j) (O j)) →
    (∀ r j, ∀ z ∈ Metric.closedBall (c j) (ρ j), ‖W r j z‖ ≤ 2 ∧
      ∀ k, ‖((L (n r) : ℝ) ^ 2) • T r j k z‖ ≤ K ∧
        ‖((L (n r) : ℝ) ^ 2) • A r j k z‖ ≤ K ∧
        fderiv ℝ (W r j) z (EuclideanSpace.single k (1 : ℝ)) =
          T r j k z - B r j k z * W r j z + W r j z * (B r j k z + A r j k z)) →
    (∀ i ≥ n₀, IsPreconnected (Y i) ∧
      ContinuousOn (fun y => (w i y).re) (Y i) ∧
      (∀ y ∈ Y i, 1 / 2 ≤ ‖w i y‖ ∧ ‖w i y‖ ≤ 2) ∧
      (∀ y ∈ Y i, ∃ d : Fin (L i), ∃ j : Fin m, ∃ z ∈ Metric.closedBall (c j) (ρ j),
        (w i y).re = (W (Nat.pair i d.val) j z).re)) →
    ∃ ε : ℕ → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ᶠ i in atTop, ∀ y ∈ Y i, ∀ q : ℝ, q ∈ Icc 0 1 →
        let V : Quat := (1 - q) • (ε i • w i y) + q • (1 : Quat)
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := by
  intro n₀ n L
  have hrecover : ∀ i ≥ n₀, ∀ d : Fin (L i), n (Nat.pair i d.val) = i ∧
      (Nat.unpair (Nat.pair i d.val)).2 = d.val :=
    triangle_recovers n₀
  refine ⟨triangle_tendsto n₀, triangle_valid n₀, hrecover, pair_cofinal, ?_⟩
  intro X _inst Y w m K hK c ρ O W B T A hregular hrows hcover
  let P := fun (i : ℕ) (t : ℝ) =>
    ∀ y ∈ Y i, ∀ q : ℝ, q ∈ Icc 0 1 →
      let V : Quat := (1 - q) • (t • w i y) + q • (1 : Quat)
      5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2
  apply extend_signs P
  filter_upwards [eventually_ge_atTop n₀, eventual_budget m K] with i hi hbudget
  obtain ⟨hY, hcont, hnorm, hlift⟩ := hcover i hi
  let r := fun d : Fin (L i) => Nat.pair i d.val
  have hr : ∀ d, n (r d) = i := fun d => (hrecover i hi d).1
  have hl : 0 < L i := Nat.succ_pos i
  refine sign_for_product X (Y i) (w i) m (L i) K hK hl hbudget c ρ O
    (fun d => W (r d)) (fun d => B (r d))
    (fun d => T (r d)) (fun d => A (r d))
    (fun d => hregular (r d)) ?_ hY hcont hnorm hlift
  intro d j z hz
  have hrow := hrows (r d) j z hz
  rw [hr d] at hrow
  exact hrow

private theorem checkedExpected :
  ∀ (n₀ : ℕ),
    let n := fun r : ℕ => max n₀ (max (Nat.unpair r).1 (Nat.unpair r).2)
    let L := fun i : ℕ => i + 1
    Tendsto n atTop atTop ∧
    (∀ r, n₀ ≤ n r ∧ (Nat.unpair r).2 < L (n r)) ∧
    (∀ i ≥ n₀, ∀ d : Fin (L i), n (Nat.pair i d.val) = i ∧
      (Nat.unpair (Nat.pair i d.val)).2 = d.val) ∧
    (∀ σ d : ℕ → ℕ, Tendsto σ atTop atTop →
      Tendsto (fun i => Nat.pair (σ i) (d i)) atTop atTop) ∧
    ∀ (X : Type u) [TopologicalSpace X] (Y : ℕ → Set X) (w : ℕ → X → Quat)
      (m : ℕ) (K : ℝ), 0 ≤ K →
    ∀ (c : Fin m → E4) (ρ : Fin m → ℝ) (O : Fin m → Set E4)
      (W : ℕ → Fin m → E4 → Quat) (B T A : ℕ → Fin m → Fin 4 → E4 → Quat),
    (∀ r j, IsOpen (O j) ∧ ρ j ≤ 1 ∧
      Metric.closedBall (c j) (ρ j) ⊆ O j ∧ ContDiffOn ℝ 1 (W r j) (O j)) →
    (∀ r j, ∀ z ∈ Metric.closedBall (c j) (ρ j), ‖W r j z‖ ≤ 2 ∧
      ∀ k, ‖((L (n r) : ℝ) ^ 2) • T r j k z‖ ≤ K ∧
        ‖((L (n r) : ℝ) ^ 2) • A r j k z‖ ≤ K ∧
        fderiv ℝ (W r j) z (EuclideanSpace.single k (1 : ℝ)) =
          T r j k z - B r j k z * W r j z + W r j z * (B r j k z + A r j k z)) →
    (∀ i ≥ n₀, IsPreconnected (Y i) ∧
      ContinuousOn (fun y => (w i y).re) (Y i) ∧
      (∀ y ∈ Y i, 1 / 2 ≤ ‖w i y‖ ∧ ‖w i y‖ ≤ 2) ∧
      (∀ y ∈ Y i, ∃ d : Fin (L i), ∃ j : Fin m, ∃ z ∈ Metric.closedBall (c j) (ρ j),
        (w i y).re = (W (Nat.pair i d.val) j z).re)) →
    ∃ ε : ℕ → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ᶠ i in atTop, ∀ y ∈ Y i, ∀ q : ℝ, q ∈ Icc 0 1 →
        let V : Quat := (1 - q) • (ε i • w i y) + q • (1 : Quat)
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := one_triangular_sequence_controls_every_last_window_with_a_common_sign.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneTriangularSequenceControlsEveryLastWindowWithACommonSign
