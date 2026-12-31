import KnotHolonomy.ProofExecution20261113.OriginalOneTriangularSequenceControlsEveryLastWindowWithACommonSign
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

noncomputable section
open Set Filter
open scoped ContDiff
open KnotHolonomy.ProofExecution20261113.OriginalOneTriangularSequenceControlsEveryLastWindowWithACommonSign
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Quat" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalBothTriangularEndsHaveConstantSignsOnOneCofinalSubsequence

universe u

private lemma recurring_pattern (code : ℕ → Bool → Bool) :
    ∃ b : Bool → Bool, ∃ᶠ i in atTop, code i = b := by
  by_contra h
  have havoid : ∀ᶠ i in atTop, ∀ b, ¬code i = b := by
    refine eventually_all.2 ?_
    intro b
    exact not_frequently.mp (fun hb => h ⟨b, hb⟩)
  obtain ⟨i, hi⟩ := havoid.exists
  exact hi (code i) rfl

private def decodeSign (b : Bool) : ℝ :=
  match b with
  | true => 1
  | false => -1

private lemma fixed_signs (P : Bool → ℕ → ℝ → Prop)
    (h : ∀ e, ∃ s : ℕ → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ᶠ i in atTop, P e i (s i)) :
    ∃ (σ : ℕ → ℕ) (ε : Bool → ℝ), StrictMono σ ∧
      (∀ e, ε e = 1 ∨ ε e = -1) ∧ ∀ i e, P e (σ i) (ε e) := by
  classical
  choose s hs hp using h
  let code := fun (i : ℕ) (e : Bool) => decide (s e i = 1)
  have hdecode : ∀ i e, decodeSign (code i e) = s e i := by
    intro i e
    rcases hs e i with hpos | hneg
    · simp [code, hpos, decodeSign]
    · norm_num [code, hneg, decodeSign]
  obtain ⟨b, hb⟩ := recurring_pattern code
  have hboth : ∀ᶠ i in atTop, ∀ e, P e i (s e i) := eventually_all.2 hp
  obtain ⟨σ, hσ, hsub⟩ := extraction_of_frequently_atTop (hb.and_eventually hboth)
  refine ⟨σ, fun e => decodeSign (b e), hσ, ?_, ?_⟩
  · intro e
    change decodeSign (b e) = 1 ∨ decodeSign (b e) = -1
    cases b e
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro i e
    have he := hdecode (σ i) e
    rw [(hsub i).1] at he
    change P e (σ i) (decodeSign (b e))
    rw [he]
    exact (hsub i).2 e

theorem both_triangular_ends_have_constant_signs_on_one_cofinal_subsequence :
    ∀ (n₀ : ℕ),
    let n := fun r : ℕ => max n₀ (max (Nat.unpair r).1 (Nat.unpair r).2)
    let L := fun i : ℕ => i + 1
    ∀ (X : Type u) [TopologicalSpace X] (Y : Bool → ℕ → Set X)
      (w : Bool → ℕ → X → Quat) (m : ℕ) (K : ℝ), 0 ≤ K →
    ∀ (c : Bool → Fin m → E4) (ρ : Bool → Fin m → ℝ) (O : Bool → Fin m → Set E4)
      (W : Bool → ℕ → Fin m → E4 → Quat)
      (B T A : Bool → ℕ → Fin m → Fin 4 → E4 → Quat),
    (∀ e : Bool,
    (∀ r j, IsOpen (O e j) ∧ ρ e j ≤ 1 ∧
      Metric.closedBall (c e j) (ρ e j) ⊆ O e j ∧ ContDiffOn ℝ 1 (W e r j) (O e j)) ∧
    (∀ r j, ∀ z ∈ Metric.closedBall (c e j) (ρ e j), ‖W e r j z‖ ≤ 2 ∧
      ∀ k, ‖((L (n r) : ℝ) ^ 2) • T e r j k z‖ ≤ K ∧
        ‖((L (n r) : ℝ) ^ 2) • A e r j k z‖ ≤ K ∧
        fderiv ℝ (W e r j) z (EuclideanSpace.single k (1 : ℝ)) =
          T e r j k z - B e r j k z * W e r j z + W e r j z * (B e r j k z + A e r j k z)) ∧
    (∀ i ≥ n₀, IsPreconnected (Y e i) ∧
      ContinuousOn (fun y => (w e i y).re) (Y e i) ∧
      (∀ y ∈ Y e i, 1 / 2 ≤ ‖w e i y‖ ∧ ‖w e i y‖ ≤ 2) ∧
      (∀ y ∈ Y e i, ∃ d : Fin (L i), ∃ j : Fin m, ∃ z ∈ Metric.closedBall (c e j) (ρ e j),
        (w e i y).re = (W e (Nat.pair i d.val) j z).re))) →
    ∃ (σ : ℕ → ℕ) (ε : Bool → ℝ), StrictMono σ ∧
      (∀ e, ε e = 1 ∨ ε e = -1) ∧
      ∀ i e, ∀ y ∈ Y e (σ i), ∀ q : ℝ, q ∈ Icc 0 1 →
        let V : Quat := (1 - q) • (ε e • w e (σ i) y) + q • (1 : Quat)
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := by
  intro n₀ _n _L X _inst Y w m K hK c ρ O W B T A h
  let P := fun (e : Bool) (i : ℕ) (t : ℝ) =>
    ∀ y ∈ Y e i, ∀ q : ℝ, q ∈ Icc 0 1 →
      let V : Quat := (1 - q) • (t • w e i y) + q • (1 : Quat)
      5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2
  apply fixed_signs P
  intro e
  obtain ⟨hregular, hrows, hcover⟩ := h e
  exact (one_triangular_sequence_controls_every_last_window_with_a_common_sign.{u}
    n₀).2.2.2.2 X (Y e) (w e) m K hK (c e) (ρ e) (O e)
      (W e) (B e) (T e) (A e) hregular hrows hcover

private theorem checkedExpected :
  ∀ (n₀ : ℕ),
    let n := fun r : ℕ => max n₀ (max (Nat.unpair r).1 (Nat.unpair r).2)
    let L := fun i : ℕ => i + 1
    ∀ (X : Type u) [TopologicalSpace X] (Y : Bool → ℕ → Set X)
      (w : Bool → ℕ → X → Quat) (m : ℕ) (K : ℝ), 0 ≤ K →
    ∀ (c : Bool → Fin m → E4) (ρ : Bool → Fin m → ℝ) (O : Bool → Fin m → Set E4)
      (W : Bool → ℕ → Fin m → E4 → Quat)
      (B T A : Bool → ℕ → Fin m → Fin 4 → E4 → Quat),
    (∀ e : Bool,
    (∀ r j, IsOpen (O e j) ∧ ρ e j ≤ 1 ∧
      Metric.closedBall (c e j) (ρ e j) ⊆ O e j ∧ ContDiffOn ℝ 1 (W e r j) (O e j)) ∧
    (∀ r j, ∀ z ∈ Metric.closedBall (c e j) (ρ e j), ‖W e r j z‖ ≤ 2 ∧
      ∀ k, ‖((L (n r) : ℝ) ^ 2) • T e r j k z‖ ≤ K ∧
        ‖((L (n r) : ℝ) ^ 2) • A e r j k z‖ ≤ K ∧
        fderiv ℝ (W e r j) z (EuclideanSpace.single k (1 : ℝ)) =
          T e r j k z - B e r j k z * W e r j z + W e r j z * (B e r j k z + A e r j k z)) ∧
    (∀ i ≥ n₀, IsPreconnected (Y e i) ∧
      ContinuousOn (fun y => (w e i y).re) (Y e i) ∧
      (∀ y ∈ Y e i, 1 / 2 ≤ ‖w e i y‖ ∧ ‖w e i y‖ ≤ 2) ∧
      (∀ y ∈ Y e i, ∃ d : Fin (L i), ∃ j : Fin m, ∃ z ∈ Metric.closedBall (c e j) (ρ e j),
        (w e i y).re = (W e (Nat.pair i d.val) j z).re))) →
    ∃ (σ : ℕ → ℕ) (ε : Bool → ℝ), StrictMono σ ∧
      (∀ e, ε e = 1 ∨ ε e = -1) ∧
      ∀ i e, ∀ y ∈ Y e (σ i), ∀ q : ℝ, q ∈ Icc 0 1 →
        let V : Quat := (1 - q) • (ε e • w e (σ i) y) + q • (1 : Quat)
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := both_triangular_ends_have_constant_signs_on_one_cofinal_subsequence.{u}

end KnotHolonomy.ProofExecution20261113.OriginalBothTriangularEndsHaveConstantSignsOnOneCofinalSubsequence
