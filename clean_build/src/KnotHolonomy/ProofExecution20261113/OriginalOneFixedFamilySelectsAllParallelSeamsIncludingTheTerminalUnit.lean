import KnotHolonomy.ProofExecution20261113.OriginalOneFixedOpenCoverGivesAUniformSquareCostForEveryActualPair

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

open Filter
open scoped Topology
local notation "Q" => Quaternion ℝ
local notation "E4" => EuclideanSpace ℝ (Fin 4)
open KnotHolonomy.ProofExecution20261113.OriginalOneFixedOpenCoverGivesAUniformSquareCostForEveryActualPair

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedFamilySelectsAllParallelSeamsIncludingTheTerminalUnit

universe u

private theorem separated (l r p : Q) (b : ℝ)
    (hl : 1 / 2 ≤ ‖l‖) (hr : 1 / 2 ≤ ‖r‖)
    (he : ‖r * star l - p‖ ^ 2 ≤ b) (hb : b ≤ (1 / 8 : ℝ) ^ 2) :
    ‖r * star l - p‖ ≤ 1 / 8 ∧ 1 / 8 ≤ ‖p‖ := by
  have hsmall : ‖r * star l - p‖ ≤ 1 / 8 := by
    nlinarith [he.trans hb]
  have hlower : 1 / 4 ≤ ‖r * star l‖ := by
    rw [norm_mul, Quaternion.norm_star]
    calc
      (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
      _ ≤ ‖r‖ * ‖l‖ := mul_le_mul hr hl (by norm_num) (norm_nonneg _)
  have htri : ‖r * star l‖ ≤ ‖r * star l - p‖ + ‖p‖ := by
    simpa only [sub_add_cancel] using norm_add_le (r * star l - p) p
  exact ⟨hsmall, by linarith⟩

theorem one_fixed_family_selects_all_parallel_seams_including_the_terminal_unit :
    ∀ (X ι : Type u) [Fintype ι] (U : ι → Set E4) (c : ι → E4) (D K : ι → ℝ)
      (B : ι → Fin 4 → E4 → Q),
    (∀ i, Convex ℝ (U i) ∧ IsOpen (U i) ∧ c i ∈ U i ∧ 0 ≤ D i ∧
      (∀ x ∈ U i, ‖x - c i‖ ≤ D i) ∧ 0 ≤ K i ∧
      (∀ j, ContinuousOn (B i j) (U i)) ∧
      ∀ j x, x ∈ U i → (B i j x).re = 0 ∧ ‖B i j x‖ ≤ K i) →
    ∀ (π : ι → E4 → X) (A : ι → E4 → Q ≃ₗᵢ[ℝ] Q),
    (∀ x : X, ∃ i, ∃ z ∈ U i, π i z = x) →
    let Rcov := fun i j (f : E4 → Q) (x : E4) =>
      fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) + B i j x * f x - f x * B i j x
    let parallelLift := fun (p : X → Q) => ∃ W : ι → E4 → Q,
      ∀ i, ContDiffOn ℝ 1 (W i) (U i) ∧
        (∀ j x, x ∈ U i → Rcov i j (W i) x = 0) ∧
        (∀ x ∈ U i, W i x = A i x (p (π i x)))
    ∀ C : ι → ℝ, (∀ i, 0 ≤ C i) →
    (∀ i z, z ∈ U i → A i z 1 = 1) →
    ∀ (w : ℕ → ℕ → X → Q) (Δ : ℕ → ℕ → ℝ) (N : ℕ → ℕ),
    (∀ n j, 0 < Δ n j) →
    (∀ n j, N n ≤ j → ∀ x, w n j x = 1) →
    (∀ η : ℝ, 0 < η → ∃ J : ℕ, ∀ n j, J ≤ j → Δ n j < η) →
    (∀ᶠ j in atTop, ∀ n x, 1 / 2 ≤ ‖w n j x‖ ∧ ‖w n j x‖ ≤ 2) →
    let T := fun n j x => w n (j + 1) x * star (w n j x)
    let F := fun i n j z => A i z (T n j (π i z))
    (∀ᶠ j in atTop, ∀ n i z, z ∈ U i → DifferentiableAt ℝ (F i n j) z ∧
      ∀ k, ‖Rcov i k (F i n j) z‖ ≤ C i * Real.sqrt (Δ n j)) →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ J : ℕ, ∃ p : ℕ → ℕ → X → Q,
      (∀ n j, parallelLift (p n j) ∧ ∀ x, p n j x ≠ 0) ∧
      (∀ n j, N n ≤ j → ∀ x, p n j x = 1) ∧
      ∀ n j, J ≤ j → ∀ x, ‖T n j x - p n j x‖ ^ 2 ≤ C₀ * Δ n j ∧
        ‖T n j x - p n j x‖ ≤ 1 / 8 ∧ 1 / 8 ≤ ‖p n j x‖ := by
  classical
  intro X ι inst U c D K B hwin π A hπ Rcov parallelLift C hC hunit w Δ N
    hpos hend hlim hw T F hF
  obtain ⟨C₀, hC₀, hpair⟩ :=
    one_fixed_open_cover_gives_a_uniform_square_cost_for_every_actual_pair
      X ι U c D K B hwin π A hπ C hC
  have hone : parallelLift (fun _ => 1) := by
    refine ⟨fun _ _ => 1, ?_⟩
    intro i
    refine ⟨contDiffOn_const, ?_, ?_⟩
    · intro k x _
      simp [Rcov, fderiv_const_apply]
    · intro x hx
      exact (hunit i x hx).symm
  obtain ⟨J₀, hJ₀⟩ := hlim ((1 / 8 : ℝ) ^ 2 / C₀) (by positivity)
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.1 hw
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.1 hF
  let J := max J₀ (max J₁ J₂)
  have hbound : ∀ n j, J ≤ j → C₀ * Δ n j ≤ (1 / 8 : ℝ) ^ 2 := by
    intro n j hj
    have h := hJ₀ n j ((le_max_left _ _).trans hj)
    rw [mul_comm]
    exact ((lt_div_iff₀ hC₀).mp h).le
  have hall : ∀ n j, ∃ p : X → Q,
      (parallelLift p ∧ ∀ x, p x ≠ 0) ∧
      (N n ≤ j → ∀ x, p x = 1) ∧
      (J ≤ j → ∀ x, ‖T n j x - p x‖ ^ 2 ≤ C₀ * Δ n j ∧
        ‖T n j x - p x‖ ≤ 1 / 8 ∧ 1 / 8 ≤ ‖p x‖) := by
    intro n j
    by_cases ht : N n ≤ j
    · refine ⟨fun _ => 1, ⟨hone, fun _ => one_ne_zero⟩, fun _ _ => rfl, ?_⟩
      intro _ x
      have ht' : N n ≤ j + 1 := ht.trans (Nat.le_succ j)
      have hT : T n j x = 1 := by
        simp [T, hend n j ht x, hend n (j + 1) ht' x]
      rw [hT, sub_self, norm_zero, norm_one]
      exact ⟨by simpa using (mul_pos hC₀ (hpos n j)).le, by norm_num, by norm_num⟩
    by_cases hj : J ≤ j
    · have hj₁ : J₁ ≤ j := (le_max_left J₁ J₂).trans ((le_max_right _ _).trans hj)
      have hj₂ : J₂ ≤ j := (le_max_right J₁ J₂).trans ((le_max_right _ _).trans hj)
      have hleft := hJ₁ j hj₁ n
      have hright := hJ₁ (j + 1) (hj₁.trans (Nat.le_succ j)) n
      obtain ⟨p, hp, he⟩ := hpair (w n j) (w n (j + 1)) (Δ n j) (hpos n j)
        (fun x => ⟨(hleft x).1, (hleft x).2, hright x⟩) (hJ₂ j hj₂ n)
      have hs : ∀ x, ‖T n j x - p x‖ ≤ 1 / 8 ∧ 1 / 8 ≤ ‖p x‖ := by
        intro x
        exact separated (w n j x) (w n (j + 1) x) (p x) (C₀ * Δ n j)
          (hleft x).1 (hright x).1 (he x) (hbound n j hj)
      refine ⟨p, ⟨hp, ?_⟩, fun h => (ht h).elim, fun _ x => ⟨he x, hs x⟩⟩
      intro x
      exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) (hs x).2)
    · exact ⟨fun _ => 1, ⟨hone, fun _ => one_ne_zero⟩, fun _ _ => rfl,
        fun h => (hj h).elim⟩
  choose p hp using hall
  exact ⟨C₀, hC₀, J, p, fun n j => (hp n j).1, fun n j => (hp n j).2.1,
    fun n j => (hp n j).2.2⟩

private theorem checkedExpected :
  ∀ (X ι : Type u) [Fintype ι] (U : ι → Set E4) (c : ι → E4) (D K : ι → ℝ)
      (B : ι → Fin 4 → E4 → Q),
    (∀ i, Convex ℝ (U i) ∧ IsOpen (U i) ∧ c i ∈ U i ∧ 0 ≤ D i ∧
      (∀ x ∈ U i, ‖x - c i‖ ≤ D i) ∧ 0 ≤ K i ∧
      (∀ j, ContinuousOn (B i j) (U i)) ∧
      ∀ j x, x ∈ U i → (B i j x).re = 0 ∧ ‖B i j x‖ ≤ K i) →
    ∀ (π : ι → E4 → X) (A : ι → E4 → Q ≃ₗᵢ[ℝ] Q),
    (∀ x : X, ∃ i, ∃ z ∈ U i, π i z = x) →
    let Rcov := fun i j (f : E4 → Q) (x : E4) =>
      fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) + B i j x * f x - f x * B i j x
    let parallelLift := fun (p : X → Q) => ∃ W : ι → E4 → Q,
      ∀ i, ContDiffOn ℝ 1 (W i) (U i) ∧
        (∀ j x, x ∈ U i → Rcov i j (W i) x = 0) ∧
        (∀ x ∈ U i, W i x = A i x (p (π i x)))
    ∀ C : ι → ℝ, (∀ i, 0 ≤ C i) →
    (∀ i z, z ∈ U i → A i z 1 = 1) →
    ∀ (w : ℕ → ℕ → X → Q) (Δ : ℕ → ℕ → ℝ) (N : ℕ → ℕ),
    (∀ n j, 0 < Δ n j) →
    (∀ n j, N n ≤ j → ∀ x, w n j x = 1) →
    (∀ η : ℝ, 0 < η → ∃ J : ℕ, ∀ n j, J ≤ j → Δ n j < η) →
    (∀ᶠ j in atTop, ∀ n x, 1 / 2 ≤ ‖w n j x‖ ∧ ‖w n j x‖ ≤ 2) →
    let T := fun n j x => w n (j + 1) x * star (w n j x)
    let F := fun i n j z => A i z (T n j (π i z))
    (∀ᶠ j in atTop, ∀ n i z, z ∈ U i → DifferentiableAt ℝ (F i n j) z ∧
      ∀ k, ‖Rcov i k (F i n j) z‖ ≤ C i * Real.sqrt (Δ n j)) →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ J : ℕ, ∃ p : ℕ → ℕ → X → Q,
      (∀ n j, parallelLift (p n j) ∧ ∀ x, p n j x ≠ 0) ∧
      (∀ n j, N n ≤ j → ∀ x, p n j x = 1) ∧
      ∀ n j, J ≤ j → ∀ x, ‖T n j x - p n j x‖ ^ 2 ≤ C₀ * Δ n j ∧
        ‖T n j x - p n j x‖ ≤ 1 / 8 ∧ 1 / 8 ≤ ‖p n j x‖ := one_fixed_family_selects_all_parallel_seams_including_the_terminal_unit.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedFamilySelectsAllParallelSeamsIncludingTheTerminalUnit
