import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
set_option maxHeartbeats 145000000
set_option maxRecDepth 44000

namespace KnotHolonomy.ProofExecution20261113.OriginalControlOfTheActualUniformVelocityLimitFromAllTheCompressedIntervalsIncludingCollapsedPieces

private theorem first_crossing
    (t : ℕ → ℝ) (N : ℕ)
    (hzero : t 0 = 0) (hone : t (N+1) = 1)
    (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    ∃ j ≤ N, t j ≤ z ∧ z ≤ t (j+1) ∧ t j < t (j+1) := by
  classical
  by_cases h : z < 1
  · have existsRight : ∃ i : ℕ, z < t (i+1) := by
      refine ⟨N, ?_⟩
      rw [hone]
      exact h
    let j := Nat.find existsRight
    have hj : j ≤ N := by
      apply Nat.find_min' existsRight
      rw [hone]
      exact h
    have hright : z < t (j+1) :=
      Nat.find_spec existsRight
    have hleft : t j ≤ z := by
      by_cases hj0 : j = 0
      · rw [hj0, hzero]
        exact hz.1
      have hpos : 0 < j := Nat.pos_of_ne_zero hj0
      have hprev : j - 1 < j := Nat.sub_lt hpos Nat.one_pos
      have hminimal : ¬ z < t (j - 1 + 1) :=
        Nat.find_min existsRight hprev
      rw [Nat.sub_add_cancel hpos] at hminimal
      exact le_of_not_gt hminimal
    exact ⟨j, hj, hleft, hright.le, lt_of_le_of_lt hleft hright⟩
  · have hz1 : z = 1 := le_antisymm hz.2 (le_of_not_gt h)
    have existsLast : ∃ i : ℕ, 1 ≤ t (i+1) := by
      refine ⟨N, ?_⟩
      exact hone.ge
    let j := Nat.find existsLast
    have hlast : 1 ≤ t (N+1) :=
      hone.ge
    have hj : j ≤ N :=
      Nat.find_min' existsLast hlast
    have hright : 1 ≤ t (j+1) :=
      Nat.find_spec existsLast
    have hleft : t j < 1 := by
      by_cases hj0 : j = 0
      · rw [hj0, hzero]
        exact zero_lt_one
      have hpos : 0 < j := Nat.pos_of_ne_zero hj0
      have hprev : j - 1 < j := Nat.sub_lt hpos Nat.one_pos
      have hminimal : ¬ 1 ≤ t (j - 1 + 1) :=
        Nat.find_min existsLast hprev
      rw [Nat.sub_add_cancel hpos] at hminimal
      exact lt_of_not_ge hminimal
    rw [hz1]
    exact ⟨j, hj, hleft.le, hright, lt_of_lt_of_le hleft hright⟩

private theorem positive_piece_coordinates
    (t : ℕ → ℝ) (N : ℕ)
    (hzero : t 0 = 0) (hone : t (N+1) = 1)
    (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    ∃ j ≤ N, 0 < t (j+1) - t j ∧
      ∃ r ∈ Icc (0 : ℝ) 1, t j + r * (t (j+1) - t j) = z := by
  obtain ⟨j, hj, hleft, hright, hstrict⟩ :=
    first_crossing t N hzero hone z hz
  let a := t (j+1) - t j
  have ha : 0 < a := sub_pos.mpr hstrict
  have hoffset : 0 ≤ z - t j :=
    sub_nonneg.mpr hleft
  have hsize : z - t j ≤ a :=
    sub_le_sub hright (le_refl (t j))
  let r := (z - t j) / a
  have hr0 : 0 ≤ r :=
    div_nonneg hoffset ha.le
  have hr1 : r ≤ 1 := by
    apply (div_le_iff₀ ha).mpr
    rw [one_mul]
    exact hsize
  have hrecover : r * a = z - t j :=
    div_mul_cancel₀ _ ha.ne'
  refine ⟨j, hj, ha, r, ⟨hr0, hr1⟩, ?_⟩
  change t j + r * a = z
  rw [hrecover]
  ring

private theorem common_error_constant
    (N : ℕ) (speed C : ℕ → ℝ)
    (hC : ∀ j ≤ N, 0 ≤ C j)
    (hspeed : ∀ j ≤ N, 0 ≤ speed j) :
    ∃ D : ℝ, 0 < D ∧
      ∀ j ≤ N, 0 < speed j → C j / speed j ≤ D := by
  let coeff := fun j =>
    if 0 < speed j then C j / speed j else 0
  let indices := Finset.range (N+1)
  have hmem : ∀ j ≤ N, j ∈ indices := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hactive : ∀ j, 0 < speed j → coeff j = C j / speed j := by
    intro j hj
    exact ite_eq_left hj
  have hcollapsed : ∀ j, speed j = 0 → coeff j = 0 := by
    intro j hj
    have hnot : ¬ 0 < speed j := by
      rw [hj]
      exact lt_irrefl _
    exact ite_eq_right hnot
  have hnonneg : ∀ j ∈ indices, 0 ≤ coeff j := by
    intro j hj
    have hle : j ≤ N :=
      Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rcases (hspeed j hle).eq_or_lt with hzero | hpos
    · exact (hcollapsed j hzero.symm).ge
    · rw [hactive j hpos]
      exact div_nonneg (hC j hle) hpos.le
  let B := ∑ j ∈ indices, coeff j
  have hB : 0 ≤ B :=
    Finset.sum_nonneg hnonneg
  have hD : 0 < B + 1 :=
    add_pos_of_nonneg_of_pos hB zero_lt_one
  refine ⟨B + 1, hD, ?_⟩
  intro j hj ha
  have hsingle : coeff j ≤ B :=
    Finset.single_le_sum hnonneg (hmem j hj)
  calc
    C j / speed j = coeff j := (hactive j ha).symm
    _ ≤ B := hsingle
    _ ≤ B + 1 := le_add_of_nonneg_right zero_le_one

private theorem tendsto_of_controlled_error
    {F : Type} [NormedAddCommGroup F]
    (u : ℕ → F) (v : F)
    (A : ℝ) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hbound : ∀ n, ‖u n - v‖ ≤ A * δ n) :
    Tendsto u atTop (𝓝 v) := by
  have hconst : Tendsto (fun _ : ℕ => A) atTop (𝓝 A) :=
    tendsto_const_nhds
  have hupper : Tendsto (fun n => A * δ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hconst.mul hδ
  have hlower : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    hlower hupper (fun n => norm_nonneg (u n - v)) hbound

private theorem recover_on_positive_piece
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℕ → F) (M : F)
    (a C D : ℝ) (δ : ℕ → ℝ)
    (ha : 0 < a)
    (hcoeff : C / a ≤ D)
    (hnonneg : ∀ n, 0 ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hbound : ∀ n, ‖a • u n - M‖ ≤ C * δ n) :
    Tendsto u atTop (𝓝 (limUnder atTop u)) ∧
      ∀ n, ‖u n - limUnder atTop u‖ ≤ D * δ n := by
  let v := a⁻¹ • M
  have hrescale : a • v = M :=
    smul_inv_smul₀ ha.ne' M
  have herror : ∀ n, ‖u n - v‖ ≤ D * δ n := by
    intro n
    have hscaled : a * ‖u n - v‖ ≤ C * δ n := by
      calc
        a * ‖u n - v‖ = ‖a • (u n - v)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
        _ = ‖a • u n - M‖ := by
          rw [smul_sub, hrescale]
        _ ≤ C * δ n := hbound n
    calc
      ‖u n - v‖ ≤ (C * δ n) / a :=
        (le_div_iff₀' ha).mpr hscaled
      _ = C / a * δ n := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring
      _ ≤ D * δ n :=
        mul_le_mul_of_nonneg_right hcoeff (hnonneg n)
  have hlimit : Tendsto u atTop (𝓝 v) :=
    tendsto_of_controlled_error u v D δ hδ herror
  have hcanonical : limUnder atTop u = v :=
    hlimit.limUnder_eq
  rw [hcanonical]
  exact ⟨hlimit, herror⟩

theorem the_same_velocity_limit_works_on_the_full_interval_and_identifies_every_rescaled_witness :
  ∀ {E F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F],
    ∀ (K : Set E) (N : ℕ) (t : ℕ → ℝ),
    let I₀ := Icc (0 : ℝ) 1
    let speed := fun j => t (j+1) - t j
    let s := fun (j : ℕ) (r : ℝ) => t j + r * speed j
    t 0 = 0 → t (N+1) = 1 →
    (∀ j ≤ N, 0 ≤ speed j ∧ MapsTo (s j) I₀ I₀) →
    ∀ (C : ℕ → ℝ) (δ : ℕ → ℝ) (P : ℕ → E → ℝ → F),
    (∀ j ≤ N, 0 ≤ C j) → (∀ n, 0 ≤ δ n) → Tendsto δ atTop (𝓝 0) →
    let valid := fun j x r (M : F) => ∀ n, ‖speed j • P n x (s j r) - M‖ ≤ C j * δ n
    (∀ j ≤ N, ∀ x ∈ K, ∀ r ∈ I₀, ∃ M, valid j x r M) →
    let R := fun x r => limUnder atTop (fun n => P n x r)
    (∀ x ∈ K, ∀ r ∈ I₀, Tendsto (fun n => P n x r) atTop (𝓝 (R x r))) ∧
    (∃ D : ℝ, 0 < D ∧ ∀ n, ∀ x ∈ K, ∀ r ∈ I₀, ‖P n x r - R x r‖ ≤ D * δ n) ∧
    ∀ j ≤ N, ∀ x ∈ K, ∀ r ∈ I₀, ∀ M, valid j x r M → M = speed j • R x (s j r) := by
  intro E F instF instSpace K N t I₀ speed s hzero hone hpieces C δ P hC hnonneg hδ valid hvalid R
  have hspeed : ∀ j ≤ N, 0 ≤ speed j := by
    intro j hj
    exact (hpieces j hj).1
  obtain ⟨D, hD, hcoeff⟩ :=
    common_error_constant N speed C hC hspeed
  have hfull : ∀ x ∈ K, ∀ z ∈ I₀,
      Tendsto (fun n => P n x z) atTop (𝓝 (R x z)) ∧
        ∀ n, ‖P n x z - R x z‖ ≤ D * δ n := by
    intro x hx z hz
    obtain ⟨j, hj, ha, r, hr, heq⟩ :=
      positive_piece_coordinates t N hzero hone z hz
    have htime : s j r = z := heq
    have hpositive : 0 < speed j := ha
    have hratio : C j / speed j ≤ D :=
      hcoeff j hj hpositive
    obtain ⟨M, hM⟩ := hvalid j hj x hx r hr
    have hcompressed :
        ∀ n, ‖speed j • P n x z - M‖ ≤ C j * δ n := by
      intro n
      rw [← htime]
      exact hM n
    exact recover_on_positive_piece
      (fun n => P n x z) M (speed j) (C j) D δ
      hpositive hratio hnonneg hδ hcompressed
  have hpoint : ∀ x ∈ K, ∀ z ∈ I₀,
      Tendsto (fun n => P n x z) atTop (𝓝 (R x z)) := by
    intro x hx z hz
    exact (hfull x hx z hz).1
  have huniform :
      ∃ A : ℝ, 0 < A ∧ ∀ n, ∀ x ∈ K, ∀ z ∈ I₀,
        ‖P n x z - R x z‖ ≤ A * δ n := by
    refine ⟨D, hD, ?_⟩
    intro n x hx z hz
    have hall : ∀ m, ‖P m x z - R x z‖ ≤ D * δ m :=
      (hfull x hx z hz).2
    exact hall n
  have hidentify :
      ∀ j ≤ N, ∀ x ∈ K, ∀ r ∈ I₀, ∀ M,
        valid j x r M → M = speed j • R x (s j r) := by
    intro j hj x hx r hr M hM
    have htime : s j r ∈ I₀ :=
      (hpieces j hj).2 hr
    have horiginal :
        Tendsto (fun n => P n x (s j r)) atTop (𝓝 (R x (s j r))) :=
      hpoint x hx (s j r) htime
    have hscaled :
        Tendsto (fun n => speed j • P n x (s j r)) atTop
          (𝓝 (speed j • R x (s j r))) :=
      horiginal.const_smul (speed j)
    have hwitness :
        Tendsto (fun n => speed j • P n x (s j r)) atTop (𝓝 M) :=
      tendsto_of_controlled_error
        (fun n => speed j • P n x (s j r)) M (C j) δ hδ hM
    exact tendsto_nhds_unique hwitness hscaled
  exact ⟨hpoint, huniform, hidentify⟩

end KnotHolonomy.ProofExecution20261113.OriginalControlOfTheActualUniformVelocityLimitFromAllTheCompressedIntervalsIncludingCollapsedPieces
