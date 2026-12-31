import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Filter Function
open scoped Topology

namespace KnotHolonomy.ProofExecution20261113.OriginalVanishingDisplacementAtOneFreePointForcesZeroBaseVelocity

universe u

private theorem iterate_error_and_distance
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X) (a z : X) (n : ℕ)
    (hsmall : (n : ℝ) * ‖T - ContinuousLinearMap.id ℝ X‖ ≤ 1 / 4) :
    let F := fun w => T w + a
    let δ := ‖T - ContinuousLinearMap.id ℝ X‖
    let y := F z - z
    ∀ i : ℕ, i ≤ n →
      ‖F^[i] z - z - (i : ℝ) • y‖ ≤ (i : ℝ)^2 * δ * ‖y‖ ∧
      ‖F^[i] z - z‖ ≤ 2 * (i : ℝ) * ‖y‖ := by
  intro F δ y
  have hd : 0 ≤ δ := norm_nonneg _
  have hstep (w : X) :
      F w - z - ((w - z) + y) = (T - ContinuousLinearMap.id ℝ X) (w - z) := by
    dsimp only [y, F]
    rw [_root_.sub_apply, ContinuousLinearMap.id_apply, map_sub]
    (module)
  have hbound (i : ℕ) (hi : i ≤ n) :
      (i : ℝ)^2 * δ * ‖y‖ ≤ (i : ℝ) * ‖y‖ / 4 := by
    have hi' : (i : ℝ) ≤ n := Nat.cast_le.mpr hi
    have hei : (i : ℝ) * δ ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right hi' hd).trans hsmall
    calc
      _ = (i : ℝ) * ‖y‖ * ((i : ℝ) * δ) := by ring
      _ ≤ (i : ℝ) * ‖y‖ * (1 / 4) :=
        mul_le_mul_of_nonneg_left hei (by positivity)
      _ = _ := by ring
  intro i
  induction i with
  | zero =>
    intro _
    simp
  | succ i ih =>
    intro hi
    obtain ⟨herr, hdist⟩ := ih (Nat.le_of_succ_le hi)
    have ht :
        ‖(T - ContinuousLinearMap.id ℝ X) (F^[i] z - z)‖ ≤
          δ * (2 * (i : ℝ) * ‖y‖) := by
      exact ((T - ContinuousLinearMap.id ℝ X).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hdist hd)
    have hsum :
        F^[i.succ] z - z - (i.succ : ℝ) • y =
        (F^[i] z - z - (i : ℝ) • y) +
          (T - ContinuousLinearMap.id ℝ X) (F^[i] z - z) := by
      rw [iterate_succ_apply', ← hstep, Nat.cast_succ]
      (module)
    have hnext :
        ‖F^[i.succ] z - z - (i.succ : ℝ) • y‖ ≤
          (i.succ : ℝ)^2 * δ * ‖y‖ := by
      rw [hsum]
      refine (norm_add_le _ _).trans ((add_le_add herr ht).trans ?_)
      rw [Nat.cast_succ]
      have hp : 0 ≤ δ * ‖y‖ := mul_nonneg hd (norm_nonneg _)
      linarith only [hp]
    refine ⟨hnext, ?_⟩
    have hs : ‖(i.succ : ℝ) • y‖ = (i.succ : ℝ) * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc
      ‖F^[i.succ] z - z‖ =
          ‖(F^[i.succ] z - z - (i.succ : ℝ) • y) + (i.succ : ℝ) • y‖ := by
            rw [sub_add_cancel]
      _ ≤ ‖F^[i.succ] z - z - (i.succ : ℝ) • y‖ + ‖(i.succ : ℝ) • y‖ :=
        norm_add_le _ _
      _ ≤ (i.succ : ℝ) * ‖y‖ / 4 + (i.succ : ℝ) * ‖y‖ :=
        add_le_add (hnext.trans (hbound _ hi)) hs.le
      _ ≤ _ := by
        have hp : 0 ≤ (i.succ : ℝ) * ‖y‖ := by positivity
        linarith only [hp]

private theorem scaled_difference_limit
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (d : E) (hf : HasDerivAt f d 0)
    (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) •
      (f (t / ((n + 1 : ℕ) : ℝ)) - f 0)) atTop (𝓝 (t • d)) := by
  let h := fun n : ℕ => t / ((n + 1 : ℕ) : ℝ)
  have hz : Tendsto h atTop (𝓝 (0 : ℝ)) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat t)
  have hpunct : Tendsto h atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hz, Eventually.of_forall ?_⟩
    intro n
    change h n ≠ 0
    exact (div_pos ht (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by positivity)).ne'
  have hlim : Tendsto (fun n => t • slope f 0 (h n)) atTop (𝓝 (t • d)) :=
    (tendsto_const_nhds (x := t)).smul (hf.tendsto_slope.comp hpunct)
  refine hlim.congr' (Eventually.of_forall ?_)
  intro n
  rw [slope_def_module, sub_zero, smul_smul]
  have hcoef : t * (h n)⁻¹ = ((n + 1 : ℕ) : ℝ) := by
    dsimp only [h]
    rw [inv_div]
    field_simp
  rw [hcoef]

private theorem small_step_iterate_bounds
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X) (a x : X) (n : ℕ)
    (hsmall : (n : ℝ) * ‖T - ContinuousLinearMap.id ℝ X‖ ≤ 1 / 4) :
    let F := fun w => T w + a
    ‖F^[n] x - x‖ ≤ 2 * ‖(n : ℝ) • (F x - x)‖ ∧
    ‖(n : ℝ) • a‖ ≤ 2 * ‖F^[n] 0‖ := by
  intro F
  have hnorm (w : X) : ‖(n : ℝ) • w‖ = (n : ℝ) * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  constructor
  · rw [hnorm, ← mul_assoc]
    exact (iterate_error_and_distance T a x n hsmall n le_rfl).2
  have he := (iterate_error_and_distance T a 0 n hsmall n le_rfl).1
  change ‖F^[n] 0 - 0 - (n : ℝ) • (F 0 - 0)‖ ≤
    (n : ℝ)^2 * ‖T - ContinuousLinearMap.id ℝ X‖ * ‖F 0 - 0‖ at he
  have hzero : F 0 = a := by simp [F]
  rw [hzero, sub_zero, sub_zero] at he
  have hquarter :
      (n : ℝ)^2 * ‖T - ContinuousLinearMap.id ℝ X‖ * ‖a‖ ≤
        ‖(n : ℝ) • a‖ / 4 := by
    rw [hnorm]
    calc
      _ = (n : ℝ) * ‖a‖ * ((n : ℝ) * ‖T - ContinuousLinearMap.id ℝ X‖) := by ring
      _ ≤ (n : ℝ) * ‖a‖ * (1 / 4) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := by ring
  have htriangle : ‖(n : ℝ) • a‖ ≤ ‖F^[n] 0‖ + ‖(n : ℝ) • a‖ / 4 := by
    calc
      _ = ‖F^[n] 0 - (F^[n] 0 - (n : ℝ) • a)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans
        (add_le_add le_rfl (he.trans hquarter))
  linarith only [htriangle, norm_nonneg (F^[n] 0)]

theorem vanishing_displacement_at_one_free_point_forces_zero_base_velocity :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (x : X) (A : (X → X) → Prop),
    (∀ f g : X → X, A f → A g → A (f ∘ g)) →
    (∀ f : ℕ → X → X, (∀ n, A (f n)) →
      Tendsto (fun n => f n x) atTop (𝓝 x) →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun n => f (τ n) 0) atTop (𝓝 0)) →
    ∀ (L : ℝ → X →L[ℝ] X) (v : ℝ → X) (D : X →L[ℝ] X) (b : X),
    L 0 = ContinuousLinearMap.id ℝ X → v 0 = 0 →
    HasDerivAt L D 0 → HasDerivAt v b 0 →
    let G := fun t z => L t z + v t
    (∀ t, A (G t)) → HasDerivAt (fun t => G t x) 0 0 → b = 0 := by
  intro X _ _ x A hcomp hseq L v D b hL0 hv0 hL hv G hG hx
  let t : ℝ := (1 / 8) / (‖D‖ + 1)
  have ht : 0 < t := by
    dsimp only [t]
    positivity
  have htD : ‖t • D‖ < 1 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    have he : t * (‖D‖ + 1) = 1 / 8 := by
      exact div_mul_cancel₀ _ (by positivity)
    linarith only [he, ht]
  let h := fun n : ℕ => t / ((n + 1 : ℕ) : ℝ)
  let f := fun n : ℕ => (G (h n))^[n + 1]
  have hA : ∀ n, A (f n) := by
    intro n
    have hpowers (m : ℕ) : A ((G (h n))^[m + 1]) := by
      induction m with
      | zero =>
        rw [Nat.zero_add, iterate_one]
        exact hG _
      | succ m ih =>
        rw [iterate_succ' (G (h n)) (m + 1)]
        exact hcomp _ _ (hG _) ih
    exact hpowers n
  have hlinear :
      Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) •
        (L (h n) - ContinuousLinearMap.id ℝ X)) atTop (𝓝 (t • D)) := by
    have hl := scaled_difference_limit L D hL t ht
    rw [hL0] at hl
    exact hl
  have hsmall : ∀ᶠ n in atTop,
      ((n + 1 : ℕ) : ℝ) * ‖L (h n) - ContinuousLinearMap.id ℝ X‖ ≤ 1 / 4 := by
    filter_upwards [hlinear.norm.eventually (gt_mem_nhds htD)] with n hn
    change ‖((n + 1 : ℕ) : ℝ) • (L (h n) - ContinuousLinearMap.id ℝ X)‖ < 1 / 4 at hn
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
    exact hn.le
  have hbounds : ∀ᶠ n in atTop,
      ‖f n x - x‖ ≤ 2 * ‖((n + 1 : ℕ) : ℝ) • (G (h n) x - x)‖ ∧
      ‖((n + 1 : ℕ) : ℝ) • v (h n)‖ ≤ 2 * ‖f n 0‖ := by
    filter_upwards [hsmall] with n hn
    exact small_step_iterate_bounds (L (h n)) (v (h n)) x (n + 1) hn
  have hG0 : G 0 x = x := by
    dsimp only [G]
    rw [hL0, hv0, ContinuousLinearMap.id_apply, add_zero]
  have hfirst :
      Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) • (G (h n) x - x))
        atTop (𝓝 (0 : X)) := by
    have hl := scaled_difference_limit (fun s => G s x) 0 hx t ht
    simpa only [hG0, smul_zero] using hl
  have hreturn : Tendsto (fun n => f n x) atTop (𝓝 x) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hu : Tendsto
        (fun n : ℕ => 2 * ‖((n + 1 : ℕ) : ℝ) • (G (h n) x - x)‖)
        atTop (𝓝 (0 : ℝ)) := by
      simpa only [norm_zero, mul_zero] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul hfirst.norm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun n => norm_nonneg _) (hbounds.mono fun _ hn => hn.1)
  obtain ⟨τ, hτ, hzero⟩ := hseq f hA hreturn
  have hbase : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) • v (h n))
      atTop (𝓝 (t • b)) := by
    have hl := scaled_difference_limit v b hv t ht
    simpa only [hv0, sub_zero] using hl
  have hupper : Tendsto (fun n => 2 * ‖f (τ n) 0‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero, mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul hzero.norm
  have hle : ‖t • b‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto (hbase.norm.comp hτ.tendsto_atTop) hupper ?_
    filter_upwards [hτ.tendsto_atTop.eventually hbounds] with n hn
    exact hn.2
  have htb : t • b = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  exact (smul_eq_zero.mp htb).resolve_left ht.ne'

private theorem checkedExpected :
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (x : X) (A : (X → X) → Prop),
    (∀ f g : X → X, A f → A g → A (f ∘ g)) →
    (∀ f : ℕ → X → X, (∀ n, A (f n)) →
      Tendsto (fun n => f n x) atTop (𝓝 x) →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun n => f (τ n) 0) atTop (𝓝 0)) →
    ∀ (L : ℝ → X →L[ℝ] X) (v : ℝ → X) (D : X →L[ℝ] X) (b : X),
    L 0 = ContinuousLinearMap.id ℝ X → v 0 = 0 →
    HasDerivAt L D 0 → HasDerivAt v b 0 →
    let G := fun t z => L t z + v t
    (∀ t, A (G t)) → HasDerivAt (fun t => G t x) 0 0 → b = 0 := vanishing_displacement_at_one_free_point_forces_zero_base_velocity.{u}

end KnotHolonomy.ProofExecution20261113.OriginalVanishingDisplacementAtOneFreePointForcesZeroBaseVelocity
