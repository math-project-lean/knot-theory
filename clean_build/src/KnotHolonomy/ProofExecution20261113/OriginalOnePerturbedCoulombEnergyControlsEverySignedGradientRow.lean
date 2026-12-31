import KnotHolonomy.ProofExecution20261113.OriginalEverySignedFlatCoulombSystemHasTheExactComplexGradientEnergy
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (flatPrincipal)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)
open OriginalEverySignedFlatCoulombSystemHasTheExactComplexGradientEnergy

open private injective_of_symbol_bound from
  KnotHolonomy.ProofExecution20261113.OriginalEverySignedFlatCoulombSystemHasTheExactComplexGradientEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePerturbedCoulombEnergyControlsEverySignedGradientRow

private theorem four_squares (v : Fin 4 → ℂ) :
    ‖∑ i : Fin 4, v i‖ ^ 2 ≤ 4 * ∑ i : Fin 4, ‖v i‖ ^ 2 := by
  calc
    ‖∑ i : Fin 4, v i‖ ^ 2 ≤ (∑ i : Fin 4, ‖v i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ 4 * ∑ i : Fin 4, ‖v i‖ ^ 2 := by
      simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖v i‖))

private theorem sixteen_squares (v : Fin 4 → Fin 4 → ℂ) :
    ‖∑ j : Fin 4, ∑ i : Fin 4, v j i‖ ^ 2 ≤
      16 * ∑ j : Fin 4, ∑ i : Fin 4, ‖v j i‖ ^ 2 := by
  calc
    _ ≤ 4 * ∑ j : Fin 4, ‖∑ i : Fin 4, v j i‖ ^ 2 :=
      four_squares (fun j => ∑ i : Fin 4, v j i)
    _ ≤ 4 * ∑ j : Fin 4, 4 * ∑ i : Fin 4, ‖v j i‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => four_squares (v j)) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem one_small_term (a : ℝ) (z : ℂ)
    (ha : z ≠ 0 → |a| ≤ 1 / 32) :
    ‖a • z‖ ^ 2 ≤ (1 / 1024 : ℝ) * ‖z‖ ^ 2 := by
  by_cases hz : z = 0
  · simp [hz]
  have h : |a| ^ 2 ≤ (1 / 32 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (ha hz) _
  rw [norm_smul, Real.norm_eq_abs, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact h.trans (by norm_num)

private theorem small_error (a : Fin 4 → Fin 4 → ℝ) (G : Fin 4 → Fin 4 → ℂ)
    (ha : ∀ j i, G j i ≠ 0 → |a j i| ≤ 1 / 32) :
    ‖∑ j : Fin 4, ∑ i : Fin 4, a j i • G j i‖ ^ 2 ≤
      (1 / 64 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ‖G j i‖ ^ 2 := by
  calc
    _ ≤ 16 * ∑ j : Fin 4, ∑ i : Fin 4, ‖a j i • G j i‖ ^ 2 :=
      sixteen_squares (fun j i => a j i • G j i)
    _ ≤ 16 * ∑ j : Fin 4, ∑ i : Fin 4, (1 / 1024 : ℝ) * ‖G j i‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
        one_small_term _ _ (ha j i)
    _ = 16 * ((1 / 1024 : ℝ) * ∑ j : Fin 4, ∑ i : Fin 4, ‖G j i‖ ^ 2) := by
      simp only [Finset.mul_sum]
    _ = _ := by rw [Finset.sum_comm]; ring

private theorem add_energy (u v : ℂ) :
    ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  calc
    _ ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
    _ ≤ _ := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private theorem compare_row (c a : Fin 4 → Fin 4 → ℝ) (G : Fin 4 → Fin 4 → ℂ)
    (ha : ∀ j i, G j i ≠ 0 → |a j i| ≤ 1 / 32) :
    ‖∑ j : Fin 4, ∑ i : Fin 4, c j i • G j i‖ ^ 2 ≤
      2 * ‖∑ j : Fin 4, ∑ i : Fin 4, (c j i + a j i) • G j i‖ ^ 2 +
      (1 / 32 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ‖G j i‖ ^ 2 := by
  let L := ∑ j : Fin 4, ∑ i : Fin 4, c j i • G j i
  let E := ∑ j : Fin 4, ∑ i : Fin 4, a j i • G j i
  let P := ∑ j : Fin 4, ∑ i : Fin 4, (c j i + a j i) • G j i
  have hp : P = L + E := by
    simp only [P, L, E, add_smul, Finset.sum_add_distrib]
  have he : L = P + -E := by rw [hp, add_assoc, add_neg_cancel, add_zero]
  calc
    ‖L‖ ^ 2 = ‖P + -E‖ ^ 2 := by rw [he]
    _ ≤ 2 * (‖P‖ ^ 2 + ‖-E‖ ^ 2) := add_energy _ _
    _ ≤ _ := by
      rw [norm_neg]
      have hE : ‖E‖ ^ 2 ≤
          (1 / 64 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ‖G j i‖ ^ 2 :=
        small_error a G ha
      change 2 * (‖P‖ ^ 2 + ‖E‖ ^ 2) ≤ 2 * ‖P‖ ^ 2 + _
      linarith only [hE]

private theorem forced_row (P h b : E4 → ℂ)
    (hh : MemLp h 2 volume) (hb : MemLp b 2 volume)
    (he : ∀ᵐ x ∂volume, P x = h x + b x) :
    Integrable (fun x => ‖P x‖ ^ 2) volume ∧
    (∫ x : E4, ‖P x‖ ^ 2) ≤
      2 * ((∫ x : E4, ‖h x‖ ^ 2) + (∫ x : E4, ‖b x‖ ^ 2)) := by
  have heq : P =ᵐ[volume] h + b := he
  have hp : MemLp P 2 volume := (memLp_congr_ae heq).mpr (hh.add hb)
  have hi := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  have hhi := (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
  have hbi := (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x : E4, 2 * (‖h x‖ ^ 2 + ‖b x‖ ^ 2) := by
      apply integral_mono_ae hi ((hhi.add hbi).const_mul 2)
      filter_upwards [he] with x hx
      change ‖P x‖ ^ 2 ≤ 2 * (‖h x‖ ^ 2 + ‖b x‖ ^ 2)
      rw [hx]
      exact add_energy _ _
    _ = _ := by rw [integral_const_mul, integral_add hhi hbi]

private theorem integral_of_jets (J : Fin 4 → Fin 4 → E4 → ℂ)
    (hJ : ∀ i j, Integrable (fun x => ‖J j i x‖ ^ 2) volume) :
    Integrable (fun x => ∑ i : Fin 4, ∑ j : Fin 4, ‖J j i x‖ ^ 2) volume ∧
    (∫ x : E4, ∑ i : Fin 4, ∑ j : Fin 4, ‖J j i x‖ ^ 2) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, ‖J j i x‖ ^ 2 := by
  have hi (i : Fin 4) : Integrable (fun x => ∑ j : Fin 4, ‖J j i x‖ ^ 2) volume :=
    integrable_finsetSum _ (fun j _ => hJ i j)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hJ i j)

private theorem integrate_comparison (L P : E4 → ℂ) (J : Fin 4 → Fin 4 → E4 → ℂ)
    (hL : Integrable (fun x => ‖L x‖ ^ 2) volume)
    (hP : Integrable (fun x => ‖P x‖ ^ 2) volume)
    (hJ : ∀ i j, Integrable (fun x => ‖J j i x‖ ^ 2) volume)
    (hc : ∀ x, ‖L x‖ ^ 2 ≤ 2 * ‖P x‖ ^ 2 +
      (1 / 32 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ‖J j i x‖ ^ 2) :
    (∫ x : E4, ‖L x‖ ^ 2) ≤ 2 * (∫ x : E4, ‖P x‖ ^ 2) +
      (1 / 32 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, ‖J j i x‖ ^ 2 := by
  obtain ⟨hi, he⟩ := integral_of_jets J hJ
  have h₁ := hP.const_mul (2 : ℝ)
  have h₂ := hi.const_mul (1 / 32 : ℝ)
  calc
    _ ≤ ∫ x : E4, (2 * ‖P x‖ ^ 2 +
          (1 / 32 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ‖J j i x‖ ^ 2) :=
      integral_mono hL (h₁.add h₂) hc
    _ = _ := by
      rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, he]

private theorem absorb_four (L P : Fin 4 → ℝ) (Q : ℝ)
    (hq : 0 ≤ Q) (he : (∑ k : Fin 4, L k) = Q)
    (hl : ∀ k, L k ≤ 2 * P k + (1 / 32 : ℝ) * Q) :
    Q ≤ 4 * ∑ k : Fin 4, P k := by
  have h : Q ≤ 2 * (∑ k : Fin 4, P k) + (1 / 8 : ℝ) * Q := by
    calc
      Q = ∑ k : Fin 4, L k := he.symm
      _ ≤ ∑ k : Fin 4, (2 * P k + (1 / 32 : ℝ) * Q) :=
        Finset.sum_le_sum fun k _ => hl k
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  linarith only [h, hq]

private theorem component_bound
    (σ : Fin 4 → ℝ) (hσ : ∀ i, |σ i| = 1)
    (f : Fin 4 → E4 → ℂ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i))
    (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
    (h b : Fin 4 → E4 → ℂ)
    (hh : ∀ k, MemLp (h k) 2 volume)
    (hb : ∀ k, MemLp (b k) 2 volume) :
    let J := fun (j i : Fin 4) (x : E4) => D (f i) j x
    let P := fun (k : Fin 4) (x : E4) =>
      ∑ j : Fin 4, ∑ i : Fin 4, (flatPrincipal k j i * σ j * σ i + a k j i x) • J j i x
    (∀ k j i x, J j i x ≠ 0 → |a k j i x| ≤ 1 / 32) →
    (∀ k, ∀ᵐ x ∂volume, P k x = h k x + b k x) →
    (∀ k, Integrable (fun x => ‖P k x‖ ^ 2) volume) ∧
    (∀ i j, Integrable (fun x => ‖J j i x‖ ^ 2) volume) ∧
    (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, ‖J j i x‖ ^ 2) ≤
      4 * (∑ k : Fin 4, ∫ x : E4, ‖P k x‖ ^ 2) ∧
    (∑ k : Fin 4, ∫ x : E4, ‖P k x‖ ^ 2) ≤
      2 * ((∑ k : Fin 4, ∫ x : E4, ‖h k x‖ ^ 2) +
           (∑ k : Fin 4, ∫ x : E4, ‖b k x‖ ^ 2)) := by
  intro J P ha he
  let c := fun k j i => flatPrincipal k j i * σ j * σ i
  let L := fun (k : Fin 4) (x : E4) =>
    ∑ j : Fin 4, ∑ i : Fin 4, c k j i • J j i x
  let Q := ∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, ‖J j i x‖ ^ 2
  obtain ⟨hL, hJ, henergy, _⟩ :=
    (every_signed_flat_coulomb_system_has_the_exact_complex_gradient_energy σ hσ).1 f hf
  have hP (k : Fin 4) := forced_row (P k) (h k) (b k) (hh k) (hb k) (he k)
  refine ⟨fun k => (hP k).1, hJ, ?_, ?_⟩
  · have hQ : 0 ≤ Q :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        integral_nonneg fun x => sq_nonneg _
    apply absorb_four (fun k => ∫ x : E4, ‖L k x‖ ^ 2)
      (fun k => ∫ x : E4, ‖P k x‖ ^ 2) Q hQ henergy
    intro k
    apply integrate_comparison (L k) (P k) J (hL k) (hP k).1 hJ
    intro x
    exact compare_row (c k) (fun j i => a k j i x) (fun j i => J j i x)
      (fun j i => ha k j i x)
  · rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => (hP k).2

private theorem aggregate {τ : Type} [Fintype τ] (Q P H B : τ → ℝ)
    (hq : ∀ t, Q t ≤ 4 * P t) (hp : ∀ t, P t ≤ 2 * (H t + B t)) :
    (∑ t, Q t) ≤ 4 * (∑ t, P t) ∧
    (∑ t, P t) ≤ 2 * ((∑ t, H t) + (∑ t, B t)) ∧
    (∑ t, Q t) ≤ 8 * ((∑ t, H t) + (∑ t, B t)) := by
  have h₁ : (∑ t, Q t) ≤ 4 * (∑ t, P t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => hq t
  have h₂ : (∑ t, P t) ≤ 2 * ((∑ t, H t) + (∑ t, B t)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => hp t
  exact ⟨h₁, h₂, by linarith only [h₁, h₂]⟩

private theorem rank_one_energy (ξ : Fin 4 → ℝ) (α : Fin 4 → ℂ) :
    (∑ i : Fin 4, ∑ j : Fin 4, ‖ξ j • α i‖ ^ 2) =
      (∑ j : Fin 4, ξ j ^ 2) * ∑ i : Fin 4, ‖α i‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem perturbed_symbol_bound
    (σ : Fin 4 → ℝ) (hσ : ∀ i, |σ i| = 1)
    (e : Fin 4 → Fin 4 → Fin 4 → ℝ) (he : ∀ k j i, |e k j i| ≤ 1 / 32)
    (ξ : Fin 4 → ℝ) (α : Fin 4 → ℂ) :
    (∑ j : Fin 4, ξ j ^ 2) * (∑ i : Fin 4, ‖α i‖ ^ 2) ≤
      4 * ∑ k : Fin 4, ‖∑ j : Fin 4, ∑ i : Fin 4,
        ((flatPrincipal k j i * σ j * σ i + e k j i) * ξ j) • α i‖ ^ 2 := by
  let c (k j i : Fin 4) := flatPrincipal k j i * σ j * σ i
  let G (j i : Fin 4) := ξ j • α i
  let Q := (∑ j : Fin 4, ξ j ^ 2) * (∑ i : Fin 4, ‖α i‖ ^ 2)
  let L (k : Fin 4) := ‖∑ j : Fin 4, ∑ i : Fin 4, (c k j i * ξ j) • α i‖ ^ 2
  let P (k : Fin 4) :=
    ‖∑ j : Fin 4, ∑ i : Fin 4, ((c k j i + e k j i) * ξ j) • α i‖ ^ 2
  have hQ : 0 ≤ Q :=
    mul_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have henergy : (∑ k : Fin 4, L k) = Q :=
    ((every_signed_flat_coulomb_system_has_the_exact_complex_gradient_energy σ hσ).2 ξ).1 α
  apply absorb_four L P Q hQ henergy
  intro k
  have h := compare_row (c k) (e k) G (fun j i _ => he k j i)
  unfold G at h
  rw [rank_one_energy ξ α] at h
  simp only [← mul_smul] at h
  exact h

theorem one_perturbed_coulomb_energy_controls_every_signed_gradient_row :
    ∀ (τ : Type) [Fintype τ] (σ : Fin 4 → ℝ), (∀ i, |σ i| = 1) →
    ∀ (f : τ → Fin 4 → E4 → ℂ),
    (∀ t i, ContDiff ℝ ∞ (f t i) ∧ HasCompactSupport (f t i)) →
    ∀ (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ) (h b : τ → Fin 4 → E4 → ℂ),
    (∀ t k, MemLp (h t k) 2 volume) →
    (∀ t k, MemLp (b t k) 2 volume) →
    let J := fun (t : τ) (j i : Fin 4) (x : E4) => D (f t i) j x
    let P := fun (t : τ) (k : Fin 4) (x : E4) =>
      ∑ j : Fin 4, ∑ i : Fin 4,
        (flatPrincipal k j i * σ j * σ i + a k j i x) • J t j i x
    (∀ t k j i x, J t j i x ≠ 0 → |a k j i x| ≤ 1 / 32) →
    (∀ t k, ∀ᵐ x ∂volume, P t k x = h t k x + b t k x) →
    let Q := ∑ t : τ, ∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, ‖J t j i x‖ ^ 2
    let U := ∑ t : τ, ∑ k : Fin 4, ∫ x : E4, ‖P t k x‖ ^ 2
    let H := ∑ t : τ, ∑ k : Fin 4, ∫ x : E4, ‖h t k x‖ ^ 2
    let B := ∑ t : τ, ∑ k : Fin 4, ∫ x : E4, ‖b t k x‖ ^ 2
    (∀ t k, Integrable (fun x => ‖P t k x‖ ^ 2) volume) ∧
    (∀ t i j, Integrable (fun x => ‖J t j i x‖ ^ 2) volume) ∧
    (Q ≤ 4 * U ∧ U ≤ 2 * (H + B) ∧ Q ≤ 8 * (H + B)) ∧
    ∀ (e : Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ k j i, |e k j i| ≤ 1 / 32) →
    ∀ ξ : Fin 4 → ℝ,
      let S := fun (α : Fin 4 → ℂ) (k : Fin 4) =>
        ∑ j : Fin 4, ∑ i : Fin 4, ((flatPrincipal k j i * σ j * σ i + e k j i) * ξ j) • α i
      (∀ α, (∑ j : Fin 4, ξ j ^ 2) * (∑ i : Fin 4, ‖α i‖ ^ 2) ≤
        4 * ∑ k : Fin 4, ‖S α k‖ ^ 2) ∧
      (ξ ≠ 0 → Function.Injective S) := by
  intro τ inst σ hσ f hf a h b hh hb J P ha he Q U H B
  have hcomp (t : τ) :=
    component_bound σ hσ (f t) (hf t) a (h t) (b t) (hh t) (hb t) (ha t) (he t)
  refine ⟨fun t => (hcomp t).1, fun t => (hcomp t).2.1, ?_, ?_⟩
  swap
  · intro e hsmall ξ S
    have hbnd := perturbed_symbol_bound σ hσ e hsmall ξ
    refine ⟨hbnd, fun hξ => ?_⟩
    exact injective_of_symbol_bound (fun k j i => flatPrincipal k j i * σ j * σ i + e k j i)
      ξ hξ 4 hbnd
  exact aggregate
    (fun t : τ => ∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, ‖J t j i x‖ ^ 2)
    (fun t : τ => ∑ k : Fin 4, ∫ x : E4, ‖P t k x‖ ^ 2)
    (fun t : τ => ∑ k : Fin 4, ∫ x : E4, ‖h t k x‖ ^ 2)
    (fun t : τ => ∑ k : Fin 4, ∫ x : E4, ‖b t k x‖ ^ 2)
    (fun t => (hcomp t).2.2.1) (fun t => (hcomp t).2.2.2)

private theorem checkedExpected :
  ∀ (τ : Type) [Fintype τ] (σ : Fin 4 → ℝ), (∀ i, |σ i| = 1) →
    ∀ (f : τ → Fin 4 → E4 → ℂ),
    (∀ t i, ContDiff ℝ ∞ (f t i) ∧ HasCompactSupport (f t i)) →
    ∀ (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ) (h b : τ → Fin 4 → E4 → ℂ),
    (∀ t k, MemLp (h t k) 2 volume) →
    (∀ t k, MemLp (b t k) 2 volume) →
    let J := fun (t : τ) (j i : Fin 4) (x : E4) => D (f t i) j x
    let P := fun (t : τ) (k : Fin 4) (x : E4) =>
      ∑ j : Fin 4, ∑ i : Fin 4,
        (flatPrincipal k j i * σ j * σ i + a k j i x) • J t j i x
    (∀ t k j i x, J t j i x ≠ 0 → |a k j i x| ≤ 1 / 32) →
    (∀ t k, ∀ᵐ x ∂volume, P t k x = h t k x + b t k x) →
    let Q := ∑ t : τ, ∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, ‖J t j i x‖ ^ 2
    let U := ∑ t : τ, ∑ k : Fin 4, ∫ x : E4, ‖P t k x‖ ^ 2
    let H := ∑ t : τ, ∑ k : Fin 4, ∫ x : E4, ‖h t k x‖ ^ 2
    let B := ∑ t : τ, ∑ k : Fin 4, ∫ x : E4, ‖b t k x‖ ^ 2
    (∀ t k, Integrable (fun x => ‖P t k x‖ ^ 2) volume) ∧
    (∀ t i j, Integrable (fun x => ‖J t j i x‖ ^ 2) volume) ∧
    (Q ≤ 4 * U ∧ U ≤ 2 * (H + B) ∧ Q ≤ 8 * (H + B)) ∧
    ∀ (e : Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ k j i, |e k j i| ≤ 1 / 32) →
    ∀ ξ : Fin 4 → ℝ,
      let S := fun (α : Fin 4 → ℂ) (k : Fin 4) =>
        ∑ j : Fin 4, ∑ i : Fin 4, ((flatPrincipal k j i * σ j * σ i + e k j i) * ξ j) • α i
      (∀ α, (∑ j : Fin 4, ξ j ^ 2) * (∑ i : Fin 4, ‖α i‖ ^ 2) ≤
        4 * ∑ k : Fin 4, ‖S α k‖ ^ 2) ∧
      (ξ ≠ 0 → Function.Injective S) := one_perturbed_coulomb_energy_controls_every_signed_gradient_row

end KnotHolonomy.ProofExecution20261113.OriginalOnePerturbedCoulombEnergyControlsEverySignedGradientRow
