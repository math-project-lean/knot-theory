import KnotHolonomy.ProofExecution20261113.OriginalOneRellichSubsequenceKeepsAllThreeRealColorsAndEveryLowerOrderedSlot
import KnotHolonomy.ProofExecution20261113.OriginalActualCompactNativeChartJetsHaveTheirContinuousValue

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)
open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace _root_.Topology ENNReal
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (Flat OrderedWeakJets)
local notation "C" => EuclideanSpace ℝ (Fin 3 × Fin 4)
open OriginalOneRellichSubsequenceKeepsAllThreeRealColorsAndEveryLowerOrderedSlot
open OriginalActualCompactNativeChartJetsHaveTheirContinuousValue

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualRepeatedRealColorSuppliesTheSameBoundedPointwiseCauchyRows


/-- The number of terms is fixed by the ambient dimension and order.
Keep the sum in the order used by the continuous representative theorem. -/
private def rowBound (b : ℝ) : ℝ :=
  ∑ j : Fin 4, ∑ _a : Fin j.val → Fin 4, b

private theorem rowBound_nonneg (b : ℝ) (hb : 0 ≤ b) :
    0 ≤ rowBound b := by
  unfold rowBound
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hb

private theorem rowBound_controls
    (O : Set E4) (a : List (Fin 4) → Lp C 2 (Flat O))
    (b : ℝ) (ha : ∀ u : List (Fin 4), u.length ≤ 3 → ‖a u‖ ≤ b) :
    (∑ j : Fin 4, ∑ i : Fin j.val → Fin 4, ‖a (List.ofFn i)‖) ≤ rowBound b := by
  unfold rowBound
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  apply ha
  rw [List.length_ofFn]
  exact Nat.le_of_lt_succ j.isLt

/-- The larger chart gives a single constant for all rows and all n.
The equality of representatives is only used on the small open ball. -/
private theorem boundInside
    (x : E4) (R r b : ℝ) (hr : 0 < r) (hrR : r < R)
    (hR : Metric.closedBall x R ⊆ Metric.ball (0 : E4) 1)
    (hb : 0 ≤ b) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ a : List (Fin 4) → Lp C 2 (Flat (Metric.ball x R)),
        OrderedWeakJets (Metric.ball x R) 3 a →
        (∀ u : List (Fin 4), u.length ≤ 3 → ‖a u‖ ≤ b) →
        ∀ᵐ z ∂Flat (Metric.ball x r), ‖a [] z‖ ≤ A := by
  obtain ⟨D, hD, hcont⟩ :=
    the_actual_ordered_h3_chart_rows_have_their_same_continuous_zero_value
      C x R (Metric.closedBall x r) (hr.trans hrR) hR
      (isCompact_closedBall _ _) (Metric.closedBall_subset_ball hrR)
  refine ⟨D * rowBound b, mul_nonneg hD.le (rowBound_nonneg b hb), ?_⟩
  intro a hweak hnorm
  obtain ⟨G, _, heq, hG, _⟩ := hcont a hweak
  have he : G =ᵐ[Flat (Metric.ball x r)] fun z => a [] z :=
    ae_restrict_of_ae_restrict_of_subset Metric.ball_subset_closedBall heq
  filter_upwards [he] with z hz
  change G z = a [] z at hz
  rw [← hz]
  exact (hG z).trans (mul_le_mul_of_nonneg_left
    (rowBound_controls (Metric.ball x R) a b hnorm) hD.le)

/-- Both zero slots are compared with the *same* subsequence of actual
values. Countable intersection produces one exceptional set per row. -/
private theorem transferZero
    (O V : Set E4) (hOV : O ⊆ V) (A : ℝ)
    (L : C4 →L[ℝ] C) (w : ℕ → E4 → C4)
    (a : ℕ → Lp C 2 (Flat V)) (f : ℕ → Lp C 2 (Flat O))
    (ha : ∀ n, ⇑(a n) =ᵐ[Flat V] fun z => L (w n z))
    (hf : ∀ n, ⇑(f n) =ᵐ[Flat O] fun z => L (w n z))
    (hb : ∀ n, ∀ᵐ z ∂Flat O, ‖a n z‖ ≤ A)
    (hc : ∀ᵐ z ∂(volume : Measure E4), CauchySeq (fun n => w n z)) :
    ∀ᵐ z ∂Flat O, (∀ n, ‖f n z‖ ≤ A) ∧ CauchySeq (fun n => f n z) := by
  have he : ∀ᵐ z ∂Flat O, ∀ n, f n z = L (w n z) :=
    ae_all_iff.mpr hf
  have hbound : ∀ᵐ z ∂Flat O, ∀ n, ‖f n z‖ ≤ A := by
    apply ae_all_iff.mpr
    intro n
    have ha' : ⇑(a n) =ᵐ[Flat O] fun z => L (w n z) :=
      ae_restrict_of_ae_restrict_of_subset hOV (ha n)
    have heq : ⇑(f n) =ᵐ[Flat O] ⇑(a n) := (hf n).trans ha'.symm
    filter_upwards [heq, hb n] with z hz h
    rw [hz]
    exact h
  have hc' : ∀ᵐ z ∂Flat O, CauchySeq (fun n => w n z) := ae_restrict_of_ae hc
  filter_upwards [he, hbound, hc'] with z hz h hcz
  refine ⟨h, ?_⟩
  have hseq : (fun n => f n z) = fun n => L (w n z) := funext hz
  rw [hseq]
  exact L.uniformContinuous.comp_cauchySeq hcz

theorem the_actual_repeated_real_color_supplies_the_same_bounded_pointwise_cauchy_rows :
∀ (_split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (K : Set E4) (B : ℝ), IsCompact K → 0 ≤ B →
  ∀ (w : ℕ → Fin 4 → E4 → C4)
    (U₁ : ℕ → Fin 4 → Fin 4 → E4 → C4)
    (D₂ : ℕ → Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
  let good := fun v : E4 → C4 =>
    Function.support v ⊆ K ∧ MemLp v 2 volume ∧ (eLpNorm v 2 volume).toReal ≤ B
  (∀ n l, good (w n l)) →
  (∀ n l j, good (U₁ n l j) ∧ firstWeakJet (w n l) (U₁ n l j) j) →
  (∀ n l j k, good (D₂ n l j k) ∧ firstWeakJet (U₁ n l j) (D₂ n l j k) k) →
  (∀ n l j k i, good (Q n l j k i) ∧ firstWeakJet (D₂ n l j k) (Q n l j k i) i) →
  ∀ coord : (Fin 2 × Fin 2) ≃ Fin 4,
  ∃ L : C4 →L[ℝ] C,
    (∀ (v : C4) (p : Fin 3 × Fin 4),
      (L v).ofLp p = (v.ofLp (coord.symm p.2)).re) ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
    ∀ (x : E4) (R r : ℝ), 0 < r → r < R →
      Metric.closedBall x R ⊆ Metric.ball (0 : E4) 1 →
      let O := Metric.ball x r
      ∃ A : ℝ, 0 ≤ A ∧
      ∀ l : Fin 4, ∃ jets : ℕ → List (Fin 4) → Lp C 2 (Flat O),
        (∀ n, OrderedWeakJets O 3 (jets n) ∧
          (∀ u : List (Fin 4), u.length ≤ 3 → ‖jets n u‖ ≤ ‖L‖ * B) ∧
          (⇑(jets n []) =ᵐ[Flat O] fun x => L (w (σ n) l x)) ∧
          (∀ j, ⇑(jets n [j]) =ᵐ[Flat O] fun x => L (U₁ (σ n) l j x))) ∧
        (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => jets n u)) ∧
        ∀ᵐ z ∂Flat O, (∀ n, ‖jets n [] z‖ ≤ A) ∧
          CauchySeq (fun n => jets n [] z) := by
  intro split K B hK hB w U₁ D₂ Q good hw hU hD hQ coord
  obtain ⟨L, hL, σ, hs, rows⟩ :=
    one_rellich_subsequence_keeps_all_three_real_colors_and_every_lower_ordered_slot
      split K B hK hB w U₁ D₂ Q hw hU hD hQ coord
  refine ⟨L, hL, σ, hs, ?_⟩
  intro x R r hr hrR hR O
  let V := Metric.ball x R
  have hOV : O ⊆ V := Metric.ball_subset_ball hrR.le
  obtain ⟨A, hA, hbound⟩ :=
    boundInside x R r (‖L‖ * B) hr hrR hR (mul_nonneg (norm_nonneg _) hB)
  refine ⟨A, hA, ?_⟩
  intro l
  obtain ⟨a, ha, _, _⟩ := rows V Metric.isOpen_ball l
  obtain ⟨jets, hj, hc, hwc⟩ := rows O Metric.isOpen_ball l
  refine ⟨jets, hj, hc, ?_⟩
  exact transferZero O V hOV A L (fun n => w (σ n) l)
    (fun n => a n []) (fun n => jets n [])
    (fun n => (ha n).2.2.1)
    (fun n => (hj n).2.2.1)
    (fun n => hbound (a n) (ha n).1 (ha n).2.1)
    hwc

private theorem checkedExpected :
  ∀ (_split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (K : Set E4) (B : ℝ), IsCompact K → 0 ≤ B →
  ∀ (w : ℕ → Fin 4 → E4 → C4)
    (U₁ : ℕ → Fin 4 → Fin 4 → E4 → C4)
    (D₂ : ℕ → Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
  let good := fun v : E4 → C4 =>
    Function.support v ⊆ K ∧ MemLp v 2 volume ∧ (eLpNorm v 2 volume).toReal ≤ B
  (∀ n l, good (w n l)) →
  (∀ n l j, good (U₁ n l j) ∧ firstWeakJet (w n l) (U₁ n l j) j) →
  (∀ n l j k, good (D₂ n l j k) ∧ firstWeakJet (U₁ n l j) (D₂ n l j k) k) →
  (∀ n l j k i, good (Q n l j k i) ∧ firstWeakJet (D₂ n l j k) (Q n l j k i) i) →
  ∀ coord : (Fin 2 × Fin 2) ≃ Fin 4,
  ∃ L : C4 →L[ℝ] C,
    (∀ (v : C4) (p : Fin 3 × Fin 4),
      (L v).ofLp p = (v.ofLp (coord.symm p.2)).re) ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
    ∀ (x : E4) (R r : ℝ), 0 < r → r < R →
      Metric.closedBall x R ⊆ Metric.ball (0 : E4) 1 →
      let O := Metric.ball x r
      ∃ A : ℝ, 0 ≤ A ∧
      ∀ l : Fin 4, ∃ jets : ℕ → List (Fin 4) → Lp C 2 (Flat O),
        (∀ n, OrderedWeakJets O 3 (jets n) ∧
          (∀ u : List (Fin 4), u.length ≤ 3 → ‖jets n u‖ ≤ ‖L‖ * B) ∧
          (⇑(jets n []) =ᵐ[Flat O] fun x => L (w (σ n) l x)) ∧
          (∀ j, ⇑(jets n [j]) =ᵐ[Flat O] fun x => L (U₁ (σ n) l j x))) ∧
        (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => jets n u)) ∧
        ∀ᵐ z ∂Flat O, (∀ n, ‖jets n [] z‖ ≤ A) ∧
          CauchySeq (fun n => jets n [] z) := the_actual_repeated_real_color_supplies_the_same_bounded_pointwise_cauchy_rows

end KnotHolonomy.ProofExecution20261113.OriginalTheActualRepeatedRealColorSuppliesTheSameBoundedPointwiseCauchyRows
