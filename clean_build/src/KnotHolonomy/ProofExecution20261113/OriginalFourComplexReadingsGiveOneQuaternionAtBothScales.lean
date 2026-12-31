import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets
import Mathlib.Analysis.Quaternion

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped _root_.Topology InnerProductSpace BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)

namespace KnotHolonomy.ProofExecution20261113.OriginalFourComplexReadingsGiveOneQuaternionAtBothScales

/- For a single matrix entry the real projection is a real linear map.
No condition on the imaginary part of a continuous representative is used. -/
private def entry (i : Fin 2 × Fin 2) : C4 →L[ℝ] ℝ :=
  Complex.reCLM.comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 × Fin 2 => ℂ) i)

private def contribution (i : Fin 2 × Fin 2) (q : Quaternion ℝ) :
    C4 →L[ℝ] Quaternion ℝ :=
  (entry i).smulRight q

private theorem contribution_value (i : Fin 2 × Fin 2)
    (q : Quaternion ℝ) (v : C4) :
    contribution i q v = (v i).re • q := by
  rfl

private theorem continuous_row_sum
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (i : Fin 2 × Fin 2)
    (G : Fin 4 → E4 → C4)
    (hc : ∀ l, Continuous (G l)) :
    Continuous (fun z => ∑ l : Fin 4, (G l z i).re • b l) := by
  apply continuous_finsetSum
  intro l _
  exact (contribution i (b l)).continuous.comp (hc l)

private theorem strong_row_sum
    (x : E4) (hx : x ∈ Metric.ball (0 : E4) 1)
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (i : Fin 2 × Fin 2)
    (G : Fin 4 → ℕ → E4 → C4)
    (hs : ∀ l, StrongReadAt 3 x (G l)) :
    StrongReadAt 3 x (fun n z => ∑ l : Fin 4, (G l n z i).re • b l) := by
  have hop :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x hx
  let H := fun (l : Fin 4) (n : ℕ) (z : E4) =>
    contribution i (b l) (G l n z)
  have hH : ∀ l, StrongReadAt 3 x (H l) := by
    intro l
    exact hop.2.2.1 (contribution i (b l)) (G l) (hs l)
  exact hop.2.2.2.1 H hH

/- Rescale before or after the finite synthesis. This identity holds
globally and involves no comparison of exceptional sets. -/
private theorem scale_row_sum
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (i : Fin 2 × Fin 2)
    (v : Fin 4 → C4)
    (c : ℝ) :
    (∑ l : Fin 4, ((c • v l) i).re • b l) =
      c • (∑ l : Fin 4, (v l i).re • b l) := by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [← contribution_value, ← contribution_value]
  exact map_smul (contribution i (b l)) c (v l)

private theorem strong_scaled_row_sum
    (x : E4) (hx : x ∈ Metric.ball (0 : E4) 1)
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (i : Fin 2 × Fin 2)
    (G : Fin 4 → ℕ → E4 → C4)
    (t : ℕ → ℝ)
    (hs : ∀ l, StrongReadAt 3 x (fun n z => t n • G l n z)) :
    StrongReadAt 3 x (fun n z => t n • (∑ l : Fin 4, (G l n z i).re • b l)) := by
  let H := fun (l : Fin 4) (n : ℕ) (z : E4) => t n • G l n z
  have h := strong_row_sum x hx b i H hs
  have he :
      (fun (n : ℕ) (z : E4) => ∑ l : Fin 4, (H l n z i).re • b l) =
        (fun n z => t n • (∑ l : Fin 4, (G l n z i).re • b l)) := by
    funext n z
    exact scale_row_sum b i (fun l => G l n z) (t n)
  rw [← he]
  exact h

private theorem reconstruct_at_point
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (R : Fin 4 → Quaternion ℝ)
    (G : Fin 4 → C4)
    (h : ∀ l i, G l i = (⟪b l, R (coord i)⟫_ℝ : ℂ))
    (j : Fin 4) :
    (∑ l : Fin 4, (G l (coord.symm j)).re • b l) = R j := by
  calc
    _ = ∑ l : Fin 4, ⟪b l, R j⟫_ℝ • b l := by
      apply Finset.sum_congr rfl
      intro l _
      rw [h l (coord.symm j), coord.apply_symm_apply, Complex.ofReal_re]
    _ = R j := b.sum_repr' (R j)

private theorem reconstruct_on_window
    (x : E4) (r : ℝ)
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (R : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (G : Fin 4 → ℕ → E4 → C4)
    (ha : ∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x r),
      ∀ l i, G l n z i = (⟪b l, R (coord i) n z⟫_ℝ : ℂ)) :
    ∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x r),
      ∀ j, (∑ l : Fin 4, (G l n z (coord.symm j)).re • b l) = R j n z := by
  intro n
  filter_upwards [ha n] with z hz
  exact reconstruct_at_point b coord (fun j => R j n z) (fun l => G l n z) hz

/- The recovered representative reads back to the entire complex entry
on the open window. The imaginary part vanishes there by continuity. -/
private theorem continuous_entry
    (g : E4 → C4) (hg : Continuous g) (i : Fin 2 × Fin 2) :
    Continuous (fun z => g z i) := by
  exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 × Fin 2 => ℂ) i).continuous.comp hg

private theorem recover_complex_reading
    (x : E4) (r : ℝ)
    (q : Quaternion ℝ)
    (i : Fin 2 × Fin 2)
    (g : E4 → C4)
    (u v : E4 → Quaternion ℝ)
    (hg : Continuous g) (hu : Continuous u)
    (he : u =ᵐ[volume.restrict (Metric.ball x r)] v)
    (ha : ∀ᵐ z ∂volume.restrict (Metric.ball x r), g z i = (⟪q, v z⟫_ℝ : ℂ)) :
    EqOn (fun z => g z i) (fun z => (⟪q, u z⟫_ℝ : ℂ)) (Metric.ball x r) := by
  have hc : Continuous (fun z => (⟪q, u z⟫_ℝ : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_const (y := q)).inner hu)
  refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4)) ?_ Metric.isOpen_ball
    (continuous_entry g hg i).continuousOn hc.continuousOn
  filter_upwards [he, ha] with z hz h
  change g z i = (⟪q, u z⟫_ℝ : ℂ)
  rw [hz]
  exact h

private theorem recover_all_readings
    (x : E4) (r : ℝ)
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (R T : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (G : Fin 4 → ℕ → E4 → C4)
    (hg : ∀ l n, Continuous (G l n))
    (ht : ∀ j n, Continuous (T j n))
    (ha : ∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x r),
      ∀ l i, G l n z i = (⟪b l, R (coord i) n z⟫_ℝ : ℂ))
    (he : ∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x r), ∀ j, T j n z = R j n z) :
    ∀ n, ∀ z ∈ Metric.ball x r, ∀ l i,
      G l n z i = (⟪b l, T (coord i) n z⟫_ℝ : ℂ) := by
  intro n z hz l i
  have hv : T (coord i) n =ᵐ[volume.restrict (Metric.ball x r)] R (coord i) n :=
    (he n).mono fun _ h => h (coord i)
  have hr : ∀ᵐ y ∂volume.restrict (Metric.ball x r),
      G l n y i = (⟪b l, R (coord i) n y⟫_ℝ : ℂ) :=
    (ha n).mono fun _ h => h l i
  exact recover_complex_reading x r (b l) i (G l n) (T (coord i) n) (R (coord i) n)
    (hg l n) (ht (coord i) n) hv hr hz

private theorem unique_on_window
    (x : E4) (r : ℝ)
    (R T S : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (ht : ∀ j n, Continuous (T j n))
    (hs : ∀ j n, Continuous (S j n))
    (he : ∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x r), ∀ j, T j n z = R j n z)
    (hf : ∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x r), ∀ j, S j n z = R j n z) :
    ∀ j n, EqOn (S j n) (T j n) (Metric.ball x r) := by
  intro j n
  refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4)) ?_ Metric.isOpen_ball
    (hs j n).continuousOn (ht j n).continuousOn
  filter_upwards [he n, hf n] with z hz hw
  exact (hw j).trans (hz j).symm

theorem four_complex_readings_give_one_quaternion_at_both_scales :
  ∀ x ∈ Metric.ball (0 : E4) 1, ∀ r : ℝ, 0 < r →
  ∀ (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (t : ℕ → ℝ)
    (R : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (G : Fin 4 → ℕ → E4 → C4),
    (∀ l n, Continuous (G l n)) →
    (∀ l, StrongReadAt 3 x (G l)) →
    (∀ l, StrongReadAt 3 x (fun n z => t n • G l n z)) →
    (∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x r),
      ∀ l i, G l n z i = (⟪b l, R (coord i) n z⟫_ℝ : ℂ)) →
    let T := fun (j : Fin 4) (n : ℕ) (z : E4) =>
      ∑ l : Fin 4, (G l n z (coord.symm j)).re • b l
    (∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x r), ∀ j, T j n z = R j n z) ∧
    (∀ j n, Continuous (T j n)) ∧
    (∀ j, StrongReadAt 3 x (T j)) ∧
    (∀ j, StrongReadAt 3 x (fun n z => t n • T j n z)) ∧
    (∀ n, ∀ z ∈ Metric.ball x r, ∀ l i,
      G l n z i = (⟪b l, T (coord i) n z⟫_ℝ : ℂ)) ∧
    ∀ S : Fin 4 → ℕ → E4 → Quaternion ℝ,
      (∀ j n, Continuous (S j n)) →
      (∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x r), ∀ j, S j n z = R j n z) →
      ∀ j n, EqOn (S j n) (T j n) (Metric.ball x r) := by
  intro x hx r _hr b coord t R G hg hs ht ha T
  have he : ∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x r), ∀ j, T j n z = R j n z :=
    reconstruct_on_window x r b coord R G ha
  have hc : ∀ j n, Continuous (T j n) := by
    intro j n
    exact continuous_row_sum b (coord.symm j) (fun l => G l n) (fun l => hg l n)
  refine ⟨he, hc, ?_, ?_, ?_, ?_⟩
  · intro j
    exact strong_row_sum x hx b (coord.symm j) G hs
  · intro j
    exact strong_scaled_row_sum x hx b (coord.symm j) G t ht
  · exact recover_all_readings x r b coord R T G hg hc ha he
  · intro S hS hSR
    exact unique_on_window x r R T S hc hS he hSR

private theorem checkedExpected :
  ∀ x ∈ Metric.ball (0 : E4) 1, ∀ r : ℝ, 0 < r →
  ∀ (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (t : ℕ → ℝ)
    (R : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (G : Fin 4 → ℕ → E4 → C4),
    (∀ l n, Continuous (G l n)) →
    (∀ l, StrongReadAt 3 x (G l)) →
    (∀ l, StrongReadAt 3 x (fun n z => t n • G l n z)) →
    (∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x r),
      ∀ l i, G l n z i = (⟪b l, R (coord i) n z⟫_ℝ : ℂ)) →
    let T := fun (j : Fin 4) (n : ℕ) (z : E4) =>
      ∑ l : Fin 4, (G l n z (coord.symm j)).re • b l
    (∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x r), ∀ j, T j n z = R j n z) ∧
    (∀ j n, Continuous (T j n)) ∧
    (∀ j, StrongReadAt 3 x (T j)) ∧
    (∀ j, StrongReadAt 3 x (fun n z => t n • T j n z)) ∧
    (∀ n, ∀ z ∈ Metric.ball x r, ∀ l i,
      G l n z i = (⟪b l, T (coord i) n z⟫_ℝ : ℂ)) ∧
    ∀ S : Fin 4 → ℕ → E4 → Quaternion ℝ,
      (∀ j n, Continuous (S j n)) →
      (∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x r), ∀ j, S j n z = R j n z) →
      ∀ j n, EqOn (S j n) (T j n) (Metric.ball x r) := four_complex_readings_give_one_quaternion_at_both_scales

end KnotHolonomy.ProofExecution20261113.OriginalFourComplexReadingsGiveOneQuaternionAtBothScales
