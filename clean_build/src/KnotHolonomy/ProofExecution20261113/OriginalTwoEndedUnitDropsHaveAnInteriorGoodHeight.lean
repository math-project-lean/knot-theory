import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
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
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ENNReal
set_option maxRecDepth 4096
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoEndedUnitDropsHaveAnInteriorGoodHeight

universe u

theorem the_same_original_two_end_drop_has_an_interior_height_good_on_both_sides :
  ∀ {P : Type u} [MeasurableSpace P] (μ : Measure P)
    (h A : P → ℝ) (B : Bool → ℝ → ℝ),
    Measurable h → Integrable A μ → (∀ p, 0 ≤ A p) → (∀ e t, 0 ≤ B e t) →
    (∀ g : ℝ → ℝ, (∀ t ≤ 1, g t = 0) →
      Integrable (fun p => g (h p) * A p) μ →
      (∀ e, Integrable (fun t => g t * B e t) volume) ∧
      (∫ p, g (h p) * A p ∂μ) = ∫ t, g t * (B false t + B true t)) →
    let T := fun t : ℝ => ∫ p in {p | t ≤ h p}, A p ∂μ
    Antitone T ∧
    ∀ a : ℝ, 2 ≤ a →
      IntegrableOn (fun t => B false t + B true t) (Ico a (a+1)) ∧
      T a - T (a+1) = (∫ t in Ico a (a+1), B false t + B true t) ∧
      ∀ (G : ℝ → Prop) (θ : ℝ), 0 < θ →
        (∀ᵐ t : ℝ, 2 < t → G t) → T a - T (a+1) ≤ θ →
        ∃ t ∈ Ioo a (a+1), G t ∧
          B false t + B true t ≤ 2 * θ ∧ (∀ e, B e t ≤ 2 * θ) ∧
          T (a+1) ≤ T t ∧ T t ≤ T a := by
  intro P _ μ h A B hh hA hA0 hB0 hpush T
  have hanti : Antitone T := by
    intro s t hst
    have hsub : {p | t ≤ h p} ⊆ {p | s ≤ h p} := fun _ hp => hst.trans hp
    exact setIntegral_mono_set hA.integrableOn (Eventually.of_forall hA0) hsub.eventuallySubset
  refine ⟨hanti, ?_⟩
  intro a ha
  let I := Ico a (a + 1)
  let J := Ioo a (a + 1)
  let C := fun t => B false t + B true t
  let g := I.indicator (fun _ => (1 : ℝ))
  have hI : MeasurableSet I := measurableSet_Ico
  have hIJ : J ⊆ I := Ioo_subset_Ico_self
  have hg (t : ℝ) (ht : t ≤ 1) : g t = 0 := by
    have hn : t ∉ I := fun he => (by linarith only [ha, ht, he.1])
    exact indicator_of_notMem hn _
  have hind (f : ℝ → ℝ) : (fun t => g t * f t) = I.indicator f := by
    funext t
    by_cases ht : t ∈ I <;> simp [g, ht]
  have hpre : (fun p => g (h p) * A p) = (h ⁻¹' I).indicator A := by
    funext p
    by_cases hp : h p ∈ I <;> simp [g, hp]
  have hi : Integrable (fun p => g (h p) * A p) μ := by
    rw [hpre]
    exact hA.indicator (hI.preimage hh)
  obtain ⟨hends, he⟩ := hpush g hg hi
  have hend (e : Bool) : IntegrableOn (B e) I volume := by
    apply (integrable_indicator_iff hI).mp
    rw [← hind (B e)]
    exact hends e
  have hC : IntegrableOn C I volume := (hend false).add (hend true)
  have hC0 (t : ℝ) : 0 ≤ C t := add_nonneg (hB0 false t) (hB0 true t)
  have hdiff : h ⁻¹' I = {p | a ≤ h p} \ {p | a + 1 ≤ h p} := by
    ext p
    change (a ≤ h p ∧ h p < a + 1) ↔ (a ≤ h p ∧ ¬ a + 1 ≤ h p)
    rw [not_le]
  have hdrop : T a - T (a + 1) = ∫ t in I, C t := by
    have hsub : {p | a + 1 ≤ h p} ⊆ {p | a ≤ h p} :=
      fun _ hp => (lt_add_one a).le.trans hp
    have htail : MeasurableSet {p | a + 1 ≤ h p} := hh measurableSet_Ici
    calc
      _ = ∫ p in h ⁻¹' I, A p ∂μ := by
        rw [hdiff, setIntegral_sdiff htail hA.integrableOn hsub]
      _ = ∫ p, g (h p) * A p ∂μ := by
        rw [hpre, integral_indicator (hI.preimage hh)]
      _ = ∫ t, g t * C t := he
      _ = _ := by rw [hind C, integral_indicator hI]
  refine ⟨hC, hdrop, ?_⟩
  intro G θ hθ hG hsmall
  by_contra hnone
  have hlo : (fun _ : ℝ => 2 * θ) ≤ᵐ[volume.restrict J] C := by
    filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ioo),
      ae_restrict_of_ae hG] with t ht hgt
    apply le_of_not_ge
    intro hle
    apply hnone
    refine ⟨t, ht, hgt (ha.trans_lt ht.1), hle, ?_, hanti ht.2.le, hanti ht.1.le⟩
    intro e
    cases e with
    | false => exact (le_add_of_nonneg_right (hB0 true t)).trans hle
    | true => exact (le_add_of_nonneg_left (hB0 false t)).trans hle
  have hc : IntegrableOn (fun _ : ℝ => 2 * θ) J volume :=
    integrableOn_const (by unfold J; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hbad : 2 * θ ≤ θ := calc
    _ = ∫ _ in J, 2 * θ := by
      unfold J
      rw [setIntegral_const, Real.volume_real_Ioo_of_le (lt_add_one a).le,
        add_sub_cancel_left, smul_eq_mul, one_mul]
    _ ≤ ∫ t in J, C t := setIntegral_mono_ae_restrict hc (hC.mono_set hIJ) hlo
    _ ≤ ∫ t in I, C t :=
      setIntegral_mono_set hC (Eventually.of_forall hC0) hIJ.eventuallySubset
    _ = T a - T (a + 1) := hdrop.symm
    _ ≤ θ := hsmall
  linarith only [hbad, hθ]

end KnotHolonomy.ProofExecution20261113.OriginalTwoEndedUnitDropsHaveAnInteriorGoodHeight
