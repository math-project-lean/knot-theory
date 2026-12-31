import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyPrimalBootstrapsOnItsSameNestedCutoffs

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff ENNReal InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open private weak_sub from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAdjointBootstrapsOnItsSameNestedCutoffs
open private weak_add weak_eq_of_zero_eq from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyPrimalBootstrapsOnItsSameNestedCutoffs

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev C := EuclideanSpace ℝ (Fin 3 × Fin 4)
abbrev Slots (O : Set V) := List (Fin 4) → Lp C 2 ((volume : Measure V).restrict O)

/-- Restriction of the existing physical L2 read to a smaller ordinary patch.
It changes the measure restriction only, and preserves the same representative
almost everywhere on that smaller patch. -/
def physicalRestriction (U O : Set V) (hOU : O ⊆ U) :
    Lp C 2 ((volume : Measure V).restrict U) →L[ℝ]
      Lp C 2 ((volume : Measure V).restrict O) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using
      (Measure.restrict_mono hOU le_rfl :
        (volume : Measure V).restrict O ≤ (volume : Measure V).restrict U))

theorem same_physical_restriction_has_the_literal_read
    (U O : Set V) (hOU : O ⊆ U)
    (u : Lp C 2 ((volume : Measure V).restrict U)) :
    (fun x => physicalRestriction U O hOU u x) =ᵐ[(volume : Measure V).restrict O]
      fun x => u x := by
  exact Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using
      (Measure.restrict_mono hOU le_rfl :
        (volume : Measure V).restrict O ≤ (volume : Measure V).restrict U)) u

theorem same_physical_restriction_is_norm_nonincreasing
    (U O : Set V) (hOU : O ⊆ U) : ‖physicalRestriction U O hOU‖ ≤ (1 : ℝ) := by
  simpa [physicalRestriction] using
    (Lp.norm_LpToLpOfMeasureLeSMul_le (p := 2) (E := C)
      (μ := (volume : Measure V).restrict O)
      (ν := (volume : Measure V).restrict U) (c := 1) (by simp)
      (by simpa only [one_smul] using
        (Measure.restrict_mono hOU le_rfl :
          (volume : Measure V).restrict O ≤ (volume : Measure V).restrict U)))

/-- Every existing weak word restricts without changing its actual value.
The test and its directional derivative vanish off the same smaller patch,
so the two original weak identities have literally equal integrals. -/
theorem same_actual_ordered_weak_jets_restrict_to_the_smaller_patch
    (U O : Set V) (hOU : O ⊆ U) (k : ℕ) (u : Slots U)
    (hu : OrderedWeakJets U k u) :
    OrderedWeakJets O k (fun word => physicalRestriction U O hOU (u word)) := by
  have hPair (f : Lp C 2 ((volume : Measure V).restrict U))
      (v : V → C) (hs : tsupport v ⊆ O) :
      (∫ x, inner ℝ (physicalRestriction U O hOU f x) (v x)
        ∂((volume : Measure V).restrict O)) =
      ∫ x, inner ℝ (f x) (v x) ∂((volume : Measure V).restrict U) := by
    have hSmall : (∫ x in O, inner ℝ (f x) (v x)) =
        ∫ x, inner ℝ (f x) (v x) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz : v x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
      rw [hz,inner_zero_right]
    have hBig : (∫ x in U, inner ℝ (f x) (v x)) =
        ∫ x, inner ℝ (f x) (v x) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hz : v x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hOU (hs h)))
      rw [hz,inner_zero_right]
    calc
      _ = ∫ x in O, inner ℝ (f x) (v x) := by
        apply integral_congr_ae
        filter_upwards [same_physical_restriction_has_the_literal_read U O hOU f]
          with x hx
        rw [hx]
      _ = _ := hSmall.trans hBig.symm
  intro word i hi v hv hc hs
  rw [hPair (u (i::word)) v hs,
    hPair (u word) (fun x => fderiv ℝ v x (EuclideanSpace.single i 1))
      ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hs)]
  exact hu word i hi v hv hc (hs.trans hOU)

/-- Truncating the order keeps all the same actual physical words. -/
theorem same_original_ordered_weak_jets_restrict_in_order
    (O : Set V) (l k : ℕ) (hlk : l ≤ k) (u : Slots O)
    (hu : OrderedWeakJets O k u) : OrderedWeakJets O l u := by
  intro word i hi v hv hc hs
  exact hu word i (hi.trans_le hlk) v hv hc hs

/-- On the original open ordinary patch, a fixed zero word determines every
available ordered weak derivative. This identifies higher forward reads with
the first derivatives in the same completed Pa row. -/
theorem same_original_zero_read_determines_every_available_physical_weak_word
    (O : Set V) (hO : IsOpen O) (hCO : IsCompact (closure O))
    (k : ℕ) (u v : Slots O)
    (hu : OrderedWeakJets O k u) (hv : OrderedWeakJets O k v)
    (hZero : u [] = v []) : ∀ word, word.length ≤ k → u word = v word := by
  exact weak_eq_of_zero_eq hO hCO hu hv hZero

/-- The same actual target forcing minus the literal rough connection product
retains the current weak order. No replacement forcing is introduced. -/
theorem same_original_physical_weak_jets_subtract_at_the_current_order
    (O : Set V) (hCO : IsCompact (closure O)) (k : ℕ)
    (u v : Slots O) (hu : OrderedWeakJets O k u) (hv : OrderedWeakJets O k v) :
    OrderedWeakJets O k (fun word => u word - v word) :=
  weak_sub hCO k hu hv

/-- Finite original coordinate contractions keep the same ordered weak
identities, so the four principal-direction connection terms may be summed. -/
theorem same_finite_sum_of_original_twelve_coordinate_weak_jets
    {ι : Type*} [Fintype ι] (O : Set V) (hCO : IsCompact (closure O)) (k : ℕ)
    (u : ι → Slots O) (hu : ∀ i, OrderedWeakJets O k (u i)) :
    OrderedWeakJets O k (fun word => ∑ i : ι, u i word) := by
  classical
  have hsum (s : Finset ι) : OrderedWeakJets O k (fun word => ∑ i ∈ s, u i word) := by
    induction s using Finset.induction_on with
    | empty =>
      intro word i hi v hv hc hs
      have hpair (w : V → C) :
          (∫ x, inner ℝ ((0 : Lp C 2 ((volume : Measure V).restrict O)) x) (w x)
            ∂((volume : Measure V).restrict O)) = 0 := by
        calc
          _ = ∫ _ : V, (0 : ℝ) ∂((volume : Measure V).restrict O) := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_zero C 2 ((volume : Measure V).restrict O)] with x hx
            rw [hx]
            simp only [Pi.zero_apply,inner_zero_left]
          _ = 0 := by simp
      simp only [Finset.sum_empty]
      rw [hpair,hpair]
      simp
    | @insert i s hi ih =>
      have hAdd : OrderedWeakJets O k (fun word => u i word + ∑ j ∈ s, u j word) :=
        weak_add hCO k (a := u i) (b := fun word => ∑ j ∈ s, u j word) (hu i) ih
      simpa only [Finset.sum_insert hi] using hAdd
  simpa using hsum Finset.univ

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
