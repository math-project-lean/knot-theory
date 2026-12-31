import KnotHolonomy.ProofExecution20261113.OriginalAxisRecenteringRetainsItsActualMovingPlateau

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 7000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallAxisChartsDetectTheirActualPlateauMass

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball ClosedBall)

def ExpectedActualSmallFullChartsHaveAFiniteProtectedCoreCover : Prop :=
  ∀ (K : Set E4) (radius : E4 → ℝ) (cap : ℝ),
    IsCompact K → (∀ c ∈ K, 0 < radius c ∧ radius c ≤ cap) →
    ∃ centers : Finset E4, (centers : Set E4) ⊆ K ∧
      (∀ c ∈ centers, 0 < radius c ∧ radius c ≤ cap) ∧
      K ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8)

def ExpectedActualSmallAxisChartKeepsItsPhysicalScaleAndEnergy : Prop :=
  ∀ (K : Set E4) (center : ℕ → E4) (s : ℕ → ℝ) (e : ℕ → E4 → ℝ)
    (cap α : ℝ),
    let ψ := fun n (x : E4) => center n + s n • x
    let eAxis := fun n x => (s n)^4 * e n (ψ n x)
    IsCompact K → (∀ n, 0 < s n) → (∀ n, Integrable (e n) (volume : Measure E4)) →
    (∀ n x, 0 ≤ e n x) →
    (∀ᶠ n in atTop, ∀ c ∈ K, ∀ r ≤ cap,
      (∫ x in Metric.closedBall c r, eAxis n x) ≤ α) →
    ∀ᶠ n in atTop, ∀ c ∈ K, ∀ r : ℝ, 0 < r → r ≤ cap →
      let localMap := fun x : E4 => c + r • x
      let ψLocal := fun x : E4 => (center n + s n • c) + (s n * r) • x
      let eLocal := fun x => (s n * r)^4 * e n (ψLocal x)
      (∀ x, ψ n (localMap x) = ψLocal x ∧
        r^4 * eAxis n (localMap x) = eLocal x) ∧
      Integrable eLocal (volume : Measure E4) ∧
      (∀ R : Set E4, MeasurableSet R →
        (∫ x in R, eLocal x) = (∫ x in localMap '' R, eAxis n x) ∧
        (∫ x in R, eLocal x) = (∫ x in ψLocal '' R, e n x)) ∧
      localMap '' ClosedBall = Metric.closedBall c r ∧
      localMap '' Metric.closedBall (0 : E4) (1 / 8) = Metric.closedBall c (r / 8) ∧
      (∫ x in Ball, eLocal x) ≤ α

def ExpectedActualFiniteSmallCoreCoverDetectsTheSamePositivePlateau : Prop :=
  ∀ (K : Set E4) (centers : Finset E4) (radius : E4 → ℝ)
    (P : ℕ → Set E4) (eAxis : ℕ → E4 → ℝ) (α : ℝ),
    let core := fun c => Metric.closedBall c (radius c / 8)
    0 < α → (∀ n, MeasurableSet (P n) ∧ P n ⊆ K) →
    (∀ n, Integrable (eAxis n) (volume : Measure E4)) →
    (∀ n x, 0 ≤ eAxis n x) → (∀ n, (∫ x in P n, eAxis n x) = α) →
    K ⊆ ⋃ c ∈ centers, core c →
    (∀ᶠ n in atTop, ∀ c ∈ centers, (∫ x in core c, eAxis n x) ≤ α) →
    ∃ (c : E4) (t : ℕ → ℕ) (β : ℝ),
      c ∈ centers ∧ StrictMono t ∧ 0 < α / (centers.card : ℝ) ∧
      α / (centers.card : ℝ) ≤ β ∧ β ≤ α ∧
      (∀ n, α / (centers.card : ℝ) ≤ (∫ x in P (t n) ∩ core c, eAxis (t n) x)) ∧
      Tendsto (fun n => ∫ x in core c, eAxis (t n) x) atTop (𝓝 β)


set_option Elab.async false

open OriginalPositivePlateauFitsTheActualInnerGoodBall
  (the_actual_affine_quartic_mass_uses_its_own_image)
open OriginalAxisRecenteringRetainsItsActualMovingPlateau
  (the_actual_affine_moving_plateau_ball_maps_to_its_original_ball)

theorem the_actual_small_full_charts_have_a_finite_protected_core_cover :
    ExpectedActualSmallFullChartsHaveAFiniteProtectedCoreCover := by
  classical
  intro K radius cap hK hRadius
  have hCover : K ⊆ ⋃ c ∈ K, Metric.ball c (radius c / 8) := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2
      ⟨hx, Metric.mem_ball_self (div_pos (hRadius x hx).1 (by norm_num))⟩⟩
  obtain ⟨C, hCK, hCFinite, hCCover⟩ :=
    hK.elim_finite_subcover_image (fun c hc => Metric.isOpen_ball) hCover
  refine ⟨hCFinite.toFinset, ?_, ?_, ?_⟩
  · simpa only [Set.Finite.coe_toFinset] using hCK
  · intro c hc
    exact hRadius c (hCK (hCFinite.mem_toFinset.1 hc))
  · simpa only [Set.Finite.mem_toFinset] using hCCover

private theorem affine_image_centered_closedBall (c : E4) (r R : ℝ) (hr : 0 < r) :
    (fun x : E4 => c + r • x) '' Metric.closedBall (0 : E4) R =
      Metric.closedBall c (r * R) := by
  have hImage := the_actual_affine_moving_plateau_ball_maps_to_its_original_ball
    c c (r * R) r hr
  change (fun x : E4 => c + r • x) '' Metric.closedBall (r⁻¹ • (c - c)) (r * R / r) =
    Metric.closedBall c (r * R) at hImage
  have hRadius : r * R / r = R := (div_eq_iff hr.ne').2 (mul_comm r R)
  simpa only [sub_self, smul_zero, hRadius] using hImage

theorem the_actual_small_axis_chart_keeps_its_physical_scale_and_energy :
    ExpectedActualSmallAxisChartKeepsItsPhysicalScaleAndEnergy := by
  intro K center s e cap α ψ eAxis _hK hs he hNonneg hBound
  filter_upwards [hBound] with n hn
  intro c hc r hr hrc localMap ψLocal eLocal
  have hCompose (x : E4) : ψ n (localMap x) = ψLocal x := by
    change center n + s n • (c + r • x) = (center n + s n • c) + (s n * r) • x
    rw [smul_add, smul_smul, add_assoc]
  have hDensity (x : E4) : r^4 * eAxis n (localMap x) = eLocal x := by
    change r^4 * ((s n)^4 * e n (ψ n (localMap x))) = (s n * r)^4 * e n (ψLocal x)
    rw [hCompose x, mul_pow]
    ring
  have hAxis := the_actual_affine_quartic_mass_uses_its_own_image
    (e n) (center n) (s n) (hs n) (he n)
  have hLocal := the_actual_affine_quartic_mass_uses_its_own_image
    (eAxis n) c r hr hAxis.1
  have hPhysical := the_actual_affine_quartic_mass_uses_its_own_image
    (e n) (center n + s n • c) (s n * r) (mul_pos (hs n) hr) (he n)
  have hLocalMass (R : Set E4) (hR : MeasurableSet R) :
      (∫ x in R, eLocal x) = ∫ x in localMap '' R, eAxis n x := by
    have hMass := hLocal.2 R hR
    change (∫ x in R, r^4 * eAxis n (localMap x)) =
      ∫ x in localMap '' R, eAxis n x at hMass
    simpa only [hDensity] using hMass
  have hFullImage : localMap '' ClosedBall = Metric.closedBall c r := by
    simpa only [mul_one] using affine_image_centered_closedBall c r 1 hr
  have hCoreImage : localMap '' Metric.closedBall (0 : E4) (1 / 8) =
      Metric.closedBall c (r / 8) := by
    simpa only [div_eq_mul_inv, one_mul] using affine_image_centered_closedBall c r (1 / 8) hr
  refine ⟨fun x => ⟨hCompose x, hDensity x⟩, hPhysical.1,
    fun R hR => ⟨hLocalMass R hR, hPhysical.2 R hR⟩, hFullImage, hCoreImage, ?_⟩
  calc
    (∫ x in Ball, eLocal x) = (∫ x in localMap '' Ball, eAxis n x) :=
      hLocalMass Ball Metric.isOpen_ball.measurableSet
    _ ≤ (∫ x in Metric.closedBall c r, eAxis n x) := by
      apply setIntegral_mono_set hAxis.1.integrableOn
      · exact Eventually.of_forall fun x => mul_nonneg (pow_nonneg (hs n).le 4) (hNonneg n (ψ n x))
      · rw [← hFullImage]
        exact Eventually.of_forall (Set.image_mono Metric.ball_subset_closedBall)
    _ ≤ α := hn c hc r hrc

private theorem setIntegral_finset_biUnion_le_sum (f : E4 → ℝ)
    (hf : Integrable f (volume : Measure E4)) (hNonneg : ∀ x, 0 ≤ f x)
    (S : E4 → Set E4) (hS : ∀ c, MeasurableSet (S c)) (C : Finset E4) :
    (∫ x in ⋃ c ∈ C, S c, f x) ≤ ∑ c ∈ C, ∫ x in S c, f x := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | @insert c C hc hInd =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hc]
    let U := ⋃ j ∈ C, S j
    have hU : MeasurableSet U := MeasurableSet.biUnion C.countable_toSet fun j _ => hS j
    have hSplit : (S c \ U) ∪ U = S c ∪ U := by
      ext x
      simp only [Set.mem_union, Set.mem_sdiff]
      tauto
    have hDeleteLe : (∫ x in S c \ U, f x) ≤ ∫ x in S c, f x :=
      setIntegral_mono_set hf.integrableOn (Eventually.of_forall hNonneg)
        (Eventually.of_forall Set.sdiff_subset)
    calc
      (∫ x in S c ∪ U, f x) = (∫ x in S c \ U, f x) + ∫ x in U, f x := by
        rw [← hSplit]
        exact setIntegral_union Set.disjoint_sdiff_left hU hf.integrableOn hf.integrableOn
      _ ≤ (∫ x in S c, f x) + ∑ j ∈ C, ∫ x in S j, f x := add_le_add hDeleteLe hInd

theorem the_same_actual_finite_small_core_cover_detects_its_positive_plateau :
    ExpectedActualFiniteSmallCoreCoverDetectsTheSamePositivePlateau := by
  classical
  intro K centers radius P eAxis α core hα hP he hNonneg hPlateau hCover hUpper
  let overlap := fun n c => P n ∩ core c
  have hPlateauLe (n : ℕ) : α ≤ ∑ c ∈ centers, ∫ x in overlap n c, eAxis n x := by
    have hPCover : P n ⊆ ⋃ c ∈ centers, overlap n c := by
      intro x hx
      obtain ⟨c, hc⟩ := Set.mem_iUnion.1 (hCover ((hP n).2 hx))
      obtain ⟨hcC, hcCore⟩ := Set.mem_iUnion.1 hc
      exact Set.mem_iUnion.2 ⟨c, Set.mem_iUnion.2 ⟨hcC, hx, hcCore⟩⟩
    calc
      α = (∫ x in P n, eAxis n x) := (hPlateau n).symm
      _ ≤ (∫ x in ⋃ c ∈ centers, overlap n c, eAxis n x) :=
        setIntegral_mono_set (he n).integrableOn (Eventually.of_forall (hNonneg n))
          (Eventually.of_forall hPCover)
      _ ≤ ∑ c ∈ centers, ∫ x in overlap n c, eAxis n x :=
        setIntegral_finset_biUnion_le_sum (eAxis n) (he n) (hNonneg n) (overlap n)
          (fun _ => (hP n).1.inter Metric.isClosed_closedBall.measurableSet) centers
  have hCenters : centers.Nonempty := by
    by_contra hEmpty
    have hZero := hPlateauLe 0
    rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty, Finset.sum_empty] at hZero
    exact (not_le_of_gt hα) hZero
  have hCard : 0 < (centers.card : ℝ) := by exact_mod_cast hCenters.card_pos
  let lower := α / (centers.card : ℝ)
  have hLower : 0 < lower := div_pos hα hCard
  have hPick (n : ℕ) : ∃ c ∈ centers, lower ≤ ∫ x in overlap n c, eAxis n x := by
    by_contra! hSmall
    have hStrict : (∑ c ∈ centers, ∫ x in overlap n c, eAxis n x) <
        ∑ _c ∈ centers, lower := Finset.sum_lt_sum_of_nonempty hCenters hSmall
    have hTotal : (∑ _c ∈ centers, lower) = α := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hCard.ne'
    exact (not_lt_of_ge (hPlateauLe n)) (hStrict.trans_eq hTotal)
  have hFrequently : ∃ᶠ n in (atTop : Filter ℕ),
      ∃ c ∈ centers, lower ≤ ∫ x in overlap n c, eAxis n x :=
    (Eventually.of_forall hPick).frequently
  obtain ⟨c, hc, hOften⟩ := centers.finite_toSet.frequently_exists.mp hFrequently
  obtain ⟨t₀, ht₀, hBoth⟩ := extraction_of_frequently_atTop (hOften.and_eventually hUpper)
  let coreMass := fun n => ∫ x in core c, eAxis (t₀ n) x
  have hRange (n : ℕ) : coreMass n ∈ Set.Icc lower α := by
    refine ⟨(hBoth n).1.trans ?_, (hBoth n).2 c hc⟩
    exact setIntegral_mono_set (he (t₀ n)).integrableOn
      (Eventually.of_forall (hNonneg (t₀ n))) (Eventually.of_forall Set.inter_subset_right)
  obtain ⟨β, hβ, k, hk, hLim⟩ := isCompact_Icc.tendsto_subseq hRange
  exact ⟨c, t₀ ∘ k, β, hc, ht₀.comp hk, hLower, hβ.1, hβ.2,
    fun n => (hBoth (k n)).1, hLim⟩

end KnotHolonomy.ProofExecution20261113.OriginalSmallAxisChartsDetectTheirActualPlateauMass
