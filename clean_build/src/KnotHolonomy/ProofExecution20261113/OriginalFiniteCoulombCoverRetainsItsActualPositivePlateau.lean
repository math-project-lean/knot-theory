import KnotHolonomy.ProofExecution20261113.OriginalGoodCoverHasItsCommonPhysicalChartTail

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 11000000

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombCoverRetainsItsActualPositivePlateau

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball μ)

def ExpectedActualFiniteCoulombCoverRetainsItsPositiveGaugeCore : Prop :=
  ∀ (centers : Finset E4) (radius : E4 → ℝ) (Y : ℕ → E4) (s : ℕ → ℝ)
    (e : ℕ → E4 → ℝ) (ι : ℕ → ℕ) (f : ℕ → E4 → E4 → ℝ) (α : ℝ),
    let P := Metric.closedBall (0 : E4) 1
    let C := Metric.closedBall (0 : E4) (1 / 8)
    let base := fun n (x : E4) => Y n + s n • x
    let g := fun n x => (s n)^4 * e (ι n) (base n x)
    let T := fun c (x : E4) => c + radius c • x
    let ψ := fun n c (x : E4) => base n c + (s n * radius c) • x
    let eChart := fun n c x => (s n * radius c)^4 * e (ι n) (ψ n c x)
    let small := fun c => C ∩ T c ⁻¹' P
    0 < α → (∀ n, 0 < s n) → (∀ n, Integrable (e n) (volume : Measure E4)) →
    (∀ n x, 0 ≤ e n x) →
    (∀ n, (∫ x in Metric.closedBall (Y n) (s n), e (ι n) x) = α) →
    P ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) →
    (∀ c ∈ centers, 0 < radius c) →
    (∀ᶠ n in atTop, ∀ c ∈ centers,
      (∫ x in Metric.closedBall c (radius c / 8), g n x) ≤ α) →
    (∀ n c, c ∈ centers → f n c =ᵐ[μ] eChart n c) →
    ∃ (c : E4) (t : ℕ → ℕ) (β : ℝ),
      c ∈ centers ∧ StrictMono t ∧
      0 < α / (centers.card : ℝ) ∧ α / (centers.card : ℝ) ≤ β ∧ β ≤ α ∧
      MeasurableSet (small c) ∧ small c ⊆ Ball ∧
      (∀ n, ψ (t n) c '' small c =
        Metric.closedBall (Y (t n)) (s (t n)) ∩
          Metric.closedBall (base (t n) c) (s (t n) * radius c / 8)) ∧
      (∀ n, (∫ x in small c, f (t n) c x) =
        (∫ x in ψ (t n) c '' small c, e (ι (t n)) x)) ∧
      (∀ n, α / (centers.card : ℝ) ≤ (∫ x in small c, f (t n) c x)) ∧
      (∀ n, (∫ x in C, f (t n) c x) =
        (∫ x in ψ (t n) c '' C, e (ι (t n)) x)) ∧
      Tendsto (fun n => ∫ x in C, f (t n) c x) atTop (𝓝 β)

set_option Elab.async false

open OriginalGoodCoverHasItsCommonPhysicalChartTail
  (the_actual_nested_affine_chart_keeps_its_own_energy)
open OriginalSmallAxisChartsDetectTheirActualPlateauMass
  (the_same_actual_finite_small_core_cover_detects_its_positive_plateau)
open OriginalPositivePlateauFitsTheActualInnerGoodBall
  (the_actual_affine_quartic_mass_uses_its_own_image)
open private affineHomeomorph from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass
open private affine_image_closedBall from
  KnotHolonomy.ProofExecution20261113.OriginalAxisRecenteringRetainsItsActualMovingPlateau

theorem the_same_actual_finite_coulomb_cover_retains_its_positive_gauge_core :
    ExpectedActualFiniteCoulombCoverRetainsItsPositiveGaugeCore := by
  intro centers radius Y s e ι f α P C base g T ψ eChart small
    hα hs he hNonneg hPlateau hCover hRadius hUpper hGauge
  have hBaseMass (n : ℕ) :=
    the_actual_affine_quartic_mass_uses_its_own_image (e (ι n)) (Y n) (s n) (hs n) (he (ι n))
  have hBaseOne (n : ℕ) : base n '' P = Metric.closedBall (Y n) (s n) := by
    have hImage := affine_image_closedBall (Y n) (0 : E4) (s n) 1 (hs n)
    simpa only [P, base, smul_zero, add_zero, mul_one] using hImage
  have hRescaledPlateau (n : ℕ) : (∫ x in P, g n x) = α := by
    calc
      (∫ x in P, g n x) = ∫ x in base n '' P, e (ι n) x :=
        (hBaseMass n).2 P measurableSet_closedBall
      _ = α := by rw [hBaseOne n, hPlateau n]
  have hClosedCover : P ⊆ ⋃ c ∈ centers, Metric.closedBall c (radius c / 8) := by
    intro x hx
    obtain ⟨c, hc⟩ := Set.mem_iUnion.1 (hCover hx)
    obtain ⟨hCenter, hxBall⟩ := Set.mem_iUnion.1 hc
    exact Set.mem_iUnion.2 ⟨c, Set.mem_iUnion.2 ⟨hCenter, Metric.ball_subset_closedBall hxBall⟩⟩
  obtain ⟨c, t, β, hc, ht, hPositive, hβLower, hβUpper, hLower, hLimit⟩ :=
    the_same_actual_finite_small_core_cover_detects_its_positive_plateau
      P centers radius (fun _ => P) g α hα (fun _ => ⟨measurableSet_closedBall, Subset.rfl⟩)
      (fun n => (hBaseMass n).1)
      (fun n x => mul_nonneg (pow_nonneg (hs n).le 4) (hNonneg (ι n) (base n x)))
      hRescaledPlateau hClosedCover hUpper
  have ha : 0 < radius c := hRadius c hc
  have hCMeas : MeasurableSet C := measurableSet_closedBall
  have hCInside : C ⊆ Ball := Metric.closedBall_subset_ball (by norm_num)
  have hSmallInside : small c ⊆ Ball := Set.inter_subset_left.trans hCInside
  have hSmallMeas : MeasurableSet (small c) := by
    have hT : Continuous (T c) := (affineHomeomorph c (radius c) ha.ne').continuous
    exact hCMeas.inter (measurableSet_closedBall.preimage hT.measurable)
  have hNested (n : ℕ) :=
    the_actual_nested_affine_chart_keeps_its_own_energy (Y n) c (s n) (radius c) (e (ι n))
      (hs n) ha (he (ι n))
  have hChartCore : T c '' C = Metric.closedBall c (radius c / 8) := by
    simpa only [T, C, div_eq_mul_inv, one_mul] using (hNested 0).2.2.1 (1 / 8)
  have hChartSmall : T c '' small c = P ∩ Metric.closedBall c (radius c / 8) := by
    change T c '' (C ∩ T c ⁻¹' P) = _
    rw [Set.image_inter_preimage, hChartCore, Set.inter_comm]
  have hPhysicalSmall (n : ℕ) : ψ n c '' small c =
      Metric.closedBall (Y n) (s n) ∩ Metric.closedBall (base n c) (s n * radius c / 8) := by
    have hCompose : ψ n c = base n ∘ T c := funext fun x => ((hNested n).1 x).1
    have hInjective : Function.Injective (base n) := (affineHomeomorph (Y n) (s n) (hs n).ne').injective
    have hPhysicalCore : base n '' Metric.closedBall c (radius c / 8) =
        Metric.closedBall (base n c) (s n * radius c / 8) := by
      have hImage := affine_image_closedBall (Y n) c (s n) (radius c / 8) (hs n)
      simpa only [base, div_eq_mul_inv, mul_assoc] using hImage
    calc
      ψ n c '' small c = base n '' (T c '' small c) := by
        rw [Set.image_image]
        exact congrArg (fun map : E4 → E4 => map '' small c) hCompose
      _ = _ := by rw [hChartSmall, Set.image_inter hInjective, hBaseOne n, hPhysicalCore]
  have hGaugeMass (n : ℕ) (Q : Set E4) (hQ : Q ⊆ Ball) :
      (∫ x in Q, f n c x) = ∫ x in Q, eChart n c x :=
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hQ (hGauge n c hc))
  have hFullCore (n : ℕ) :
      (∫ x in C, f (t n) c x) = ∫ x in Metric.closedBall c (radius c / 8), g (t n) x := by
    calc
      (∫ x in C, f (t n) c x) = ∫ x in C, eChart (t n) c x :=
        hGaugeMass (t n) C hCInside
      _ = ∫ x in T c '' C, g (t n) x := ((hNested (t n)).2.2.2 C hCMeas).1
      _ = _ := by rw [hChartCore]
  refine ⟨c, t, β, hc, ht, hPositive, hβLower, hβUpper, hSmallMeas, hSmallInside,
    fun n => hPhysicalSmall (t n), ?_, ?_, ?_, ?_⟩
  · intro n
    exact (hGaugeMass (t n) (small c) hSmallInside).trans
      (((hNested (t n)).2.2.2 (small c) hSmallMeas).2)
  · intro n
    calc
      α / (centers.card : ℝ) ≤ ∫ x in P ∩ Metric.closedBall c (radius c / 8), g (t n) x :=
        hLower n
      _ = ∫ x in T c '' small c, g (t n) x := by rw [hChartSmall]
      _ = ∫ x in small c, eChart (t n) c x := ((hNested (t n)).2.2.2 (small c) hSmallMeas).1.symm
      _ = ∫ x in small c, f (t n) c x := (hGaugeMass (t n) (small c) hSmallInside).symm
  · intro n
    exact (hGaugeMass (t n) C hCInside).trans (((hNested (t n)).2.2.2 C hCMeas).2)
  · simpa only [hFullCore] using hLimit

end KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombCoverRetainsItsActualPositivePlateau
