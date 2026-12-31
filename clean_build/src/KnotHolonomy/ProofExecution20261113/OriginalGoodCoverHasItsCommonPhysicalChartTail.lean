import KnotHolonomy.ProofExecution20261113.OriginalSelectedBubbleRescaleControlsItsEveryCompactWindow

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalGoodCoverHasItsCommonPhysicalChartTail

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)

def ExpectedActualNestedAffineChartKeepsItsOwnEnergy : Prop :=
  ∀ (y c : E4) (s a : ℝ) (e : E4 → ℝ),
    let base := fun x : E4 => y + s • x
    let chart := fun x : E4 => c + a • x
    let physical := fun x : E4 => base c + (s * a) • x
    let baseEnergy := fun x => s^4 * e (base x)
    let stageEnergy := fun x => (s * a)^4 * e (physical x)
    0 < s → 0 < a → Integrable e (volume : Measure E4) →
    (∀ x, physical x = base (chart x) ∧ stageEnergy x = a^4 * baseEnergy (chart x)) ∧
    Integrable stageEnergy (volume : Measure E4) ∧
    (∀ t : ℝ, chart '' Metric.closedBall (0 : E4) t = Metric.closedBall c (a * t)) ∧
    (∀ (Q : Set E4), MeasurableSet Q →
      (∫ x in Q, stageEnergy x) = (∫ x in chart '' Q, baseEnergy x) ∧
      (∫ x in Q, stageEnergy x) = (∫ x in physical '' Q, e x))

def ExpectedActualFiniteGoodCoverHasItsOnePhysicalChartTail : Prop :=
  ∀ (x₀ : E4) (U K : Set E4) (R α ε : ℝ) (Y : ℕ → E4) (s ρ : ℕ → ℝ)
    (e : ℕ → E4 → ℝ) (ι : ℕ → ℕ) (radius : E4 → ℝ),
    let base := fun n (x : E4) => Y n + s n • x
    let baseEnergy := fun n x => (s n)^4 * e (ι n) (base n x)
    let observed := fun n => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x))
    let T := fun c (x : E4) => c + radius c • x
    let t := fun n c => s n * radius c
    let Z := fun n c => base n c
    let ψ := fun n c (x : E4) => Z n c + t n c • x
    let eChart := fun n c x => (t n c)^4 * e (ι n) (ψ n c x)
    IsOpen U → x₀ ∈ U → 0 < R → 0 < α → 0 < ε → α < ε^2 →
    Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) →
    (∀ n, 0 < s n ∧ s n ≤ 8 * ρ n) →
    (∀ n, Integrable (e n) (volume : Measure E4)) → (∀ n x, 0 ≤ e n x) →
    (∀ n w, w ∈ Metric.closedBall x₀ R → ∀ h ≤ ρ n,
      observed (ι n) (Metric.closedBall w h) ≤ ENNReal.ofReal α) →
    IsCompact K → (∀ c ∈ K, 0 < radius c ∧ radius c ≤ 1 / 8) →
    ∃ (centers : Finset E4) (N : ℕ),
      let tail := fun n : ℕ => n + N
      (centers : Set E4) ⊆ K ∧ K ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) ∧
      StrictMono tail ∧ (∀ n, (∫ x in K, baseEnergy (tail n) x) ≤ (centers.card : ℝ) * α) ∧
      ∀ c ∈ centers,
        0 < radius c ∧ radius c ≤ 1 / 8 ∧
        Tendsto (fun n => Z (tail n) c) atTop (𝓝 x₀) ∧
        Tendsto (fun n => t (tail n) c) atTop (𝓝 0) ∧
        ∀ n,
          0 < t (tail n) c ∧ t (tail n) c ≤ 1 ∧
          ψ (tail n) c '' Metric.closedBall (0 : E4) 1 ⊆ U ∩ Metric.closedBall x₀ R ∧
          (∀ x, ψ (tail n) c x = base (tail n) (T c x)) ∧
          Integrable (eChart (tail n) c) (volume : Measure E4) ∧
          (∀ (Q : Set E4), MeasurableSet Q →
            (∫ x in Q, eChart (tail n) c x) = (∫ x in T c '' Q, baseEnergy (tail n) x) ∧
            (∫ x in Q, eChart (tail n) c x) = (∫ x in ψ (tail n) c '' Q, e (ι (tail n)) x)) ∧
          (∫ x in Metric.closedBall (0 : E4) 1, eChart (tail n) c x) ≤ α ∧
          (∫ x in Metric.ball (0 : E4) 1, eChart (tail n) c x) < ε^2


set_option Elab.async false

open OriginalPositivePlateauFitsTheActualInnerGoodBall
  (the_actual_affine_quartic_mass_uses_its_own_image)
open OriginalSelectedBubbleRescaleControlsItsEveryCompactWindow
  (the_same_actual_selected_rescale_has_its_finite_good_ball_windows)
open private affineHomeomorph from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass
open private affine_image_closedBall from
  KnotHolonomy.ProofExecution20261113.OriginalAxisRecenteringRetainsItsActualMovingPlateau

theorem the_actual_nested_affine_chart_keeps_its_own_energy :
    ExpectedActualNestedAffineChartKeepsItsOwnEnergy := by
  intro y c s a e base chart physical baseEnergy stageEnergy hs ha he
  have hPhysical (x : E4) : physical x = base (chart x) := by
    change (y + s • c) + (s * a) • x = y + s • (c + a • x)
    rw [smul_add, smul_smul, add_assoc]
  have hFactor (x : E4) : stageEnergy x = a^4 * baseEnergy (chart x) := by
    change (s * a)^4 * e (physical x) = a^4 * (s^4 * e (base (chart x)))
    rw [hPhysical x, mul_pow]
    ring
  have hEnergy : stageEnergy = fun x => a^4 * baseEnergy (chart x) := funext hFactor
  obtain ⟨hBaseIntegrable, hBaseMass⟩ :=
    the_actual_affine_quartic_mass_uses_its_own_image e y s hs he
  obtain ⟨hStageIntegrable, hChartMass⟩ :=
    the_actual_affine_quartic_mass_uses_its_own_image baseEnergy c a ha hBaseIntegrable
  refine ⟨fun x => ⟨hPhysical x, hFactor x⟩, ?_, ?_, ?_⟩
  · rw [hEnergy]
    exact hStageIntegrable
  · intro t
    have hImage := affine_image_closedBall c (0 : E4) a t ha
    change chart '' Metric.closedBall (0 : E4) t = Metric.closedBall (c + a • (0 : E4)) (a * t)
      at hImage
    simpa only [smul_zero, add_zero] using hImage
  · intro Q hQ
    have hChartMeasurable : MeasurableSet (chart '' Q) :=
      (affineHomeomorph c a ha.ne').measurableEmbedding.measurableSet_image.mpr hQ
    have hChartRead : (∫ x in Q, stageEnergy x) = (∫ x in chart '' Q, baseEnergy x) := by
      rw [hEnergy]
      exact hChartMass Q hQ
    refine ⟨hChartRead, hChartRead.trans ?_⟩
    have hImage : physical '' Q = base '' (chart '' Q) := by
      rw [Set.image_image]
      exact congrArg (fun f : E4 → E4 => f '' Q) (funext hPhysical)
    rw [hImage]
    exact hBaseMass (chart '' Q) hChartMeasurable

theorem the_same_actual_finite_good_cover_has_its_one_physical_chart_tail :
    ExpectedActualFiniteGoodCoverHasItsOnePhysicalChartTail := by
  intro x₀ U K R α ε Y s ρ e ι radius base baseEnergy observed T t Z ψ eChart
    hU hx₀ hR hα _ hThreshold hY hs hScale he hNonneg hSmall hK hRadius
  obtain ⟨centers, hCenters, hRadii, hCover, hGood, hCompactMass⟩ :=
    the_same_actual_selected_rescale_has_its_finite_good_ball_windows x₀ U R α Y s ρ e ι
      hU hx₀ hR hα hY hs hScale he hNonneg hSmall K radius hK hRadius
  have hSmallScale : ∀ᶠ n in atTop, s n < 1 := hs.eventually_lt_const zero_lt_one
  obtain ⟨N, hTail⟩ := eventually_atTop.1 (hGood.and (hCompactMass.and hSmallScale))
  refine ⟨centers, N, ?_⟩
  intro tail
  have hTailIndex (n : ℕ) : N ≤ tail n := by
    change N ≤ n + N
    omega
  have hTailStrict : StrictMono tail := by
    intro i j hij
    exact Nat.add_lt_add_right hij N
  have hTailAtTop : Tendsto tail atTop atTop := tendsto_add_atTop_nat N
  have hTailScale : Tendsto (fun n => s (tail n)) atTop (𝓝 0) := hs.comp hTailAtTop
  have hTailCenter : Tendsto (fun n => Y (tail n)) atTop (𝓝 x₀) := hY.comp hTailAtTop
  refine ⟨hCenters, hCover, hTailStrict, fun n => (hTail (tail n) (hTailIndex n)).2.1, ?_⟩
  intro c hc
  obtain ⟨ha, haLe⟩ := hRadii c hc
  have hConstCenter : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  have hConstRadius : Tendsto (fun _ : ℕ => radius c) atTop (𝓝 (radius c)) :=
    tendsto_const_nhds
  have hZ : Tendsto (fun n => Z (tail n) c) atTop (𝓝 x₀) := by
    simpa only [Z, base, zero_smul, add_zero] using
      hTailCenter.add (hTailScale.smul hConstCenter)
  have ht : Tendsto (fun n => t (tail n) c) atTop (𝓝 0) := by
    simpa only [t, zero_mul] using hTailScale.mul hConstRadius
  refine ⟨ha, haLe, hZ, ht, ?_⟩
  intro n
  have htPos : 0 < t (tail n) c := mul_pos (hScale (tail n)).1 ha
  have htLe : t (tail n) c ≤ 1 := by
    have hsLe := (hTail (tail n) (hTailIndex n)).2.2.le
    have haOne : radius c ≤ 1 := haLe.trans (by norm_num)
    calc
      t (tail n) c = s (tail n) * radius c := rfl
      _ ≤ 1 * 1 := mul_le_mul hsLe haOne ha.le zero_le_one
      _ = 1 := one_mul _
  obtain ⟨hPoint, hIntegrable, hBall, hMass⟩ :=
    the_actual_nested_affine_chart_keeps_its_own_energy (Y (tail n)) c (s (tail n))
      (radius c) (e (ι (tail n))) (hScale (tail n)).1 ha (he (ι (tail n)))
  have hChartBall : T c '' Metric.closedBall (0 : E4) 1 = Metric.closedBall c (radius c) := by
    simpa only [T, mul_one] using hBall 1
  have hPhysicalBall :
      ψ (tail n) c '' Metric.closedBall (0 : E4) 1 =
        base (tail n) '' Metric.closedBall c (radius c) := by
    rw [← hChartBall, Set.image_image]
    exact congrArg (fun f : E4 → E4 => f '' Metric.closedBall (0 : E4) 1)
      (funext fun x => (hPoint x).1)
  obtain ⟨hProtected, hClosedMass⟩ := (hTail (tail n) (hTailIndex n)).1 c hc
  have hContain : ψ (tail n) c '' Metric.closedBall (0 : E4) 1 ⊆
      U ∩ Metric.closedBall x₀ R := hPhysicalBall.trans_subset hProtected
  have hClosed : (∫ x in Metric.closedBall (0 : E4) 1, eChart (tail n) c x) ≤ α := by
    have hRead : (∫ x in Metric.closedBall (0 : E4) 1, eChart (tail n) c x) =
        (∫ x in T c '' Metric.closedBall (0 : E4) 1, baseEnergy (tail n) x) :=
      (hMass _ measurableSet_closedBall).1
    rw [hRead, hChartBall]
    exact hClosedMass
  have hChartNonneg (x : E4) : 0 ≤ eChart (tail n) c x :=
    mul_nonneg (pow_nonneg htPos.le 4) (hNonneg (ι (tail n)) (ψ (tail n) c x))
  have hOpen : (∫ x in Metric.ball (0 : E4) 1, eChart (tail n) c x) < ε^2 :=
    (setIntegral_mono_set hIntegrable.integrableOn (Eventually.of_forall hChartNonneg)
      (Eventually.of_forall Metric.ball_subset_closedBall)).trans_lt (hClosed.trans_lt hThreshold)
  exact ⟨htPos, htLe, hContain, fun x => (hPoint x).1, hIntegrable, hMass, hClosed, hOpen⟩

end KnotHolonomy.ProofExecution20261113.OriginalGoodCoverHasItsCommonPhysicalChartTail
