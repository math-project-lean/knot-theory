import KnotHolonomy.ProofExecution20261113.OriginalGoodCoverHasItsCommonPhysicalChartTail
import KnotHolonomy.ProofExecution20261113.OriginalGoodCoulombWindowsAdvanceOnTheirActualTail

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSeparatorGoodCoverHasItsActualSynchronizedCoulombStages

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate
  (E4 V MetricField Ball ClosedBall Sphere μ σ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues
  (BoundaryTrace metricDelta traceNormal)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd matrixRead curvatureRow)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge
  (integerDeck integerLift integerRotationEntry)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (positiveProjectedPair nativePairRead)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)

open OriginalGoodCoverHasItsCommonPhysicalChartTail
  (the_actual_nested_affine_chart_keeps_its_own_energy)
open OriginalPositivePlateauFitsTheActualInnerGoodBall
  (the_actual_affine_quartic_mass_uses_its_own_image)
open OriginalGoodCoulombWindowsAdvanceOnTheirActualTail
  (the_same_actual_good_physical_deck_windows_use_their_true_shift)
open OriginalMovingConcentrationUsesItsActualDeckOrbit
  (the_actual_order_one_deck_and_lift_are_trivial)
open private order_one_adjoint from
  KnotHolonomy.ProofExecution20261113.OriginalObservedOrdinaryPlateauHasItsActualCoulombStages
open private affine_image_closedBall from
  KnotHolonomy.ProofExecution20261113.OriginalAxisRecenteringRetainsItsActualMovingPlateau
open private setIntegral_finset_biUnion_le_sum from
  KnotHolonomy.ProofExecution20261113.OriginalSmallAxisChartsDetectTheirActualPlateauMass

private theorem d194_same_selected_chart_quartic
    (Y c : E4) (s a α : ℝ) (e : E4 → ℝ)
    (hs : 0 < s) (ha : 0 < a) (he : Integrable e (volume : Measure E4))
    (hePos : ∀ x, 0 ≤ e x)
    (hBound : ((volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e x)))
      (Metric.closedBall (Y + s • c) (s * a)) < ENNReal.ofReal α) :
    let base := fun x : E4 => Y + s • x
    let physical := fun x : E4 => base c + (s * a) • x
    let baseEnergy := fun x => s^4 * e (base x)
    let chartEnergy := fun x => (s * a)^4 * e (physical x)
    Integrable chartEnergy (volume : Measure E4) ∧
      (∀ B : Set E4, MeasurableSet B →
        (∫ x in B, chartEnergy x) = (∫ x in physical '' B, e x)) ∧
      (∫ x in Ball, chartEnergy x) < α ∧
      (∫ x in Metric.closedBall c a, baseEnergy x) < α := by
  intro base physical baseEnergy chartEnergy
  obtain ⟨_, hInt, hImage, hIntegral⟩ :=
    the_actual_nested_affine_chart_keeps_its_own_energy Y c s a e hs ha he
  have hPhysicalImage :
      physical '' Metric.closedBall (0 : E4) 1 =
        Metric.closedBall (Y + s • c) (s * a) := by
    have h := affine_image_closedBall (Y + s • c) (0 : E4) (s * a) 1 (mul_pos hs ha)
    simpa only [physical, base, smul_zero, add_zero, mul_one] using h
  have hIntegralClosed : (∫ x in Metric.closedBall (Y + s • c) (s * a), e x) < α := by
    rw [withDensity_apply _ measurableSet_closedBall,
      ← ofReal_integral_eq_lintegral_ofReal he.integrableOn (Eventually.of_forall hePos)] at hBound
    exact lt_of_not_ge fun hGe => (not_lt_of_ge (ENNReal.ofReal_le_ofReal hGe)) hBound
  have hChartClosed : (∫ x in Metric.closedBall (0 : E4) 1, chartEnergy x) < α := by
    have h := (hIntegral (Metric.closedBall (0 : E4) 1) measurableSet_closedBall).2
    change (∫ x in Metric.closedBall (0 : E4) 1, chartEnergy x) =
      (∫ x in physical '' Metric.closedBall (0 : E4) 1, e x) at h
    rw [h, hPhysicalImage]
    exact hIntegralClosed
  have hBaseClosed : (∫ x in Metric.closedBall c a, baseEnergy x) < α := by
    have h := (hIntegral (Metric.closedBall (0 : E4) 1) measurableSet_closedBall).1
    rw [hImage 1, mul_one] at h
    exact lt_of_eq_of_lt h.symm hChartClosed
  have hStagePos (x : E4) : 0 ≤ chartEnergy x :=
    mul_nonneg (pow_nonneg (mul_pos hs ha).le 4) (hePos (physical x))
  have hChartOpen : (∫ x in Ball, chartEnergy x) < α :=
    (setIntegral_mono_set hInt.integrableOn (Eventually.of_forall hStagePos)
      (Eventually.of_forall Metric.ball_subset_closedBall)).trans_lt hChartClosed
  exact ⟨hInt, fun B hB => (hIntegral B hB).2, hChartOpen, hBaseClosed⟩

private theorem d194_actual_finite_cover_integral
    (Cpt : Set E4) (centers : Finset E4) (radius : E4 → ℝ) (f : E4 → ℝ) (α : ℝ)
    (hCover : Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8))
    (hf : Integrable f (volume : Measure E4)) (hn : ∀ x, 0 ≤ f x)
    (hRad : ∀ c ∈ centers, 0 < radius c)
    (hBound : ∀ c ∈ centers, (∫ x in Metric.closedBall c (radius c), f x) ≤ α) :
    (∫ x in Cpt, f x) ≤ (centers.card : ℝ) * α := by
  have hClosedCover : Cpt ⊆ ⋃ c ∈ centers, Metric.closedBall c (radius c) := by
    intro x hx
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hCover hx)
    obtain ⟨hcMem, hxBall⟩ := Set.mem_iUnion.mp hc
    have hp := hRad c hcMem
    have hRadius : radius c / 8 ≤ radius c := by linarith
    have hSub : Metric.ball c (radius c / 8) ⊆ Metric.closedBall c (radius c) :=
      (Metric.ball_subset_ball hRadius).trans Metric.ball_subset_closedBall
    exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hcMem, hSub hxBall⟩⟩
  calc
    (∫ x in Cpt, f x) ≤ ∫ x in ⋃ c ∈ centers, Metric.closedBall c (radius c), f x :=
      setIntegral_mono_set hf.integrableOn (Eventually.of_forall hn) (Eventually.of_forall hClosedCover)
    _ ≤ ∑ c ∈ centers, ∫ x in Metric.closedBall c (radius c), f x :=
      setIntegral_finset_biUnion_le_sum f hf hn (fun c => Metric.closedBall c (radius c))
        (fun _ => measurableSet_closedBall) centers
    _ ≤ ∑ _c ∈ centers, α := Finset.sum_le_sum hBound
    _ = (centers.card : ℝ) * α := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem d194_advance_common_stage {cut N : ℕ} (hle : cut ≤ N) (n : ℕ) :
    (n + (N - cut)) + cut = n + N := by
  rw [Nat.add_assoc, Nat.sub_add_cancel hle]


theorem the_same_separator_good_cover_has_its_actual_synchronized_coulomb_stages :
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (ε δ E Q C₃ C₆ C_sec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < ε ∧ 0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
    ∀ (ν ell : ℕ) [NeZero ν] (K₀ O U Cpt : Set E4) (x₀ : E4) (g₀ : MetricField)
      (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
      (e : ℕ → E4 → ℝ) (M α : ℝ) (ι : ℕ → ℕ)
      (Y : ℕ → E4) (s : ℕ → ℝ) (radius : E4 → ℝ) (centers : Finset E4),
      let D := fun k (x : E4) => x₀ + integerDeck ν k (x - x₀)
      let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
      let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
      let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
      let observed := fun n => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x))
      let base := fun n (x : E4) => Y n + s n • x
      let baseEnergy := fun n x => (s n)^4 * e (ι n) (base n x)
      let l := fun n c => s n * radius c
      let ψ := fun n c (x : E4) => base n c + l n c • x
      let eChart := fun n c x => (l n c)^4 * e (ι n) (ψ n c x)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ →
      x₀ ∈ U → g₀ x₀ = 1 → Measurable g₀ →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => g₀ x i j) U) →
      (∀ x ∈ U, (g₀ x).PosDef) →
      (∀ k x, x ∈ U → D k x ∈ U → ∀ i j : Fin 4,
        g₀ (D k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        ∑ j : Fin 4, integerRotationEntry ν k j i •
          actualAd (integerLift ν ell k)⁻¹ (A n j (D k x))) →
      (∀ n, Integrable (e n) (volume : Measure E4) ∧
        e n =ᵐ[((volume : Measure E4).restrict U)] fun x =>
          protectedCurvatureDensity (d₀ x) g₀ x (F₀ n x)) →
      (∀ n x, 0 ≤ e n x) →
      0 ≤ M → (∀ n p, MemLp (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ∧
        eLpNorm (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ≤ ENNReal.ofReal M) →
      0 < α → α < ε^2 →
      Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) →
      (∀ n, 0 < s n) →
      IsCompact Cpt → (centers : Set E4) ⊆ Cpt →
      Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) →
      (∀ c ∈ centers, 0 < radius c ∧ radius c ≤ 1 / 8) →
      (∀ᶠ n in atTop, ∀ c ∈ centers,
        observed (ι n) (Metric.closedBall (base n c) (l n c)) < ENNReal.ofReal α) →
      ∃ N : ℕ,
        let tail := fun n : ℕ => n + N
        StrictMono tail ∧ (StrictMono ι → StrictMono (ι ∘ tail)) ∧
        (∀ n, (∫ x in Cpt, baseEnergy (tail n) x) ≤ (centers.card : ℝ) * α) ∧
        (∀ n c, c ∈ centers →
          observed (ι (tail n)) (Metric.closedBall (base (tail n) c) (l (tail n) c)) < ENNReal.ofReal α) ∧
      ∀ c ∈ centers,
        ∃ (localOrder : ℕ) (_ : NeZero localOrder) (q G gm : ℕ → MetricField)
          (d : ℕ → E4 → ℝ) (normal : ℕ → Sphere → Fin 4 → ℝ)
          (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
          (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
          (Ain a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ),
          let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
          let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
          let fixed := ∀ n (k : ℤ), integerDeck ν k (base n c - x₀) = base n c - x₀
          (fixed → localOrder = ν) ∧ (¬ fixed → localOrder = 1) ∧
          (∀ n k x, ψ (tail n) c (integerDeck localOrder k x) =
            x₀ + integerDeck localOrder k (ψ (tail n) c x - x₀)) ∧
          (∀ n, 0 < l (tail n) c ∧ l (tail n) c ≤ 1 ∧ ψ (tail n) c '' ClosedBall ⊆ U) ∧
          (∀ n i j, ContDiff ℝ ∞ (fun x => q n x i j)) ∧
          (∀ n x, x ∈ ClosedBall → (q n x).PosDef ∧ q n x = g₀ (ψ (tail n) c x) ∧
            q n x = gm n x ∧ (1 / 2 : ℝ) ≤ d n x ∧ d n x ≤ 2) ∧
          (∀ n, physicalCoefficientRows (q n) (d n) (G n) (normal n)) ∧
          (∀ n, Measurable (gm n)) ∧
          (∀ n j i, Measurable (fun x => (gm n x)⁻¹ j i)) ∧
          (∀ n j i k, Measurable (fun x => Γ n x j i k)) ∧
          (∀ n x j i k, x ∈ Metric.closedBall (0 : E4) (3 / 16) →
            Γ n x j i k = OriginalMovedRescalingCombinesItsActualMetricAndForcing.nativeChristoffel (q n) x j i k) ∧
          (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
            ‖gm n x - 1‖ ≤ ε') ∧
          (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
            ∀ i j, ‖(gm n x)⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖ ≤ ε') ∧
          (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
            ∀ i j k, ‖Γ n x j i k‖ ≤ ε') ∧
          (∀ n i, (fun x => (Ain n i).val.1 x) =ᵐ[μ] fun x =>
            l (tail n) c • A (ι (tail n)) i (ψ (tail n) c x)) ∧
          (∀ n j i, (fun x => (Ain n i).val.2 j x) =ᵐ[μ] fun x =>
            (l (tail n) c)^2 • J (ι (tail n)) j i (ψ (tail n) c x)) ∧
          (∀ n i j, (fun x => F n i j x) =ᵐ[μ] fun x =>
            (l (tail n) c)^2 • F₀ (ι (tail n)) (ψ (tail n) c x) i j) ∧
          (∀ n, weakMatrixSecond (v n) ∧ Measurable (aGauge n) ∧
            ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => (aGauge n x : Matrix2))) ∧
          (∀ n (k : ℤ), (fun x => aGauge n (integerDeck localOrder k x)) =ᵐ[μ]
            fun x => integerLift localOrder ell k * aGauge n x * (integerLift localOrder ell k)⁻¹) ∧
          (∀ n, ∀ᵐ x ∂μ, ∀ i, (v n).2.1 i x =
            (aGauge n x : Matrix2) * matrixRead ((Ain n i).val.1 x) -
              matrixRead ((a n i).val.1 x) * (aGauge n x : Matrix2)) ∧
          (∀ n, ‖a₄ n‖ ≤ δ ∧ traceNormal tr (normal n) (a n) =ᵐ[σ] (0 : Sphere → V) ∧
            metricDelta (d n) (G n) (fun i => (a n i).val) =ᵐ[μ] (0 : E4 → V) ∧
            SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E 8 Q C₃ C₆ C_sec M) ∧
          (∀ n i, (fun x => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) ∧
          (∀ n, ∀ᵐ x ∂μ, ∀ i j, Fg n x i j = actualAd (aGauge n x) (F n i j x)) ∧
          (∀ n p, MemLp (fun x => (l (tail n) c)^2 • ξ₀ (ι (tail n)) (ψ (tail n) c x) p)
            ⊤ (physicalVolume Ball (d n)) ∧
            eLpNorm (fun x => (l (tail n) c)^2 • ξ₀ (ι (tail n)) (ψ (tail n) c x) p)
              ⊤ (physicalVolume Ball (d n)) ≤ ENNReal.ofReal ((l (tail n) c)^2 * M)) ∧
          (∀ n, ∀ᵐ x ∂physicalVolume Ball (d n), ∀ p,
            let ξ := (l (tail n) c)^2 • ξ₀ (ι (tail n)) (ψ (tail n) c x) p
            ‖ξ‖ ≤ (l (tail n) c)^2 * M ∧
              positiveProjectedPair (q n x) (nativePairRead (fun i j => F n i j x)) p = ξ) ∧
          (∀ n, f n =ᵐ[μ] eChart (tail n) c) ∧
          (∀ n, Integrable (eChart (tail n) c) (volume : Measure E4) ∧
            (∫ x in Ball, eChart (tail n) c x) < ε^2) ∧
          (∀ n, (∫ x in Metric.closedBall (0 : E4) (1 / 8), f n x) =
            (∫ x in Metric.closedBall (0 : E4) (1 / 8), eChart (tail n) c x)) ∧
          (∀ n (B : Set E4), MeasurableSet B →
            (∫ x in B, eChart (tail n) c x) =
              (∫ x in ψ (tail n) c '' B, e (ι (tail n)) x)) := by
  classical
  intro m basisColor
  obtain ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, hMakeWindows⟩ :=
    the_same_actual_good_physical_deck_windows_use_their_true_shift m basisColor
  refine ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, ?_⟩
  intro ν ell hν K₀ O U Cpt x₀ g₀ A J e M α ι Y s radius centers
    D d₀ F₀ ξ₀ observed base baseEnergy l ψ eChart
    hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hOriginalMetricDeck hWeak
    hOriginalConnectionDeck he heNonneg hM hSource hα hαε hY hs hsPos
    hCompact hCenters hCover hRadius hSelectedMass
  obtain ⟨coverCut, hCoverTail⟩ := Filter.eventually_atTop.mp hSelectedMass
  have hChartAt (n : ℕ) (c : E4) (hc : c ∈ centers) (hn : coverCut ≤ n) :=
    d194_same_selected_chart_quartic (Y n) c (s n) (radius c) α (e (ι n))
      (hsPos n) (hRadius c hc).1 (he (ι n)).1 (heNonneg (ι n)) (hCoverTail n hn c hc)
  have hBaseIntegrable (n : ℕ) :
      Integrable (baseEnergy n) (volume : Measure E4) :=
    (the_actual_affine_quartic_mass_uses_its_own_image
      (e (ι n)) (Y n) (s n) (hsPos n) (he (ι n)).1).1
  have hBaseNonneg (n : ℕ) (x : E4) : 0 ≤ baseEnergy n x :=
    mul_nonneg (pow_nonneg (hsPos n).le 4) (heNonneg (ι n) (base n x))

  let fixed (c : E4) := ∀ n (k : ℤ), integerDeck ν k (base n c - x₀) = base n c - x₀
  let localOrder (c : E4) : ℕ := if fixed c then ν else 1
  have hOrder (c : E4) : NeZero (localOrder c) := by
    by_cases h : fixed c
    · simpa only [localOrder, ite_eq_left h] using hν
    · simpa only [localOrder, ite_eq_right h] using (inferInstance : NeZero (1 : ℕ))
  have hLocalFixed (c : E4) (n : ℕ) (k : ℤ) :
      integerDeck (localOrder c) k (base n c - x₀) = base n c - x₀ := by
    by_cases h : fixed c
    · simpa only [localOrder, ite_eq_left h] using h n k
    · simpa only [localOrder, ite_eq_right h] using
        (the_actual_order_one_deck_and_lift_are_trivial ell k).1 (base n c - x₀)
  have hMetricDeck (c : E4) (k : ℤ) (x : E4) (hx : x ∈ U)
      (hDeckx : x₀ + integerDeck (localOrder c) k (x - x₀) ∈ U) (i j : Fin 4) :
      g₀ (x₀ + integerDeck (localOrder c) k (x - x₀)) i j =
        ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry (localOrder c) k i p * g₀ x p q *
            integerRotationEntry (localOrder c) k j q := by
    by_cases h : fixed c
    · have hDeckx' : D k x ∈ U := by
        simpa only [localOrder, ite_eq_left h] using hDeckx
      simpa only [localOrder, ite_eq_left h] using hOriginalMetricDeck k x hx hDeckx' i j
    · rw [show localOrder c = 1 by simp only [localOrder, ite_eq_right h]]
      obtain ⟨hDeck, _, hEntry⟩ := the_actual_order_one_deck_and_lift_are_trivial ell k
      simp [hDeck, hEntry, Matrix.one_apply]
  have hConnectionDeck (c : E4) (n : ℕ) (k : ℤ) (i : Fin 4) :
      A n i =ᵐ[(volume : Measure E4).restrict U] fun x =>
        ∑ j : Fin 4, integerRotationEntry (localOrder c) k j i •
          actualAd (integerLift (localOrder c) ell k)⁻¹
            (A n j (x₀ + integerDeck (localOrder c) k (x - x₀))) := by
    by_cases h : fixed c
    · simpa only [localOrder, ite_eq_left h] using hOriginalConnectionDeck n k i
    · rw [show localOrder c = 1 by simp only [localOrder, ite_eq_right h]]
      obtain ⟨hDeck, hLift, hEntry⟩ := the_actual_order_one_deck_and_lift_are_trivial ell k
      exact Eventually.of_forall fun x => by
        simp [hDeck, hLift, hEntry, Matrix.one_apply, order_one_adjoint]

  -- B1970 receives the original chart sequence and its eventual strict energy bound.
  have hCenterLimit (c : E4) : Tendsto (fun n => base n c) atTop (𝓝 x₀) := by
    simpa only [base, zero_smul, add_zero] using hY.add (hs.smul_const c)
  have hScaleLimit (c : E4) : Tendsto (fun n => l n c) atTop (𝓝 0) := by
    simpa only [l, zero_mul] using hs.mul_const (radius c)
  have hScalePos (c : E4) (hc : c ∈ centers) (n : ℕ) : 0 < l n c :=
    mul_pos (hsPos n) (hRadius c hc).1
  have hEnergyEventually (c : E4) (hc : c ∈ centers) :
      ∀ᶠ n in atTop, (∫ x in Ball, eChart n c x) < ε^2 := by
    refine Filter.eventually_atTop.2 ⟨coverCut, ?_⟩
    intro n hn
    exact (hChartAt n c hc hn).2.2.1.trans hαε
  have hLocalCharts (c : {c // c ∈ centers}) :=
    @hMakeWindows (localOrder c) ell (hOrder c) K₀ O U x₀ g₀
      (fun n => A (ι n)) (fun n => J (ι n)) (fun n => e (ι n)) M
      hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos (hMetricDeck c)
      (fun n => hWeak (ι n)) (fun n => hConnectionDeck c (ι n))
      (fun n => he (ι n)) hM (fun n => hSource (ι n))
      (fun n => base n c) (fun n => l n c) (hCenterLimit c) (hScaleLimit c)
      (hScalePos c c.property) (hLocalFixed c) (hEnergyEventually c c.property)

  -- Both the selected physical threshold and every actual local Coulomb entrance share one tail.
  let localCut (c : {c // c ∈ centers}) : ℕ := (hLocalCharts c).choose
  let N := max coverCut (centers.attach.sup localCut)
  have hCoverCut : coverCut ≤ N := le_max_left _ _
  have hLocalCut (c : {c // c ∈ centers}) : localCut c ≤ N :=
    (Finset.le_sup (s := centers.attach) (f := localCut) (Finset.mem_attach centers c)).trans
      (le_max_right _ _)
  have hTailStrict : StrictMono (fun n : ℕ => n + N) :=
    fun _ _ h => Nat.add_lt_add_right h N
  have hReady (n : ℕ) : coverCut ≤ n + N := by omega
  refine ⟨N, hTailStrict, fun hι => hι.comp hTailStrict, ?_, ?_, ?_⟩
  · intro n
    refine d194_actual_finite_cover_integral Cpt centers radius (baseEnergy (n + N))
      α hCover (hBaseIntegrable (n + N)) (hBaseNonneg (n + N))
      (fun c hc => (hRadius c hc).1) ?_
    intro c hc
    exact (hChartAt (n + N) c hc (hReady n)).2.2.2.le
  · intro n c hc
    exact hCoverTail (n + N) (hReady n) c hc
  · intro c hc
    let center : {c // c ∈ centers} := ⟨c, hc⟩
    obtain ⟨q, G, gm, d, normal, Γ, F, aGauge, v, Ain, a, a₄,
      _, hWindow, hIntertwining, hSmooth, hMetric, hRows, hgm, hInvMeas, hΓMeas, hΓActual,
      hGram, hInv, hΓ, hAin, hJin, hF, hGauge, hGaugeDeck, hGaugeDerivative, hCoulomb,
      hRead₄, hCovariance, hForcing, hForcingRead, hEnergy, hDensity, hPlateau⟩ :=
      (hLocalCharts center).choose_spec
    let shift (n : ℕ) := n + (N - localCut center)
    have hShift : Tendsto shift atTop atTop := tendsto_add_atTop_nat _
    have hStage (n : ℕ) : shift n + (hLocalCharts center).choose = n + N :=
      d194_advance_common_stage (hLocalCut center) n
    refine ⟨localOrder c, hOrder c,
      q ∘ shift, G ∘ shift, gm ∘ shift, d ∘ shift, normal ∘ shift, Γ ∘ shift,
      F ∘ shift, aGauge ∘ shift, v ∘ shift, Ain ∘ shift, a ∘ shift, a₄ ∘ shift,
      fun h => ite_eq_left h, fun h => ite_eq_right h, ?_, ?_,
      fun n => hSmooth (shift n), ?_, fun n => hRows (shift n),
      fun n => hgm (shift n), fun n => hInvMeas (shift n), fun n => hΓMeas (shift n),
      fun n => hΓActual (shift n),
      fun τ hτ => hShift.eventually (hGram τ hτ),
      fun τ hτ => hShift.eventually (hInv τ hτ), ?_, ?_, ?_, ?_,
      fun n => hGauge (shift n), fun n => hGaugeDeck (shift n),
      fun n => hGaugeDerivative (shift n), fun n => hCoulomb (shift n),
      fun n => hRead₄ (shift n), fun n => hCovariance (shift n), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n k x
      simpa only [hStage n] using hIntertwining (shift n) k x
    · intro n
      simpa only [hStage n] using hWindow (shift n)
    · intro n x hx
      simpa only [hStage n, Function.comp_apply] using hMetric (shift n) x hx
    · intro τ hτ
      exact (hShift.eventually (hΓ τ hτ)).mono (fun _ h x hx i j k => h x hx j i k)
    · intro n i
      simpa only [hStage n, Function.comp_apply] using hAin (shift n) i
    · intro n j i
      simpa only [hStage n, Function.comp_apply] using hJin (shift n) j i
    · intro n i j
      simpa only [hStage n, Function.comp_apply] using hF (shift n) i j
    · intro n p
      simpa only [hStage n, Function.comp_apply] using hForcing (shift n) p
    · intro n
      simpa only [hStage n, Function.comp_apply] using hForcingRead (shift n)
    · intro n
      simpa only [hStage n, Function.comp_apply] using hDensity (shift n)
    · intro n
      simpa only [hStage n] using hEnergy (shift n)
    · intro n
      simpa only [hStage n, Function.comp_apply] using hPlateau (shift n)
    · intro n B hB
      exact (hChartAt (n + N) c hc (hReady n)).2.1 B hB

#print axioms the_same_separator_good_cover_has_its_actual_synchronized_coulomb_stages

end KnotHolonomy.ProofExecution20261113.OriginalSeparatorGoodCoverHasItsActualSynchronizedCoulombStages
