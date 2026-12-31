import KnotHolonomy.ProofExecution20261113.OriginalGoodBallHolderGivesItsActualStrongCurvature
import KnotHolonomy.ProofExecution20261113.OriginalStrongColorLimitRecoversItsActualNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalMovingPlateauRetainsItsActualStrongCurvatureMass
import KnotHolonomy.ProofExecution20261113.OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy
import KnotHolonomy.ProofExecution20261113.OriginalSampledCoreMassKeepsItsActualPositiveLimit

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 9000000

namespace KnotHolonomy.ProofExecution20261113.OriginalProtectedCoulombStagesKeepTheirSampledNonflatLimit

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere MetricField μ)
open OriginalGoodBallCoulombHasItsSameHolderFields (innerBall)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace metricDelta)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalStrongColorLimitRecoversItsActualNativeConnection (recoverNativeColorValue)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)

def ExpectedActualProtectedCoulombStagesKeepTheirSameSampledNonflatLimit : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (K O Pstar : Set E4),
    IsCompact K → IsOpen O → O ⊆ K → K ⊆ innerBall →
    IsCompact Pstar → Pstar ⊆ O →
    let μK : Measure E4 := volume.restrict K
    let μP : Measure E4 := volume.restrict Pstar
    ∀ (z : ℕ → E4) (zLim : E4) (R β : ℝ),
      let P := fun n => Metric.closedBall (z n) R
      let PLim := Metric.closedBall zLim R
      0 < β → Tendsto z atTop (𝓝 zLim) → (∀ n, P n ⊆ Pstar) → PLim ⊆ Pstar →
    ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
      (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ)
      (aGauge : ℕ → E4 → SU2)
      (rawCurvature : ℕ → Fin 4 → Fin 4 → E4 → V) (ξ : ℕ → E4 → PairValues)
      (q G gm : ℕ → MetricField) (d : ℕ → E4 → ℝ)
      (normal : ℕ → Sphere → Fin 4 → ℝ) (ρ : ℕ → ℝ)
      (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (e : ℕ → E4 → ℝ) (E Z Q C₃ C₆ C_sec A₀ M : ℝ),
      let A := fun n i x => (a n i).val.1 x
      let J := fun n j i x => (a n i).val.2 j x
      let F := fun n x => curvatureRow (fun i => A n i x) (fun j i => J n j i x)
      let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (F n x)
      actualTraceGraph X tr →
      (∀ n i, (fun x : E4 => a₄ n i x) =ᵐ[μ] A n i) →
      0 ≤ E → 0 ≤ Z → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ → 0 ≤ C_sec → 0 ≤ A₀ → 0 ≤ M →
      (∀ n, ‖a₄ n‖ ≤ A₀) →
      (∀ n, SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E Z Q C₃ C₆ C_sec M) →
      (∀ n, Measurable (gm n)) →
      (∀ n j i, Measurable (fun x : E4 => (gm n x)⁻¹ j i)) →
      (∀ n j i k, Measurable (fun x : E4 => Γ n x j i k)) →
      (∀ n x, x ∈ K → gm n x = q n x ∧ 0 ≤ d n x ∧ d n x ≤ 2) →
      (∀ n x j i k, x ∈ K → Γ n x j i k = nativeChristoffel (q n) x j i k) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ‖gm n x - 1‖ ≤ ε) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i,
        ‖(gm n x)⁻¹ j i - (1 : Matrix (Fin 4) (Fin 4) ℝ) j i‖ ≤ ε) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i k, ‖Γ n x j i k‖ ≤ ε) →
      Tendsto ρ atTop (𝓝 0) →
      (∀ n i j, ContDiff ℝ ∞ (fun x => q n x i j)) →
      (∀ n x, x ∈ ClosedBall → (q n x).PosDef) →
      (∀ n, physicalCoefficientRows (q n) (d n) (G n) (normal n)) →
      (∀ n, Measurable (aGauge n)) →
      (∀ n, metricDelta (d n) (G n) (fun i => (a n i).val) =ᵐ[μ] (0 : E4 → V)) →
      (∀ n p, MemLp (fun x => ξ n x p) ⊤ (physicalVolume Ball (d n))) →
      (∀ n, ∀ᵐ x ∂physicalVolume Ball (d n), ∀ p,
        ‖ξ n x p‖ ≤ (ρ n)^2 * M ∧
        positiveProjectedPair (q n x) (nativePairRead (fun i j => rawCurvature n i j x)) p =
          ξ n x p) →
      (∀ n, ∀ᵐ x ∂μ, ∀ i j, F n x i j = actualAd (aGauge n x) (rawCurvature n i j x)) →
      (∀ n, f n =ᵐ[μ] e n) →
      (∀ n, β ≤ (∫ x in P n, e n x)) →
      ∀ (χ : E4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      (∀ x ∈ Pstar, χ x = 1 ∧ ∀ j, fderiv ℝ χ x (S4StereographicMetric.basis j) = 0) →
      ∃ (t : ℕ → ℕ) (v : ℕ → Fin m → Fin 4 → (K →ᵇ ℝ))
        (l : Fin m → Fin 4 → (K →ᵇ ℝ)) (D : Fin m → Fin 4 → Fin 4 → Lp ℝ 2 μK),
      let uLim := fun (c : Fin m) (i : Fin 4) (x : E4) =>
        @dite ℝ (x ∈ K) (Classical.propDecidable (x ∈ K))
          (fun hx => l c i ⟨x, hx⟩) (fun _ => 0)
      let aLim := fun i x => recoverNativeColorValue basisColor (fun c => uLim c i) x
      let jLim := fun j i x => recoverNativeColorValue basisColor (fun c x => D c j i x) x
      let FLim := fun x => curvatureRow (fun i => aLim i x) (fun j i => jLim j i x)
      StrictMono t ∧
      (∀ n c i, ∀ᵐ x ∂μK, ∀ hx : x ∈ K, v n c i ⟨x, hx⟩ = colorRead basisColor c (A n i x)) ∧
      (∀ c i, Tendsto (fun n => v (t n) c i) atTop (𝓝 (l c i))) ∧
      (∀ c j i, MemLp (fun x : E4 => D c j i x) 6 μK) ∧
      OriginalNativeAffineWeakRows K O aLim jLim ∧
      (∀ᵐ x ∂((volume : Measure E4).restrict O), (∑ i : Fin 4, jLim i i x) = 0) ∧
      (∀ᵐ x ∂μK, ∀ p, nativePairRead (FLim x) p +
        nativePairRead (FLim x) (ASDGeometry.complementaryPair p) = 0) ∧
      (∀ n i j, MemLp (fun x => F (t n) x i j) 2 μP) ∧
      (∀ i j, MemLp (fun x => FLim x i j) 2 μP) ∧
      (∀ i j, Tendsto (fun n => eLpNorm (fun x => F (t n) x i j - FLim x i j) 2 μP) atTop (𝓝 0)) ∧
      Tendsto (fun n => ∫ x, ‖f (t n) x - coordinateTwoSquare (FLim x)‖ ∂μP) atTop (𝓝 0) ∧
      (∀ n, β ≤ (∫ x in P (t n), f (t n) x)) ∧
      β ≤ (∫ x in PLim, coordinateTwoSquare (FLim x)) ∧
      ¬ (∀ᵐ x ∂((volume : Measure E4).restrict PLim), ∀ i j, FLim x i j = 0)

set_option Elab.async false
set_option maxRecDepth 4096

open OriginalCoulombGraphKeepsItsActualPhysicalColorJets
  (the_same_actual_color_reads_preserve_the_original_adjoint_values)
open OriginalGoodBallHolderGivesItsActualStrongCurvature
  (the_same_actual_good_ball_holder_gives_its_original_strong_curvature)
open OriginalStrongColorLimitRecoversItsActualNativeConnection
  (the_actual_native_limit_connection_keeps_its_original_weak_rows
    the_same_actual_strong_curvature_colors_retain_their_native_asd_limit)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy
  (the_actual_near_identity_density_keeps_its_uniform_limit)
open OriginalMovingPlateauRetainsItsActualStrongCurvatureMass
  (the_actual_strong_native_curvature_controls_its_absolute_physical_energy_error)
open OriginalSampledCoreMassKeepsItsActualPositiveLimit
  (the_same_actual_sampled_ball_lower_mass_keeps_its_nonflat_native_limit)

private theorem bounded_continuous_zero_extension_memLp_two {K : Set E4}
    (hK : IsCompact K) (l : K →ᵇ ℝ) :
    MemLp (fun x =>
      @dite ℝ (x ∈ K) (Classical.propDecidable (x ∈ K))
        (fun hx => l ⟨x, hx⟩) (fun _ => 0)) 2 (volume.restrict K) := by
  classical
  let f : E4 → ℝ := fun x => if hx : x ∈ K then l ⟨x, hx⟩ else 0
  have : IsFiniteMeasure ((volume : Measure E4).restrict K) :=
    ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  have hMeas : StronglyMeasurable f :=
    l.continuous.stronglyMeasurable.dite stronglyMeasurable_const hK.measurableSet
  have hBound : ∀ᵐ x ∂((volume : Measure E4).restrict K), ‖f x‖ ≤ ‖l‖ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hK.measurableSet] with x hx
    simpa [f, hx] using l.norm_coe_le_norm ⟨x, hx⟩
  have hTop : MemLp f ⊤ (volume.restrict K) := memLp_top_of_bound hMeas.aestronglyMeasurable _ hBound
  exact hTop.mono_exponent le_top

theorem the_same_actual_protected_coulomb_stages_keep_their_sampled_nonflat_limit :
    ExpectedActualProtectedCoulombStagesKeepTheirSameSampledNonflatLimit := by
  classical
  intro K O Pstar hK hO hOK hKI hPstar hPstarO μK μP
    z zLim R β P PLim hβ hz hP hPLim m basisColor X tr a a₄ aGauge rawCurvature ξ
    q G gm d normal ρ Γ e E Z Q C₃ C₆ C_sec A₀ M A J F f
    hTrace hRead₄ hE hZ hQ hC₃ hC₆ hCsec hA₀ hM hA₄ hW16 hMeas hInvMeas hΓMeas
    hGm hΓActual hGram hInv hΓ hρ hSmooth hPos hPhysical hGauge hDelta hξ hξRows hCurvature
    hf hMass χ hχ hχCompact hχO hPlateau
  have hPstarK := hPstarO.trans hOK
  have hKB : K ⊆ Ball := hKI.trans (Metric.ball_subset_ball (by norm_num))
  have hPstarClosed : Pstar ⊆ ClosedBall := hPstarK.trans (hKB.trans Metric.ball_subset_closedBall)
  have hColorNorm := (the_same_actual_color_reads_preserve_the_original_adjoint_values m basisColor).1
  have hξColor (n : ℕ) (c : Fin m) (p : Fin 6) :
      MemLp (fun x => colorRead basisColor c (ξ n x p)) ⊤ (physicalVolume Ball (d n)) :=
    (colorRead basisColor c).comp_memLp' (hξ n p)
  have hξColorBound (n : ℕ) (c : Fin m) (p : Fin 6) :
      ∀ᵐ x ∂physicalVolume Ball (d n), ‖colorRead basisColor c (ξ n x p)‖ ≤ (ρ n)^2 * M := by
    filter_upwards [hξRows n] with x hx
    have hRead : ‖colorRead basisColor c (ξ n x p)‖ ≤ ‖ξ n x p‖ := by
      simpa only [one_mul] using (colorRead basisColor c).le_of_opNorm_le (hColorNorm c) (ξ n x p)
    exact hRead.trans (hx p).1
  obtain ⟨v, l, _Mu, _Mj, _hMu, _hMj, hRep, _hvBound, _hlBound, s, D, _Mf,
    hs, _hMf, hvLim, hD, _hF6K, _hFLim6K, _hFWeak, hASDColor, hCoulombColor,
    _hSystem, _hValueStrong, _hJetStrong, hF6, hFLim6, hFStrong⟩ :=
    the_same_actual_good_ball_holder_gives_its_original_strong_curvature
      K O hK hO hOK hKI m basisColor M hM X tr a a₄ aGauge rawCurvature ξ
      q G gm d normal ρ Γ E Z Q C₃ C₆ C_sec A₀ M
      hTrace hRead₄ hE hZ hQ hC₃ hC₆ hCsec hA₀ hM hA₄ hW16
      hMeas hGram hρ (fun n j i => (hInvMeas n j i).aestronglyMeasurable)
      (fun n j i k => (hΓMeas n j i k).aestronglyMeasurable)
      hInv hΓ (fun n x hx => (hGm n x hx).1) hΓActual hSmooth hPos hPhysical hGauge hDelta
      hξColor hξColorBound (fun n => (hξRows n).mono fun _ hx p => (hx p).2) hCurvature
      χ hχ hχCompact hχO Pstar hPstar hPstarO hPlateau
  let uLim : Fin m → Fin 4 → E4 → ℝ := fun c i x =>
    @dite ℝ (x ∈ K) (Classical.propDecidable (x ∈ K))
      (fun hx => l c i ⟨x, hx⟩) (fun _ => 0)
  let aLim : Fin 4 → E4 → V := fun i x =>
    recoverNativeColorValue basisColor (fun c => uLim c i) x
  let jLim : Fin 4 → Fin 4 → E4 → V := fun j i x =>
    recoverNativeColorValue basisColor (fun c x => D c j i x) x
  let FLim : E4 → Fin 4 → Fin 4 → V := fun x =>
    curvatureRow (fun i => aLim i x) (fun j i => jLim j i x)
  have hWeak : OriginalNativeAffineWeakRows K O aLim jLim := by
    refine the_actual_native_limit_connection_keeps_its_original_weak_rows
      K O m basisColor uLim (fun c j i x => D c j i x)
      (fun c i => bounded_continuous_zero_extension_memLp_two hK (l c i))
      (fun c j i => Lp.memLp (D c j i)) ?_
    intro φ hφ hφCompact hφO c j i
    simpa only [mul_comm] using ((hD c j i).2.2 φ hφ hφCompact hφO).2.2
  have hCoulomb : ∀ᵐ x ∂((volume : Measure E4).restrict O),
      (∑ i : Fin 4, jLim i i x) = 0 := by
    filter_upwards [ae_all_iff.mpr hCoulombColor] with x hx
    simp only [jLim, recoverNativeColorValue]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.sum_smul, hx c, zero_smul]
  obtain ⟨_hFLimColor, hNativeMemS, hNativeMemLim, hNativeStrongS, hASD⟩ :=
    the_same_actual_strong_curvature_colors_retain_their_native_asd_limit
      K Pstar hPstar hPstarK m basisColor (A ∘ s) (J ∘ s) uLim
      (fun c j i x => D c j i x) hF6 hFLim6 hFStrong hASDColor

  -- A single tail bounds all inverse entries while keeping the same native limit.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.tendsto_atTop.eventually (hInv 1 (by norm_num)))
  let tail : ℕ → ℕ := fun n => n + N
  have hTail : StrictMono tail := fun _ _ hab => Nat.add_lt_add_right hab N
  let t : ℕ → ℕ := s ∘ tail
  have ht : StrictMono t := hs.comp hTail
  have hNativeStrong (i j : Fin 4) :
      Tendsto (fun n => eLpNorm (fun x => F (t n) x i j - FLim x i j) 2 μP) atTop (𝓝 0) :=
    (hNativeStrongS i j).comp hTail.tendsto_atTop

  have hdUniform := the_actual_near_identity_density_keeps_its_uniform_limit Pstar gm d
    (fun n x hx => by
      rw [(hGm n x (hPstarK hx)).1]
      exact ((hPhysical n).2.2.1 x (hPstarClosed hx)).2.1)
    (fun ε hε => (hGram ε hε).mono fun _ hn x hx => hn x (hPstarK hx))
  have hQInvEq (n : ℕ) (i j : Fin 4) :
      (fun x => (q (t n) x)⁻¹ i j) =ᵐ[μP] fun x => (gm (t n) x)⁻¹ i j := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hPstar.measurableSet] with x hx
    rw [(hGm (t n) x (hPstarK hx)).1]
  have hQInvBounds (n : ℕ) : ∀ᵐ x ∂μP,
      0 ≤ d (t n) x ∧ d (t n) x ≤ 2 ∧ ∀ i j, |(q (t n) x)⁻¹ i j| ≤ 2 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hPstar.measurableSet] with x hx
    obtain ⟨hEq, hd₀, hd₂⟩ := hGm (t n) x (hPstarK hx)
    refine ⟨hd₀, hd₂, fun i j => ?_⟩
    rw [← hEq, ← Real.norm_eq_abs]
    have hNear : ‖(gm (t n) x)⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖ ≤ 1 :=
      hN (tail n) (Nat.le_add_left N n) x (hPstarK hx) i j
    have hOne : ‖(1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖ ≤ 1 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    calc
      ‖(gm (t n) x)⁻¹ i j‖ ≤ ‖(gm (t n) x)⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖ +
          ‖(1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖ := norm_le_norm_sub_add _ _
      _ ≤ 2 := by linarith
  have hUniform (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x ∈ Pstar,
      |d (t n) x - 1| ≤ ε ∧
        ∀ i j, |(q (t n) x)⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ ε := by
    filter_upwards [ht.tendsto_atTop.eventually (hdUniform ε hε),
      ht.tendsto_atTop.eventually (hInv ε hε)] with n hd hq
    intro x hx
    refine ⟨hd x hx, fun i j => ?_⟩
    rw [← (hGm (t n) x (hPstarK hx)).1, ← Real.norm_eq_abs]
    exact hq x (hPstarK hx) i j
  have hNativeMem (n : ℕ) (i j : Fin 4) :
      MemLp (fun x => F (t n) x i j) 2 μP := hNativeMemS (tail n) i j
  obtain ⟨hDensityIntegrable, hLimitIntegrable, hDensityStrong⟩ :=
    the_actual_strong_native_curvature_controls_its_absolute_physical_energy_error
      Pstar hPstar (F ∘ t) FLim (fun n x => (q (t n) x)⁻¹) (d ∘ t)
      (fun n => (hPhysical (t n)).1.continuous.aestronglyMeasurable)
      (fun n i j => (hInvMeas (t n) i j).aestronglyMeasurable.congr (hQInvEq n i j).symm)
      hQInvBounds hUniform hNativeMem hNativeMemLim hNativeStrong
  have hStageMass (n : ℕ) : β ≤ (∫ x in P (t n), f (t n) x) := by
    have hSub : P (t n) ⊆ Ball := (hP (t n)).trans (hPstarK.trans hKB)
    rw [integral_congr_ae (ae_mono (Measure.restrict_mono_set volume hSub) (hf (t n)))]
    exact hMass (t n)
  obtain ⟨hLimitMass, hNonflat⟩ :=
    the_same_actual_sampled_ball_lower_mass_keeps_its_nonflat_native_limit
      Pstar (z ∘ t) zLim R β (f ∘ t) FLim
      hβ (hz.comp ht.tendsto_atTop) (fun n => hP (t n)) hPLim
      hDensityIntegrable hLimitIntegrable hDensityStrong (Eventually.of_forall hStageMass)
  exact ⟨t, v, l, D, ht, hRep, fun c i => (hvLim c i).comp hTail.tendsto_atTop,
    fun c j i => (hD c j i).1, hWeak, hCoulomb, hASD, hNativeMem, hNativeMemLim,
    hNativeStrong, hDensityStrong, hStageMass, hLimitMass, hNonflat⟩

end KnotHolonomy.ProofExecution20261113.OriginalProtectedCoulombStagesKeepTheirSampledNonflatLimit
