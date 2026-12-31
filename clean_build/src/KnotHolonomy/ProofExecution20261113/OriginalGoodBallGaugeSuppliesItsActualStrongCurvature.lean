import KnotHolonomy.ProofExecution20261113.OriginalCoulombDensityDivergenceIsItsActualChristoffelRow
import KnotHolonomy.ProofExecution20261113.OriginalGaugeCurvatureHasItsActualB481ColorRows
import KnotHolonomy.ProofExecution20261113.FourCoordinateSamePhysicalLimitStrongCurvature

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalGoodBallGaugeSuppliesItsActualStrongCurvature

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013
open S4StereographicMetric (basis)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere MetricField)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (FieldJet metricDelta)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume lebesgueWeakJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd curvatureRow)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalGaugeCarriesItsActualSelfDualForcing (conjugateForcing)
open OriginalGaugeCurvatureHasItsActualB481ColorRows (bracketColorConstant)
open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def ExpectedActualWeakRowsRestrictToTheirGoodBallCompact : Prop :=
  ∀ (K O : Set E4) (i : Fin 4) (u J : E4 → ℝ),
    IsCompact K → O ⊆ K → K ⊆ Ball → lebesgueWeakJet Ball u J i →
    let μK : Measure E4 := volume.restrict K
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x => J x * φ x) μK ∧
      Integrable (fun x => u x * fderiv ℝ φ x (basis i)) μK ∧
      (∫ x, J x * φ x ∂μK) = -(∫ x, u x * fderiv ℝ φ x (basis i) ∂μK)

def ExpectedActualGoodBallGaugeHasItsOriginalStrongCurvature : Prop :=
  let μ : Measure E4 := volume;
  let G4 := Matrix (Fin 4) (Fin 4) ℝ;
  let b := fun a : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) a : Fin 6);
  let h := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient;
  let S := fun (ξ : Fin 4 → ℝ) =>
    (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
       -ξ 1,  ξ 0, -ξ 3,  ξ 2;
       -ξ 2,  ξ 3,  ξ 0, -ξ 1;
       -ξ 3, -ξ 2,  ξ 1,  ξ 0] : G4);
  let A := fun j : Fin 4 => S (Pi.single j (1 : ℝ));
  let dφ := fun (φ : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ φ x (basis i);
  ∀ (K O : Set E4), IsCompact K → IsOpen O → O ⊆ K → K ⊆ Ball →
  let μK := μ.restrict K;
  let L := Lp ℝ 2 μK;
  let WD := fun (j : Fin 4) (a aD : E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x : E4 => aD x * φ x) μK ∧
      Integrable (fun x : E4 => a x * dφ φ j x) μK ∧
      (∫ x : E4, aD x * φ x ∂μK) = -(∫ x : E4, a x * dφ φ j x ∂μK);
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V) (M_u M_J M_ζ : ℝ),
    0 ≤ M_u → 0 ≤ M_J → 0 ≤ M_ζ →
  let κ := bracketColorConstant basisColor
  let qFlat := fun (c : Fin m) (a : Fin 4) (d : Fin m) (j : Fin 4) (e : Fin m) (i : Fin 4) =>
    Fin.cases (0 : ℝ) (fun r : Fin 3 =>
      ∑ k : Fin 6, ((if k = b r then 1 else 0) + h (1 : G4) (b r) k) *
        (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then κ c d e else 0)) a;
  let F := fun (a : Fin m → Fin 4 → E4 → ℝ) (J : Fin m → Fin 4 → Fin 4 → E4 → ℝ)
        (c : Fin m) (k : Fin 6) (x : E4) =>
    J c (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) x -
    J c (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k) x +
    ∑ d : Fin m, ∑ e : Fin m,
      κ c d e * a d (ASDGeometry.pairFirst k) x * a e (ASDGeometry.pairSecond k) x;
  ∀ (aField : ℕ → FieldJet 2) (aGauge : ℕ → E4 → SU2)
    (rawCurvature : ℕ → Fin 4 → Fin 4 → E4 → V) (rawForcing : ℕ → E4 → PairValues)
    (v : ℕ → Fin m → Fin 4 → (K →ᵇ ℝ)) (l : Fin m → Fin 4 → (K →ᵇ ℝ))
    (stageMetric stageG g : ℕ → MetricField) (density : ℕ → E4 → ℝ)
    (normal : ℕ → Sphere → Fin 4 → ℝ) (ρ : ℕ → ℝ)
    (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
    let u := fun n c i x => colorRead basisColor c ((aField n i).1 x)
    let J := fun n c j i x => colorRead basisColor c ((aField n i).2 j x)
    (∀ n c i, ∀ᵐ x ∂μK, ∀ hx : x ∈ K, v n c i ⟨x, hx⟩ = u n c i x) →
    (∀ n c i (x : K), ‖v n c i x‖ ≤ M_u) →
    (∀ c i (x : K), ‖l c i x‖ ≤ M_u) →
    (∀ c i, Tendsto (fun n => v n c i) atTop (𝓝 (l c i))) →
    (∀ n c j i, MemLp (J n c j i) 6 μK ∧ (eLpNorm (J n c j i) 6 μK).toReal ≤ M_J) →
    (∀ n c j i, lebesgueWeakJet Ball (u n c i) (J n c j i) j) →
    (∀ n, Measurable (g n)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ‖g n x - 1‖ ≤ ε) →
    Tendsto ρ atTop (𝓝 0) →
    (∀ n j i, AEStronglyMeasurable (fun x : E4 => (g n x)⁻¹ j i) μK) →
    (∀ n j i k, AEStronglyMeasurable (fun x : E4 => Γ n x j i k) μK) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i : Fin 4,
      ‖(g n x)⁻¹ j i - (1 : G4) j i‖ ≤ ε) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i k, ‖Γ n x j i k‖ ≤ ε) →
    (∀ n x, x ∈ K → g n x = stageMetric n x) →
    (∀ n x j i k, x ∈ K → Γ n x j i k = nativeChristoffel (stageMetric n) x j i k) →
    (∀ n i j, ContDiff ℝ ∞ (fun x => stageMetric n x i j)) →
    (∀ n x, x ∈ ClosedBall → (stageMetric n x).PosDef) →
    (∀ n, physicalCoefficientRows (stageMetric n) (density n) (stageG n) (normal n)) →
    (∀ n, Measurable (aGauge n)) →
    (∀ n, metricDelta (density n) (stageG n) (aField n) =ᵐ[μ.restrict Ball] (0 : E4 → V)) →
    (∀ n c p, MemLp (fun x => colorRead basisColor c (rawForcing n x p)) ⊤ (physicalVolume Ball (density n))) →
    (∀ n c p, ∀ᵐ x ∂physicalVolume Ball (density n),
      ‖colorRead basisColor c (rawForcing n x p)‖ ≤ ρ n ^ 2 * M_ζ) →
    (∀ n, ∀ᵐ x ∂physicalVolume Ball (density n), ∀ p,
      positiveProjectedPair (stageMetric n x) (nativePairRead (fun i j => rawCurvature n i j x)) p =
        rawForcing n x p) →
    (∀ n, ∀ᵐ x ∂μ.restrict Ball, ∀ i j,
      curvatureRow (fun k => (aField n k).1 x) (fun k l => (aField n l).2 k x) i j =
        actualAd (aGauge n x) (rawCurvature n i j x)) →
    ∀ χ : E4 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
    ∀ (P : Set E4), IsCompact P → P ⊆ O →
    (∀ x ∈ P, χ x = 1 ∧ ∀ j, dφ χ j x = 0) →
    let uLim := fun (c : Fin m) (i : Fin 4) (x : E4) =>
      @dite ℝ (x ∈ K) (Classical.propDecidable (x ∈ K)) (fun hx => l c i ⟨x, hx⟩) (fun _ => 0);
    ∃ (s : ℕ → ℕ) (JLim : Fin m → Fin 4 → Fin 4 → L) (M_F : ℝ),
      StrictMono s ∧ 0 ≤ M_F ∧
      (∀ c i, Tendsto (fun n => v (s n) c i) atTop (𝓝 (l c i))) ∧
      (∀ c j i, MemLp (fun x : E4 => JLim c j i x) 6 μK ∧
        (eLpNorm (fun x : E4 => JLim c j i x) 6 μK).toReal ≤ M_J ∧
        WD j (uLim c i) (fun x : E4 => JLim c j i x)) ∧
      let FLim := F uLim (fun c j i x => JLim c j i x);
      (∀ n c k, MemLp (F (u (s n)) (J (s n)) c k) 6 μK ∧
        (eLpNorm (F (u (s n)) (J (s n)) c k) 6 μK).toReal ≤ M_F) ∧
      (∀ c k, MemLp (FLim c k) 6 μK ∧ (eLpNorm (FLim c k) 6 μK).toReal ≤ M_F) ∧
      (∀ (c : Fin m) (k : Fin 6) (ψ : E4 → ℝ), MemLp ψ ((6 : ℝ≥0∞) / 5) μK →
        Tendsto (fun n => ∫ x : E4, F (u (s n)) (J (s n)) c k x * ψ x ∂μK) atTop
          (𝓝 (∫ x : E4, FLim c k x * ψ x ∂μK))) ∧
      (∀ᵐ x ∂μK, ∀ (c : Fin m) (k : Fin 6), FLim c k x + FLim c (ASDGeometry.complementaryPair k) x = 0) ∧
      (∀ c : Fin m, ∀ᵐ x ∂(μ.restrict O), (∑ i : Fin 4, JLim c i i x) = 0) ∧
      (∀ᵐ x ∂(μ.restrict O), ∀ (c : Fin m) (a : Fin 4),
        (∑ j : Fin 4, ∑ i : Fin 4, A j a i * JLim c j i x) =
          -(∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
            qFlat c a d j e i * uLim d j x * uLim e i x)) ∧
      (∀ c i, Tendsto (fun n : ℕ => eLpNorm
        (fun x : E4 => χ x * (u (s n) c i x - uLim c i x)) 6 μ) atTop (𝓝 0)) ∧
      (∀ c j i, Tendsto (fun n : ℕ => eLpNorm (fun x : E4 =>
        (χ x * J (s n) c j i x + dφ χ j x * u (s n) c i x) -
          (χ x * JLim c j i x + dφ χ j x * uLim c i x)) 6 μ) atTop (𝓝 0)) ∧
      (∀ n c k, MemLp (F (u (s n)) (J (s n)) c k) 6 (μ.restrict P)) ∧
      (∀ c k, MemLp (FLim c k) 6 (μ.restrict P)) ∧
      (∀ c k, Tendsto (fun n : ℕ => eLpNorm (fun x : E4 =>
        F (u (s n)) (J (s n)) c k x - FLim c k x) 6 (μ.restrict P)) atTop (𝓝 0))


open OriginalCoulombDensityDivergenceIsItsActualChristoffelRow
  (actualChristoffelDivergence the_same_actual_weak_coulomb_graph_has_its_christoffel_equation)
open OriginalGaugeCurvatureHasItsActualB481ColorRows
  (originalPairCurvatureColor originalUnmultipliedPositiveColor
    the_same_actual_gauge_forcing_reads_its_unmultiplied_color_rows)

private theorem restrict_integral_of_zero_off_compact (K : Set E4) (hK : MeasurableSet K)
    (hKB : K ⊆ Ball) (f : E4 → ℝ) (hZero : ∀ x ∉ K, f x = 0) :
    (∫ x, f x ∂(volume.restrict K)) = ∫ x, f x ∂(volume.restrict Ball) := by
  have hIndicator : K.indicator f = f := by
    funext x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hZero x hx]
  calc
    _ = ∫ x, f x ∂((volume.restrict Ball).restrict K) := by
      rw [Measure.restrict_restrict_of_subset hKB]
    _ = ∫ x, K.indicator f x ∂(volume.restrict Ball) := (integral_indicator hK).symm
    _ = _ := by rw [hIndicator]

theorem the_actual_weak_rows_restrict_to_their_good_ball_compact :
    ExpectedActualWeakRowsRestrictToTheirGoodBallCompact := by
  intro K O i u J hK hOK hKB hWeak μK φ hφ hφC hφO
  have hSupport : tsupport φ ⊆ K := hφO.trans hOK
  have hOutside (x : E4) (hx : x ∉ K) : x ∉ tsupport φ := fun hs => hx (hSupport hs)
  obtain ⟨hIntJ, hIntU, hInt⟩ := hWeak φ hφ hφC (hSupport.trans hKB)
  have hMeasure : μK ≤ volume.restrict Ball := Measure.restrict_mono_set _ hKB
  have hJ := restrict_integral_of_zero_off_compact K hK.measurableSet hKB (fun x => J x * φ x)
    (fun x hx => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (hOutside x hx)))
  have hU := restrict_integral_of_zero_off_compact K hK.measurableSet hKB
    (fun x => u x * fderiv ℝ φ x (basis i)) (fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ (hOutside x hx), _root_.zero_apply, mul_zero])
  refine ⟨hIntJ.mono_measure hMeasure, hIntU.mono_measure hMeasure, ?_⟩
  rw [hJ, hU]
  exact hInt

private theorem color_christoffel_row_of_vector {m : ℕ}
    (basisColor : OrthonormalBasis (Fin m) ℝ V) (g : MetricField)
    (a : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V) (x : E4)
    (hZero : actualChristoffelDivergence g a J x = 0) (c : Fin m) :
    -(∑ j : Fin 4, ∑ i : Fin 4, (g x)⁻¹ j i *
      (colorRead basisColor c (J j i x) -
        ∑ k : Fin 4, nativeChristoffel g x j i k * colorRead basisColor c (a k x))) = 0 := by
  have hColor := congrArg (colorRead basisColor c) hZero
  simpa only [actualChristoffelDivergence, map_neg, map_sum, map_sub, map_smul, smul_eq_mul,
    map_zero] using hColor

theorem the_same_actual_good_ball_gauge_has_its_original_strong_curvature :
    ExpectedActualGoodBallGaugeHasItsOriginalStrongCurvature := by
  delta ExpectedActualGoodBallGaugeHasItsOriginalStrongCurvature
  intro μ G4 b h S A dφ K O hK hO hOK hKB μK L WD
    m basisColor M_u M_J M_ζ hMu hMJ hMζ κ qFlat F
    aField aGauge rawCurvature rawForcing v l stageMetric stageG g density normal ρ Γ u J
    hRep hvBound hlBound hvLim hJ hWeak hg hGram hρ hInvMeas hΓMeas hInv hΓ hMetric hΓActual
    hSmooth hPos hPhysical hGauge hDelta hRawMem hRawBound hRawProjection hRawCurvature
    χ hχ hχC hχO P hP hPO hPlateau uLim
  let ζ : ℕ → Fin m → Fin 6 → E4 → ℝ := fun n c p x =>
    colorRead basisColor c (conjugateForcing (aGauge n x) (rawForcing n x) p)
  have hRestrict : μK ≤ μ.restrict Ball := Measure.restrict_mono_set _ hKB
  have hMemK : ∀ᵐ x ∂μK, x ∈ K := ae_restrict_mem hK.measurableSet
  have hWD : ∀ n c j i, WD j (u n c i) (J n c j i) := fun n c j i =>
    the_actual_weak_rows_restrict_to_their_good_ball_compact K O j
      (u n c i) (J n c j i) hK hOK hKB (hWeak n c j i)
  have hTransport (n : ℕ) :=
    the_same_actual_gauge_forcing_reads_its_unmultiplied_color_rows m basisColor
      (stageMetric n) (stageG n) (density n) (normal n) (rawCurvature n) (aField n)
      (aGauge n) (rawForcing n) (ρ n) M_ζ (hPhysical n) (hGauge n) hMζ
      (hRawMem n) (hRawBound n) (hRawProjection n) (hRawCurvature n)
  have hζ (n c p) : MemLp (ζ n c p) ⊤ μK :=
    ((hTransport n).1 c p).1.mono_measure hRestrict
  have hζBound (n c p) : ∀ᵐ x ∂μK, ‖ζ n c p x‖ ≤ ρ n ^ 2 * ((m : ℝ) * M_ζ) :=
    ((hTransport n).2.1 c p).filter_mono (ae_mono hRestrict)
  have hRows (n : ℕ) : ∀ᵐ x ∂μK, ∀ (c : Fin m) (r : Fin 3),
      (1 / 2 : ℝ) * (F (u n) (J n) c (b r) x +
        ∑ k : Fin 6, h (g n x) (b r) k * F (u n) (J n) c k x) = ζ n c (b r) x := by
    have hRowK := (hTransport n).2.2.1.filter_mono (ae_mono hRestrict)
    filter_upwards [hMemK, hRowK] with x hx hRow
    intro c r
    rw [hMetric n x hx]
    exact hRow c (b r)
  have hCoulomb (n : ℕ) : ∀ᵐ x ∂μK, ∀ c : Fin m,
      -(∑ j : Fin 4, ∑ i : Fin 4, (g n x)⁻¹ j i *
        (J n c j i x - ∑ k : Fin 4, Γ n x j i k * u n c k x)) = 0 := by
    have hSame := the_same_actual_weak_coulomb_graph_has_its_christoffel_equation
      (stageMetric n) (stageG n) (density n) (normal n) (hSmooth n) (hPos n) (hPhysical n)
      (aField n)
    have hVector := (hSame.symm.trans (hDelta n)).filter_mono (ae_mono hRestrict)
    filter_upwards [hMemK, hVector] with x hx hZero
    intro c
    have hChristoffel (j i k : Fin 4) :=
      hΓActual n x j i k hx
    rw [hMetric n x hx]
    simp only [hChristoffel]
    exact color_christoffel_row_of_vector basisColor (stageMetric n)
      (fun i y => (aField n i).1 y) (fun j i y => (aField n i).2 j y) x hZero c
  have hgBorel (n : ℕ) : @Measurable E4 G4 _ (borel G4) (g n) := by
    have hSpace : (inferInstance : MeasurableSpace G4) = borel G4 := BorelSpace.measurable_eq
    rw [← hSpace]
    exact hg n
  exact FourCoordinateSamePhysicalLimitStrongCurvature.original_same_rescaled_physical_limit_has_strong_actual_curvature
    K O hK hO hOK m κ M_u M_J ((m : ℝ) * M_ζ) hMu hMJ
    (mul_nonneg (Nat.cast_nonneg m) hMζ) u J v l g ρ ζ Γ
    hRep hvBound hlBound hvLim hJ hWD hgBorel hGram hρ hζ hζBound hRows
    hInvMeas hΓMeas hInv hΓ hCoulomb χ hχ hχC hχO P hP hPO hPlateau

end KnotHolonomy.ProofExecution20261113.OriginalGoodBallGaugeSuppliesItsActualStrongCurvature
