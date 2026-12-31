import KnotHolonomy.ProofExecution20261113.OriginalGoodBallGaugeSuppliesItsActualStrongCurvature
import KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
import KnotHolonomy.ProofExecution20261113.OriginalCoulombW16KeepsItsUniformStageBounds

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalGoodBallHolderGivesItsActualStrongCurvature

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

open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (μ)
open OriginalGoodBallCoulombHasItsSameHolderFields (innerBall SameGraph6)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (fieldColor derivativeColor)
open OriginalCoulombGaugeSuppliesItsActualLocalW16 (Graph6)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

def ExpectedActualUniformPhysicalW16GivesTheSameHolderInput : Prop :=
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ)
    (d : ℕ → E4 → ℝ) (E Z Q C₃ C₆ C_sec A₀ M : ℝ),
    0 ≤ E → 0 ≤ Z → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ → 0 ≤ C_sec → 0 ≤ A₀ → 0 ≤ M →
    (∀ n, ‖a₄ n‖ ≤ A₀) →
    (∀ n, SamePhysicalLocalW16 b (a n) (a₄ n) (d n) E Z Q C₃ C₆ C_sec M) →
    let μ₄ : Measure E4 := volume.restrict innerBall
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      (∀ n c, ∃ v : Graph6, SameGraph6 v (fieldColor b (a n) c) (derivativeColor b (a n) c)) ∧
      (∀ n c i, (eLpNorm (fieldColor b (a n) c i) 6 μ₄).toReal ≤ M₀) ∧
      ∀ n c j i, (eLpNorm (derivativeColor b (a n) c j i) 6 μ₄).toReal ≤ M₁

def ExpectedActualGoodBallHolderGivesItsOriginalStrongCurvature : Prop :=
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
  ∀ (K O : Set E4), IsCompact K → IsOpen O → O ⊆ K → K ⊆ innerBall →
  let μK := μ.restrict K;
  let L := Lp ℝ 2 μK;
  let WD := fun (j : Fin 4) (a aD : E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x : E4 => aD x * φ x) μK ∧
      Integrable (fun x : E4 => a x * dφ φ j x) μK ∧
      (∫ x : E4, aD x * φ x ∂μK) = -(∫ x : E4, a x * dφ φ j x ∂μK);
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V) (M_ζ : ℝ),
    0 ≤ M_ζ →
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
  ∀ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 (volume.restrict Ball))
    (aGauge : ℕ → E4 → SU2)
    (rawCurvature : ℕ → Fin 4 → Fin 4 → E4 → V) (rawForcing : ℕ → E4 → PairValues)
    (stageMetric stageG g : ℕ → MetricField) (density : ℕ → E4 → ℝ)
    (normal : ℕ → Sphere → Fin 4 → ℝ) (ρ : ℕ → ℝ)
    (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (E Z Q C₃ C₆ C_sec A₀ M : ℝ),
    let aField : ℕ → FieldJet 2 := fun n i => (a n i).val
    let u := fun n c i x => colorRead basisColor c ((aField n i).1 x)
    let J := fun n c j i x => colorRead basisColor c ((aField n i).2 j x)
    actualTraceGraph X tr →
    (∀ n i, (fun x : E4 => a₄ n i x) =ᵐ[μ.restrict Ball] fun x => (a n i).val.1 x) →
    0 ≤ E → 0 ≤ Z → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ → 0 ≤ C_sec → 0 ≤ A₀ → 0 ≤ M →
    (∀ n, ‖a₄ n‖ ≤ A₀) →
    (∀ n, SamePhysicalLocalW16 basisColor (a n) (a₄ n) (density n) E Z Q C₃ C₆ C_sec M) →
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
    ∃ (v : ℕ → Fin m → Fin 4 → (K →ᵇ ℝ)) (l : Fin m → Fin 4 → (K →ᵇ ℝ)) (M_u M_J : ℝ),
      0 ≤ M_u ∧ 0 ≤ M_J ∧
      (∀ n c i, ∀ᵐ x ∂μK, ∀ hx : x ∈ K, v n c i ⟨x, hx⟩ = u n c i x) ∧
      (∀ n c i (x : K), ‖v n c i x‖ ≤ M_u) ∧
      (∀ c i (x : K), ‖l c i x‖ ≤ M_u) ∧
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


open OriginalGoodBallCoulombHasItsSameHolderFields
  (the_same_actual_graph_six_keeps_its_local_ordered_rows
    the_same_actual_color_rows_have_one_holder_subsequence)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets
  (the_same_coulomb_color_graph_keeps_its_actual_lebesgue_jets)
open OriginalGoodBallGaugeSuppliesItsActualStrongCurvature
  (the_same_actual_good_ball_gauge_has_its_original_strong_curvature)

theorem the_actual_uniform_physical_w16_gives_the_same_holder_input :
    ExpectedActualUniformPhysicalW16GivesTheSameHolderInput := by
  intro m b X a a₄ d E Z Q C₃ C₆ C_sec A₀ M
    hE hZ hQ hC₃ hC₆ hC_sec hA₀ hM hBound hStage μ₄
  let c₀ : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)
  let R₃ : ℝ := C₃ * (2 * M + (1 + E + Z) * (c₀ * (2 * A₀)))
  let R₆ : ℝ := C₆ * (2 * M + (1 + E + Z) * R₃ + Q * R₃ ^ 2)
  let r₃ (n : ℕ) : ℝ := C₃ * (2 * M + (1 + E + Z) * (c₀ * (2 * ‖a₄ n‖)))
  let r₆ (n : ℕ) : ℝ := C₆ * (2 * M + (1 + E + Z) * r₃ n + Q * r₃ n ^ 2)
  have hc₀ : 0 ≤ c₀ := Real.rpow_nonneg (by norm_num) _
  have hWeight : 0 ≤ 1 + E + Z := by positivity
  have hR₃ : 0 ≤ R₃ := by dsimp only [R₃]; positivity
  have hR₆ : 0 ≤ R₆ := by dsimp only [R₆]; positivity
  have hr₃ (n : ℕ) : 0 ≤ r₃ n := by dsimp only [r₃]; positivity
  have hR₃bound (n : ℕ) : r₃ n ≤ R₃ := by
    have hScaled : c₀ * (2 * ‖a₄ n‖) ≤ c₀ * (2 * A₀) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBound n) (by norm_num)) hc₀
    exact mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (2 * M)) (mul_le_mul_of_nonneg_left hScaled hWeight)) hC₃
  have hR₆bound (n : ℕ) : r₆ n ≤ R₆ :=
    mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (le_refl (2 * M)) (mul_le_mul_of_nonneg_left (hR₃bound n) hWeight))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr₃ n) (hR₃bound n) 2) hQ)) hC₆
  have hRead (n : ℕ) :
      (∀ c, ∃ v : Graph6, SameGraph6 v (fieldColor b (a n) c) (derivativeColor b (a n) c)) ∧
      (∀ c i, (eLpNorm (fieldColor b (a n) c i) 6 μ₄).toReal ≤ C_sec * R₃) ∧
      ∀ c j i, (eLpNorm (derivativeColor b (a n) c j i) 6 μ₄).toReal ≤ R₆ := by
    obtain ⟨_, _, _, _, _, _, huSix, hJSix, _, _, _, _, _, v₆, _, _, _, hValue, hDerivative⟩ :=
      hStage n
    refine ⟨fun c => ⟨v₆ c, hValue c, hDerivative c⟩, ?_, ?_⟩
    · intro c i
      have hLocal : (eLpNorm (fieldColor b (a n) c i) 6 μ₄).toReal ≤ C_sec * r₃ n := by
        simpa only [Lp.norm_toLp] using huSix c i
      exact hLocal.trans (mul_le_mul_of_nonneg_left (hR₃bound n) hC_sec)
    · intro c j i
      have hLocal : (eLpNorm (derivativeColor b (a n) c j i) 6 μ₄).toReal ≤ r₆ n := by
        simpa only [Lp.norm_toLp] using hJSix c j i
      exact hLocal.trans (hR₆bound n)
  exact ⟨C_sec * R₃, R₆, mul_nonneg hC_sec hR₃, hR₆,
    (fun n => (hRead n).1), (fun n => (hRead n).2.1), fun n => (hRead n).2.2⟩

theorem the_same_actual_good_ball_holder_gives_its_original_strong_curvature :
    ExpectedActualGoodBallHolderGivesItsOriginalStrongCurvature := by
  delta ExpectedActualGoodBallHolderGivesItsOriginalStrongCurvature
  intro μ G4 b h S A dφ K O hK hO hOK hKI μK L WD
    m basisColor M_ζ hMζ κ qFlat F
    X tr a a₄ aGauge rawCurvature rawForcing stageMetric stageG g density normal ρ Γ
    E Z Q C₃ C₆ C_sec A₀ M aField u J hTrace hRead₄
    hE hZ hQ hC₃ hC₆ hC_sec hA₀ hM hBound hStage
    hg hGram hρ hInvMeas hΓMeas hInv hΓ hMetric hΓActual hSmooth hPos hPhysical
    hGauge hDelta hRawMem hRawBound hRawProjection hRawCurvature χ hχ hχC hχO P hP hPO hPlateau
  obtain ⟨M₀, M₁, hM₀, hM₁, hGraph, hU6, hJ6⟩ :=
    the_actual_uniform_physical_w16_gives_the_same_holder_input m basisColor X a a₄ density
      E Z Q C₃ C₆ C_sec A₀ M hE hZ hQ hC₃ hC₆ hC_sec hA₀ hM hBound hStage
  obtain ⟨C, hC, hHolderOnK⟩ :=
    the_same_actual_color_rows_have_one_holder_subsequence K hK hKI
  obtain ⟨v, t, l, ht, hRep, hvBound, _, hvLim, hlBound, _, _⟩ :=
    hHolderOnK m u J M₀ M₁ hM₀ hM₁ hGraph hU6 hJ6
  let H : ℝ := C * (M₀ + 4 * M₁)
  have hH : 0 ≤ H := mul_nonneg hC.le (add_nonneg hM₀ (mul_nonneg (by norm_num) hM₁))
  have hKB : K ⊆ Ball := hKI.trans (Metric.ball_subset_ball (by norm_num))
  have hRestrict : μK ≤ μ.restrict innerBall := Measure.restrict_mono_set μ hKI
  have hJOnK (n : ℕ) (c : Fin m) (j i : Fin 4) :
      MemLp (J n c j i) 6 μK ∧ (eLpNorm (J n c j i) 6 μK).toReal ≤ M₁ := by
    obtain ⟨w, hw⟩ := hGraph n c
    have hMem : MemLp (J n c j i) 6 (μ.restrict innerBall) :=
      (the_same_actual_graph_six_keeps_its_local_ordered_rows w (u n c) (J n c) hw i j).2.1
    refine ⟨hMem.mono_measure hRestrict, ?_⟩
    exact (ENNReal.toReal_mono hMem.eLpNorm_ne_top
      (eLpNorm_mono_measure (J n c j i) hRestrict)).trans (hJ6 n c j i)
  have hWeak (n : ℕ) (c : Fin m) (j i : Fin 4) :
      lebesgueWeakJet Ball (u n c i) (J n c j i) j :=
    ((the_same_coulomb_color_graph_keeps_its_actual_lebesgue_jets
      m basisColor X tr (a n) (a₄ n) hTrace (hRead₄ n)).2 c j i).2
  have htTop : Tendsto t atTop atTop := ht.tendsto_atTop
  obtain ⟨s, JLim, M_F, hs, hConclusions⟩ :=
    the_same_actual_good_ball_gauge_has_its_original_strong_curvature
      K O hK hO hOK hKB m basisColor H M₁ M_ζ hH hM₁ hMζ
      (aField ∘ t) (aGauge ∘ t) (rawCurvature ∘ t) (rawForcing ∘ t)
      (v ∘ t) l (stageMetric ∘ t) (stageG ∘ t) (g ∘ t)
      (density ∘ t) (normal ∘ t) (ρ ∘ t) (Γ ∘ t)
      (fun n => hRep (t n)) (fun n => hvBound (t n)) hlBound hvLim
      (fun n => hJOnK (t n)) (fun n => hWeak (t n)) (fun n => hg (t n))
      (fun ε hε => htTop.eventually (hGram ε hε)) (hρ.comp htTop)
      (fun n => hInvMeas (t n)) (fun n => hΓMeas (t n))
      (fun ε hε => htTop.eventually (hInv ε hε)) (fun ε hε => htTop.eventually (hΓ ε hε))
      (fun n => hMetric (t n)) (fun n => hΓActual (t n))
      (fun n => hSmooth (t n)) (fun n => hPos (t n)) (fun n => hPhysical (t n))
      (fun n => hGauge (t n)) (fun n => hDelta (t n))
      (fun n => hRawMem (t n)) (fun n => hRawBound (t n))
      (fun n => hRawProjection (t n)) (fun n => hRawCurvature (t n))
      χ hχ hχC hχO P hP hPO hPlateau
  exact ⟨v, l, H, M₁, hH, hM₁, hRep, hvBound, hlBound,
    t ∘ s, JLim, M_F, ht.comp hs, hConclusions⟩

end KnotHolonomy.ProofExecution20261113.OriginalGoodBallHolderGivesItsActualStrongCurvature
