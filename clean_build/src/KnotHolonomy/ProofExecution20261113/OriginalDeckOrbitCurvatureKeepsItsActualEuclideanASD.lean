import KnotHolonomy.ProofExecution20261113.OriginalPhysicalOrbitCurvatureKeepsItsActualStrongTwoRows
import KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal BigOperators Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalDeckOrbitCurvatureKeepsItsActualEuclideanASD

open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (nativePairRead)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets
  (actualOrthogonalAffine rotatedNativeForm rotatedNativeOrderedJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow matrixRead)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)

def ExpectedActualIntegerDeckRotationKeepsItsSameEuclideanCurvaturePairs : Prop :=
  ∀ (ν : ℕ) (k : ℤ) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    (F : Fin 4 → Fin 4 → E4 → V) (y : E4),
    (∀ x, R x = integerDeck ν k x) →
    let x := actualOrthogonalAffine 0 R y
    (∀ i j, F i j x = -F j i x) →
    (∀ p, nativePairRead (fun i j => F i j x) p +
      nativePairRead (fun i j => F i j x) (complementaryPair p) = 0) →
    ∀ p, nativePairRead (fun i j => rotatedNativeOrderedJet 0 R τ F i j y) p +
      nativePairRead (fun i j => rotatedNativeOrderedJet 0 R τ F i j y)
        (complementaryPair p) = 0

def ExpectedActualPhysicalNativeConjugacyKeepsItsSameEuclideanASDRows : Prop :=
  ∀ (ν : ℕ) (k : ℤ) (z : E4) (r : ℝ) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    (K W : Set E4) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (g : E4 → Matrix2) (B : Fin 4 → E4 → Matrix2) (L : Fin 4 → Fin 4 → E4 → Matrix2),
    let back := fun y : E4 => r⁻¹ • (y - z)
    let physical := actualOrthogonalAffine 0 R ∘ back
    let Aₘ := fun i x => matrixRead (r⁻¹ • rotatedNativeForm 0 R τ A i (back x))
    let Jₘ := fun i j x => matrixRead ((r⁻¹)^2 • rotatedNativeOrderedJet 0 R τ J i j (back x))
    let F := fun x => curvatureRow (fun i => A i x) (fun i j => J i j x)
    let C := nativeMatrixCurvature B L
    0 < r → MeasurableSet W → MapsTo physical W K →
    (∀ x, R x = integerDeck ν k x) →
    (∀ᵐ x ∂ volume.restrict K, ∀ p, nativePairRead (F x) p +
      nativePairRead (F x) (complementaryPair p) = 0) →
    (∀ᵐ x ∂ volume.restrict W, ∀ i j,
      C i j x = g x * nativeMatrixCurvature Aₘ Jₘ i j x * (g x)ᴴ) →
    ∀ᵐ x ∂ volume.restrict W, ∀ p,
      C (pairFirst p) (pairSecond p) x +
        C (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) x = 0


open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover (normalRotation)
open KnotHolonomy.Family.KnotFramingCorrection (normalRotate normalRotate_coordinates)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerRotationEntry)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (actualAd the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalPhysicalOrbitCurvatureKeepsItsActualStrongTwoRows
  (the_actual_affine_orbit_curvature_uses_its_same_ordered_physical_rows)
open private spatialRotation spatialRotation_apply normalProjection_apply from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
open private bracket_swap from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallQuadraticCurvatureHasItsActualCriticalProducts
open private physical_pullback_restricted_volume matrixReadLinear from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalOrbitCurvatureKeepsItsActualStrongTwoRows

open scoped InnerProductSpace

private theorem integer_deck_coordinates (ν : ℕ) (k : ℤ) (x : E4) :
    let η := ASDAdjoint.deckCircle ν k
    integerDeck ν k x 0 = x 0 ∧ integerDeck ν k x 1 = x 1 ∧
    integerDeck ν k x 2 = (η : ℂ).re * x 2 - (η : ℂ).im * x 3 ∧
    integerDeck ν k x 3 = (η : ℂ).im * x 2 + (η : ℂ).re * x 3 := by
  intro η
  let v := ASDGeometry.normalProjection x
  have hNormal : normalRotation η v = normalRotate η v := rfl
  have h0 := (normalProjection_apply x).1
  have h1 := (normalProjection_apply x).2
  change v 0 = x 2 at h0
  change v 1 = x 3 at h1
  have hSpace : integerDeck ν k x = spatialRotation η x := rfl
  rw [hSpace]
  obtain ⟨ht₀, ht₁, hn₀, hn₁⟩ := spatialRotation_apply η x
  change spatialRotation η x 2 = normalRotation η v 0 at hn₀
  change spatialRotation η x 3 = normalRotation η v 1 at hn₁
  refine ⟨ht₀, ht₁, ?_, ?_⟩
  · rw [hn₀, hNormal, normalRotate_coordinates]
    change (η : ℂ).re * v 0 - (η : ℂ).im * v 1 = _
    rw [h0, h1]
  · rw [hn₁, hNormal, normalRotate_coordinates]
    change (η : ℂ).im * v 0 + (η : ℂ).re * v 1 = _
    rw [h0, h1]

private theorem integer_deck_rotation_entries (ν : ℕ) (k : ℤ) (R : E4 ≃ₗᵢ[ℝ] E4)
    (hR : ∀ x, R x = integerDeck ν k x) :
    let η := ASDAdjoint.deckCircle ν k
    rotationEntry R = !![1, 0, 0, 0; 0, 1, 0, 0;
      0, 0, (η : ℂ).re, -(η : ℂ).im; 0, 0, (η : ℂ).im, (η : ℂ).re] := by
  intro η
  funext a b
  have hEntry : rotationEntry R a b = integerRotationEntry ν k a b := by
    unfold rotationEntry integerRotationEntry
    rw [hR]
  rw [hEntry]
  have hCoord : integerRotationEntry ν k a b = integerDeck ν k (S4StereographicMetric.basis b) a := by
    simp [integerRotationEntry, S4StereographicMetric.basis, EuclideanSpace.inner_single_left]
  rw [hCoord]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := integer_deck_coordinates ν k (S4StereographicMetric.basis b)
  change integerDeck ν k (S4StereographicMetric.basis b) 2 =
    (η : ℂ).re * S4StereographicMetric.basis b 2 - (η : ℂ).im * S4StereographicMetric.basis b 3 at h₂
  change integerDeck ν k (S4StereographicMetric.basis b) 3 =
    (η : ℂ).im * S4StereographicMetric.basis b 2 + (η : ℂ).re * S4StereographicMetric.basis b 3 at h₃
  fin_cases a
  · change integerDeck ν k (S4StereographicMetric.basis b) 0 = _
    rw [h₀]
    fin_cases b <;> norm_num [S4StereographicMetric.basis, PiLp.single_apply]
  · change integerDeck ν k (S4StereographicMetric.basis b) 1 = _
    rw [h₁]
    fin_cases b <;> norm_num [S4StereographicMetric.basis, PiLp.single_apply]
  · change integerDeck ν k (S4StereographicMetric.basis b) 2 = _
    rw [h₂]
    fin_cases b <;> norm_num [S4StereographicMetric.basis, PiLp.single_apply]
  · change integerDeck ν k (S4StereographicMetric.basis b) 3 = _
    rw [h₃]
    fin_cases b <;> norm_num [S4StereographicMetric.basis, PiLp.single_apply]

private theorem rotated_cyclic_pair_sums (ν : ℕ) (k : ℤ) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    (F : Fin 4 → Fin 4 → E4 → V) (y : E4)
    (hR : ∀ x, R x = integerDeck ν k x) :
    let x := actualOrthogonalAffine 0 R y
    let η := ASDAdjoint.deckCircle ν k
    let c := (η : ℂ).re
    let s := (η : ℂ).im
    let b := fun i j => actualAd τ (F i j x)
    let q := fun i j => rotatedNativeOrderedJet 0 R τ F i j y
    (∀ i j, F i j x = -F j i x) →
    q 0 1 + q 2 3 = b 0 1 + b 2 3 ∧
    q 0 2 + q 3 1 = c • (b 0 2 + b 3 1) + s • (b 0 3 + b 1 2) ∧
    q 0 3 + q 1 2 = (-s) • (b 0 2 + b 3 1) + c • (b 0 3 + b 1 2) := by
  intro x η c s b q hF
  let M : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, c, -s; 0, 0, s, c]
  have hM : rotationEntry R = M := integer_deck_rotation_entries ν k R hR
  have hUnit : c ^ 2 + s ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using Circle.normSq_coe η
  have hSkew (i j : Fin 4) : b i j = -b j i := by
    change actualAd τ (F i j x) = -actualAd τ (F j i x)
    rw [hF i j, map_neg]
  have hDiag (i : Fin 4) : b i i = 0 := by
    have hDouble : (2 : ℝ) • b i i = 0 := by
      rw [two_smul]
      calc
        b i i + b i i = b i i + -b i i := congrArg (b i i + ·) (hSkew i i)
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp hDouble
  have hQ (i j : Fin 4) : q i j = ∑ a : Fin 4, ∑ d : Fin 4, (M a i * M d j) • b a d := by
    change (∑ a : Fin 4, ∑ d : Fin 4,
      (rotationEntry R a i * rotationEntry R d j) • b a d) = _
    rw [hM]
  have h01 : q 0 1 = b 0 1 := by
    simp [hQ, M, Fin.sum_univ_four]
  have h23 : q 2 3 = b 2 3 := by
    calc
      q 2 3 = (c ^ 2 + s ^ 2) • b 2 3 := by
        simp [hQ, M, Fin.sum_univ_four, hDiag, hSkew (3 : Fin 4) (2 : Fin 4)]
        first | module
      _ = b 2 3 := by rw [hUnit, one_smul]
  have h02 : q 0 2 = c • b 0 2 + s • b 0 3 := by
    simp [hQ, M, Fin.sum_univ_four]
  have h31 : q 3 1 = c • b 3 1 + s • b 1 2 := by
    simp [hQ, M, Fin.sum_univ_four, hSkew (2 : Fin 4) (1 : Fin 4), add_comm]
  have h03 : q 0 3 = (-s) • b 0 2 + c • b 0 3 := by
    simp [hQ, M, Fin.sum_univ_four]
  have h12 : q 1 2 = c • b 1 2 + (-s) • b 3 1 := by
    simp [hQ, M, Fin.sum_univ_four, hSkew (1 : Fin 4) (3 : Fin 4)]
  refine ⟨by rw [h01, h23], ?_, ?_⟩
  · rw [h02, h31]
    first | module
  · rw [h03, h12]
    first | module

theorem the_actual_integer_deck_rotation_keeps_its_same_euclidean_curvature_pairs :
    ExpectedActualIntegerDeckRotationKeepsItsSameEuclideanCurvaturePairs := by
  intro ν k R τ F y hR x hSkew hASD p
  let η := ASDAdjoint.deckCircle ν k
  let c := (η : ℂ).re
  let s := (η : ℂ).im
  let b := fun i j => actualAd τ (F i j x)
  let q := fun i j => rotatedNativeOrderedJet 0 R τ F i j y
  have hRead (p : Fin 6) : nativePairRead b p + nativePairRead b (complementaryPair p) = 0 := by
    change actualAd τ (nativePairRead (fun i j => F i j x) p) +
      actualAd τ (nativePairRead (fun i j => F i j x) (complementaryPair p)) = 0
    rw [← map_add, hASD p, map_zero]
  have h0 : b 0 1 + b 2 3 = 0 := hRead 0
  have h1 : b 0 2 + b 3 1 = 0 := hRead 1
  have h2 : b 0 3 + b 1 2 = 0 := hRead 2
  have hTotal : q 0 1 + q 2 3 = b 0 1 + b 2 3 ∧
      q 0 2 + q 3 1 = c • (b 0 2 + b 3 1) + s • (b 0 3 + b 1 2) ∧
      q 0 3 + q 1 2 = (-s) • (b 0 2 + b 3 1) + c • (b 0 3 + b 1 2) :=
    rotated_cyclic_pair_sums ν k R τ F y hR hSkew
  have hq₀ : q 0 1 + q 2 3 = 0 := hTotal.1.trans h0
  have hq₁ : q 0 2 + q 3 1 = 0 := by rw [hTotal.2.1, h1, h2, smul_zero, smul_zero, add_zero]
  have hq₂ : q 0 3 + q 1 2 = 0 := by rw [hTotal.2.2, h1, h2, smul_zero, smul_zero, add_zero]
  change nativePairRead q p + nativePairRead q (complementaryPair p) = 0
  fin_cases p
  · exact hq₀
  · exact hq₁
  · exact hq₂
  · exact (add_comm _ _).trans hq₀
  · exact (add_comm _ _).trans hq₁
  · exact (add_comm _ _).trans hq₂

private theorem curvature_row_skew (A : Fin 4 → V) (J : Fin 4 → Fin 4 → V) (i j : Fin 4) :
    curvatureRow A J i j = -curvatureRow A J j i := by
  unfold curvatureRow
  rw [neg_add, neg_sub, ← bracket_swap]

theorem the_actual_physical_native_conjugacy_keeps_its_same_euclidean_asd_rows :
    ExpectedActualPhysicalNativeConjugacyKeepsItsSameEuclideanASDRows := by
  intro ν k z r R τ K W A J g B L back physical Aₘ Jₘ F C hr hW hMaps hR hASD hConj
  obtain ⟨hPhysical, hVolume⟩ := physical_pullback_restricted_volume z r R W hr hW
  change MeasurableEmbedding physical at hPhysical
  change Measure.map physical (volume.restrict W) =
    ENNReal.ofReal (((r⁻¹)^4)⁻¹) • volume.restrict (physical '' W) at hVolume
  have hSubset : physical '' W ⊆ K := hMaps.image_subset
  have hASDPhysical : ∀ᵐ x ∂volume.restrict W, ∀ p,
      nativePairRead (F (physical x)) p +
        nativePairRead (F (physical x)) (complementaryPair p) = 0 := by
    apply (hPhysical.ae_map_iff (p := fun y => ∀ p, nativePairRead (F y) p +
      nativePairRead (F y) (complementaryPair p) = 0)).mp
    rw [hVolume]
    exact Measure.ae_smul_measure
      (hASD.filter_mono (ae_mono (Measure.restrict_mono hSubset le_rfl))) _
  obtain ⟨_, hSub, hAdd, hBracket, _⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  have hZero : matrixRead (0 : V) = 0 := matrixReadLinear.map_zero
  filter_upwards [hASDPhysical, hConj] with x hx hGauge
  intro p
  let q := fun i j => rotatedNativeOrderedJet 0 R τ (fun i j y => F y i j) i j (back x)
  have hSkew (i j : Fin 4) : F (physical x) i j = -F (physical x) j i :=
    curvature_row_skew (fun i => A i (physical x)) (fun i j => J i j (physical x)) i j
  have hPairs :
      q (pairFirst p) (pairSecond p) +
        q (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) = 0 :=
    the_actual_integer_deck_rotation_keeps_its_same_euclidean_curvature_pairs
      ν k R τ (fun i j y => F y i j) (back x) hR hSkew hx p
  have hCurvature (i j : Fin 4) :
      nativeMatrixCurvature Aₘ Jₘ i j x = matrixRead ((r⁻¹)^2 • q i j) := by
    let af := fun i => r⁻¹ • rotatedNativeForm 0 R τ A i (back x)
    let jf := fun i j => (r⁻¹)^2 • rotatedNativeOrderedJet 0 R τ J i j (back x)
    calc
      _ = matrixRead (curvatureRow af jf i j) := by
        unfold curvatureRow nativeMatrixCurvature
        rw [hAdd, hSub, hBracket]
      _ = _ := congrArg matrixRead
        (the_actual_affine_orbit_curvature_uses_its_same_ordered_physical_rows z r R τ A J x i j)
  have hMatrixPairs :
      nativeMatrixCurvature Aₘ Jₘ (pairFirst p) (pairSecond p) x +
        nativeMatrixCurvature Aₘ Jₘ (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) x = 0 := by
    rw [hCurvature, hCurvature, ← hAdd, ← smul_add, hPairs, smul_zero, hZero]
  rw [hGauge, hGauge, ← add_mul, ← mul_add, hMatrixPairs, mul_zero, zero_mul]

end KnotHolonomy.ProofExecution20261113.OriginalDeckOrbitCurvatureKeepsItsActualEuclideanASD
