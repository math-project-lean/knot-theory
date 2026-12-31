import KnotHolonomy.ProofExecution20261113.OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck
import KnotHolonomy.ProofExecution20261113.OriginalRelativeGaugeKeepsItsActualOrthogonalJets
import KnotHolonomy.ProofExecution20261113.OriginalCoulombAtlasHasItsActualAffineOverlapJets
import KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap

noncomputable section
open Filter Set MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOrbitOverlapJetsHaveTheirActualUniformBounds

universe u

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup actualFiniteDeckLift)
open OriginalCoulombAtlasHasItsActualAffineOverlapJets (actualAtlasCoordinateTransition)
open OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck (orbitCoverOpen orbitCoverGauge)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets (rotatedNativeForm rotatedNativeOrderedJet)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapGaugeValue overlapRelativeRow overlapRelativeSecondRow overlapRelativeW26)

def ExpectedActualOrbitRotationRetainsItsNativeValueAndLpSixBounds : Prop :=
  ∀ (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2) (W : Set E4) (a : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V) (A B : ℝ),
    let μ := (volume : Measure E4).restrict W
    let μ' := (volume : Measure E4).restrict (R ⁻¹' W)
    MeasurableSet W → 0 ≤ A → 0 ≤ B →
    (∀ i, ∀ᵐ x ∂μ, ‖a i x‖ ≤ A) →
    (∀ j i, MemLp (J j i) 6 μ ∧ lpNorm (J j i) 6 μ ≤ B) →
    (∀ i, ∀ᵐ x ∂μ', ‖rotatedNativeForm 0 R τ a i x‖ ≤ 4 * A) ∧
    ∀ j i, MemLp (rotatedNativeOrderedJet 0 R τ J j i) 6 μ' ∧
      lpNorm (rotatedNativeOrderedJet 0 R τ J j i) 6 μ' ≤ 16 * B

def ExpectedActualAffineScaledNativeRowsKeepTheirLpSixFactor : Prop :=
  ∀ (z : E4) (s : ℝ) (W : Set E4) (a : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V) (A : ℝ),
    let T := fun x : E4 => z + s • x
    let μW := (volume : Measure E4).restrict W
    let μT := (volume : Measure E4).restrict (T '' W)
    let d := (ENNReal.ofReal ((s ^ 4)⁻¹) ^ (1 / (6 : ℝ≥0∞)).toReal).toReal
    0 < s → MeasurableSet W →
    (∀ i, ∀ᵐ x ∂μT, ‖a i x‖ ≤ A) → (∀ j i, MemLp (J j i) 6 μT) →
    (∀ i, ∀ᵐ x ∂μW, ‖s • a i (T x)‖ ≤ s * A) ∧
    ∀ j i, MemLp (fun x => (s ^ 2) • J j i (T x)) 6 μW ∧
      lpNorm (fun x => (s ^ 2) • J j i (T x)) 6 μW =
        (s ^ 2) * d * lpNorm (J j i) 6 μT

def ExpectedActualRelativeW26GivesItsUniformFiniteWindowBound : Prop :=
  ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Set E4) (U Z : E4 → SU2)
      (a b : Fin 4 → E4 → V) (J K : Fin 4 → Fin 4 → E4 → V),
      let h := overlapGaugeValue U Z
      let ν := (volume : Measure E4).restrict W
      W ⊆ Ball → overlapRelativeW26 W h a b J K →
      (∀ i, ∀ᵐ x ∂ν, ‖a i x‖ ≤ A ∧ ‖b i x‖ ≤ A) →
      (∀ j i, MemLp (J j i) 6 ν ∧ MemLp (K j i) 6 ν ∧
        lpNorm (J j i) 6 ν ≤ B ∧ lpNorm (K j i) 6 ν ≤ B) →
      (eLpNorm h 6 ν).toReal ≤ C ∧
      (∀ i, (eLpNorm (overlapRelativeRow h a b i) 6 ν).toReal ≤ C) ∧
      ∀ j i, (eLpNorm (overlapRelativeSecondRow h a b J K j i) 6 ν).toReal ≤ C

def ExpectedActualOrbitCrossOverlapsHaveOneUniformOrderedBound : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u) [Fintype I]
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (c : I → E4) (r : I → ℝ)
    (W : I → Set E4) (U : ℕ → I → E4 → SU2) (a : ℕ → I → Fin 4 → E4 → V)
    (J : ℕ → I → Fin 4 → Fin 4 → E4 → V) (A B : ℝ),
    let τ := actualFiniteDeckLift ν ell
    let c' := fun q : DeckGroup ν × I => O q.1 (c q.2)
    let r' := fun q : DeckGroup ν × I => r q.2
    let T := actualAtlasCoordinateTransition c' r'
    let W' := orbitCoverOpen O W
    let X := fun i j => W' i ∩ T i j ⁻¹' W' j
    let U' := fun n => orbitCoverGauge O τ (U n)
    let a' := fun n (q : DeckGroup ν × I) => rotatedNativeForm 0 (O q.1).symm (τ q.1) (a n q.2)
    let J' := fun n (q : DeckGroup ν × I) => rotatedNativeOrderedJet 0 (O q.1).symm (τ q.1) (J n q.2)
    let h := fun n i j => overlapGaugeValue (U' n i) (U' n j ∘ T i j)
    let b' := fun n i j k x => (r' i / r' j) • a' n j k (T i j x)
    let K' := fun n i j k l x => (r' i / r' j) ^ 2 • J' n j k l (T i j x)
    0 ≤ A → 0 ≤ B → (∀ i, 0 < r i ∧ IsOpen (W i) ∧ W i ⊆ Ball) →
    (∀ n i j, overlapRelativeW26 (X i j) (h n i j) (a' n i) (b' n i j) (J' n i) (K' n i j)) →
    (∀ n i k, ∀ᵐ x ∂((volume : Measure E4).restrict (W i)), ‖a n i k x‖ ≤ A) →
    (∀ n i j k, let μ := (volume : Measure E4).restrict (W i)
      MemLp (J n i j k) 6 μ ∧ lpNorm (J n i j k) 6 μ ≤ B) →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n i j,
      let μ := (volume : Measure E4).restrict (X i j)
      (eLpNorm (h n i j) 6 μ).toReal ≤ M ∧
      (∀ k, (eLpNorm (overlapRelativeRow (h n i j) (a' n i) (b' n i j) k) 6 μ).toReal ≤ M) ∧
      ∀ k l, (eLpNorm
        (overlapRelativeSecondRow (h n i j) (a' n i) (b' n i j) (J' n i) (K' n i j) k l) 6 μ).toReal ≤ M


open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd matrixRead)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets
  (actualOrthogonalAffine the_actual_orthogonal_affine_keeps_its_own_restricted_volume)
open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_charts_identify_their_common_point
    the_actual_affine_overlap_domains_transport_their_same_open_sets
    the_actual_affine_overlap_measure_has_its_fourth_power_factor)

open private rotation_coefficient_bound from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeGaugeKeepsItsActualOrthogonalJets
open private lpSix_const_smul lpSix_mono_measure affine_lpSix relative_overlap_bounds from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombAtlasHasItsActualAffineOverlapJets
open private mulBoundConst mulBoundConst_pos su2_norm_le_one
  isFiniteMeasure_restrict_of_subset_ball from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

private theorem weighted_native_rows {μ : Measure E4} (coeff : Fin 4 → ℝ)
    (hCoeff : ∀ i, |coeff i| ≤ 1) (f : Fin 4 → E4 → V) (B : ℝ) (hB : 0 ≤ B)
    (hRows : ∀ i, MemLp (f i) 6 μ ∧ lpNorm (f i) 6 μ ≤ B) :
    MemLp (fun x => ∑ i : Fin 4, coeff i • f i x) 6 μ ∧
      lpNorm (fun x => ∑ i : Fin 4, coeff i • f i x) 6 μ ≤ 4 * B := by
  have hMem (i : Fin 4) : MemLp (coeff i • f i) 6 μ :=
    (hRows i).1.const_smul (coeff i)
  refine ⟨memLp_finsetSum Finset.univ (fun i _ => hMem i), ?_⟩
  calc
    _ = lpNorm (∑ i : Fin 4, coeff i • f i) 6 μ := by congr 1
    _ ≤ ∑ i : Fin 4, lpNorm (coeff i • f i) 6 μ :=
      lpNorm_sum_le (fun i _ => hMem i) (by norm_num)
    _ ≤ ∑ _i : Fin 4, B := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [lpNorm_const_smul]
      change |coeff i| * lpNorm (f i) 6 μ ≤ B
      exact ((mul_le_mul_of_nonneg_left (hRows i).2 (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hCoeff i) hB)).trans_eq (one_mul B)
    _ = 4 * B := by simp

theorem the_actual_orbit_rotation_retains_its_native_value_and_lp_six_bounds :
    ExpectedActualOrbitRotationRetainsItsNativeValueAndLpSixBounds := by
  intro R τ W a J A B μ μ' hW hA hB hValues hJets
  have hMap : MeasurePreserving (R : E4 → E4) μ' μ := by
    have hPreserving := (the_actual_orthogonal_affine_keeps_its_own_restricted_volume 0 R W hW).2.2.1
    change MeasurePreserving (actualOrthogonalAffine 0 R)
      (volume.restrict (actualOrthogonalAffine 0 R ⁻¹' W)) μ at hPreserving
    have hZero : actualOrthogonalAffine 0 R = (R : E4 → E4) := funext fun x => zero_add (R x)
    rw [hZero] at hPreserving
    exact hPreserving
  have hAll : ∀ᵐ x ∂μ', ∀ k, ‖a k (R x)‖ ≤ A := by
    exact ae_all_iff.mpr fun k => hMap.quasiMeasurePreserving.ae (hValues k)
  let f := fun k l x => actualAd τ (J k l (R x))
  have hPulled (k l : Fin 4) : MemLp (f k l) 6 μ' ∧ lpNorm (f k l) 6 μ' ≤ B := by
    have hJ := (hJets k l).1
    have hComp := hJ.comp_measurePreserving hMap
    have hMem := (actualAd τ).toContinuousLinearMap.comp_memLp' hComp
    have hEq : eLpNorm (f k l) 6 μ' = eLpNorm (J k l ∘ R) 6 μ' :=
      eLpNorm_congr_norm_ae hMem.aestronglyMeasurable hComp.aestronglyMeasurable
        (Eventually.of_forall fun x => (actualAd τ).norm_map (J k l (R x)))
    refine ⟨hMem, ?_⟩
    simp only [← toReal_eLpNorm, hEq, eLpNorm_comp_measurePreserving hJ.aestronglyMeasurable hMap]
    exact (hJets k l).2
  refine ⟨?_, ?_⟩
  · intro i
    filter_upwards [hAll] with x hx
    simp only [rotatedNativeForm, actualOrthogonalAffine, zero_add]
    calc
      _ ≤ ∑ k : Fin 4, ‖rotationEntry R k i • actualAd τ (a k (R x))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _k : Fin 4, A := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_smul, (actualAd τ).norm_map, Real.norm_eq_abs]
        exact ((mul_le_mul_of_nonneg_left (hx k) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (rotation_coefficient_bound R k i) hA)).trans_eq (one_mul A)
      _ = 4 * A := by simp
  · intro j i
    have hInner (k : Fin 4) := weighted_native_rows (fun l => rotationEntry R l i)
      (fun l => rotation_coefficient_bound R l i) (f k) B hB (hPulled k)
    have hOuter := weighted_native_rows (fun k => rotationEntry R k j)
      (fun k => rotation_coefficient_bound R k j)
      (fun k x => ∑ l : Fin 4, rotationEntry R l i • f k l x)
      (4 * B) (by positivity) hInner
    have hExpand : rotatedNativeOrderedJet 0 R τ J j i =
        fun x => ∑ k : Fin 4, rotationEntry R k j • ∑ l : Fin 4, rotationEntry R l i • f k l x := by
      funext x
      simp only [rotatedNativeOrderedJet, actualOrthogonalAffine, zero_add, f, Finset.smul_sum, smul_smul]
    simpa only [hExpand, show 4 * (4 * B) = 16 * B by ring] using hOuter

theorem the_actual_affine_scaled_native_rows_keep_their_lp_six_factor :
    ExpectedActualAffineScaledNativeRowsKeepTheirLpSixFactor := by
  intro z s W a J A T μW μT d hs hW hValues hJets
  obtain ⟨hEmbed, _, hMapEq, _⟩ :=
    the_actual_affine_overlap_measure_has_its_fourth_power_factor z s W hs hW
  have hδ : 0 < (s ^ 4)⁻¹ := inv_pos.mpr (pow_pos hs _)
  have hMap : MeasurePreserving T μW (ENNReal.ofReal ((s ^ 4)⁻¹) • μT) :=
    ⟨hEmbed.measurable, hMapEq⟩
  refine ⟨?_, ?_⟩
  · intro i
    have hAe := Measure.ae_smul_measure (hValues i) (ENNReal.ofReal ((s ^ 4)⁻¹))
    filter_upwards [hMap.quasiMeasurePreserving.ae hAe] with x hx
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left hx hs.le
  · intro j i
    obtain ⟨hMem, hEq⟩ := affine_lpSix hδ hMap (hJets j i)
    refine ⟨hMem.const_smul (s ^ 2), ?_⟩
    rw [lpSix_const_smul, Real.norm_of_nonneg (sq_nonneg s)]
    change (s ^ 2) * lpNorm (J j i ∘ T) 6 μW = _
    rw [hEq, mul_assoc]

theorem the_actual_relative_w26_gives_its_uniform_finite_window_bound :
    ExpectedActualRelativeW26GivesItsUniformFiniteWindowBound := by
  intro A B hA hB
  obtain ⟨read, _, hRead, _, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  obtain ⟨op, hOp, hOpBound⟩ := read.bound
  have hReadBound (v : V) : ‖matrixRead v‖ ≤ op * ‖v‖ := by
    rw [← hRead]
    exact hOpBound v
  let μBall := (volume : Measure E4).restrict Ball
  let L := lpNorm (fun _ : E4 => (1 : ℝ)) 6 μBall
  let F := mulBoundConst * op
  let R := F * (A + A)
  let S := F * R * (A + A)
  let C := L + R * L + S * L + F * (B + B)
  have hF : 0 ≤ F := mul_nonneg mulBoundConst_pos.le hOp.le
  have hR : 0 ≤ R := mul_nonneg hF (add_nonneg hA hA)
  have hS : 0 ≤ S := mul_nonneg (mul_nonneg hF hR) (add_nonneg hA hA)
  have hL : 0 ≤ L := lpNorm_nonneg
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro W U Z a b J K h ν hWB hWeak hValues hJets
  have hNorm (x : E4) : ‖h x‖ ≤ 1 := su2_norm_le_one (U x * (Z x)⁻¹)
  have hLeft (i : Fin 4) := (hValues i).mono fun _ hx => hx.1
  have hRight (i : Fin 4) := (hValues i).mono fun _ hx => hx.2
  have hFirstJet (j i : Fin 4) : MemLp (J j i) 6 ν ∧ lpNorm (J j i) 6 ν ≤ B :=
    ⟨(hJets j i).1, (hJets j i).2.2.1⟩
  have hSecondJet (j i : Fin 4) : MemLp (K j i) 6 ν ∧ lpNorm (K j i) 6 ν ≤ B :=
    ⟨(hJets j i).2.1, (hJets j i).2.2.2⟩
  obtain ⟨_, hVal, hOne, hTwo⟩ :=
    relative_overlap_bounds W hWB op hOp.le hReadBound h a b J K A A B B hA hA hB hB
      hWeak hNorm hLeft hRight hFirstJet hSecondJet
  let _ : IsFiniteMeasure μBall := isFiniteMeasure_restrict_of_subset_ball (Subset.rfl : Ball ⊆ Ball)
  let L' := lpNorm (fun _ : E4 => (1 : ℝ)) 6 ν
  have hWindow : L' ≤ L :=
    lpSix_mono_measure (memLp_const (μ := μBall) 1) (Measure.restrict_mono hWB le_rfl)
  have hC : L' + R * L' + S * L' + F * (B + B) ≤ C := by
    change L' + R * L' + S * L' + F * (B + B) ≤ L + R * L + S * L + F * (B + B)
    gcongr
  exact ⟨hVal.trans hC, fun i => (hOne i).trans hC, fun j i => (hTwo j i).trans hC⟩

private theorem finite_factor_bounds {ι : Type u} [Fintype ι]
    (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) :
    let F := 1 + ∑ i, f i
    1 ≤ F ∧ ∀ i, f i ≤ F := by
  classical
  intro F
  have hSum : 0 ≤ ∑ i, f i := Finset.sum_nonneg fun i _ => h i
  refine ⟨by dsimp [F]; linarith, ?_⟩
  intro i
  have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => h j) (Finset.mem_univ i)
  dsimp [F]
  linarith

theorem the_actual_orbit_cross_overlaps_have_one_uniform_ordered_bound :
    ExpectedActualOrbitCrossOverlapsHaveOneUniformOrderedBound.{u} := by
  intro ν ell hν I hI O c r W U a J A B τ c' r' T W' X U' a' J' h b' K' hA hB hCharts hWeak hValues hJets
  let Q := DeckGroup ν × I
  have hR (q : Q) : 0 < r' q := (hCharts q.2).1
  have hOpen (q : Q) : IsOpen (W' q) :=
    (O q.1).toHomeomorph.isOpenMap _ (hCharts q.2).2.1
  have hBall (q : Q) : W' q ⊆ Ball := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := (hCharts q.2).2.2 hx
    simpa only [Metric.mem_ball, dist_zero_right, (O q.1).norm_map] using hx'
  have hOrbitDomain (q : Q) : W' q = (O q.1).symm ⁻¹' W q.2 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_preimage, LinearIsometryEquiv.symm_apply_apply] using hy
    · intro hx
      exact ⟨(O q.1).symm x, hx, (O q.1).apply_symm_apply x⟩
  have hOriginal (n : ℕ) (q : Q) :
      (∀ k, ∀ᵐ x ∂(volume.restrict (W' q)), ‖a' n q k x‖ ≤ 4 * A) ∧
      ∀ k l, MemLp (J' n q k l) 6 (volume.restrict (W' q)) ∧
        lpNorm (J' n q k l) 6 (volume.restrict (W' q)) ≤ 16 * B := by
    rw [hOrbitDomain]
    exact the_actual_orbit_rotation_retains_its_native_value_and_lp_six_bounds
      (O q.1).symm (τ q.1) (W q.2) (a n q.2) (J n q.2) A B
      (hCharts q.2).2.1.measurableSet hA hB (hValues n q.2) (hJets n q.2)
  let s := fun i j : Q => r' i / r' j
  let d := fun i j : Q => (ENNReal.ofReal (((s i j) ^ 4)⁻¹) ^ (1 / (6 : ℝ≥0∞)).toReal).toReal
  let D := fun i j : Q => (s i j) ^ 2 * d i j
  have hs (i j : Q) : 0 < s i j := div_pos (hR i) (hR j)
  have hD (i j : Q) : 0 ≤ D i j := mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  let SA := 1 + ∑ p : Q × Q, s p.1 p.2
  let SB := 1 + ∑ p : Q × Q, D p.1 p.2
  obtain ⟨hSA, hSumsA⟩ := finite_factor_bounds (fun p : Q × Q => s p.1 p.2) (fun p => (hs p.1 p.2).le)
  obtain ⟨hSB, hSumsB⟩ := finite_factor_bounds (fun p : Q × Q => D p.1 p.2) (fun p => hD p.1 p.2)
  let A' := SA * (4 * A)
  let B' := SB * (16 * B)
  have hFourA : 0 ≤ 4 * A := by positivity
  have hSixteenB : 0 ≤ 16 * B := by positivity
  have hA' : 0 ≤ A' := mul_nonneg (zero_le_one.trans hSA) hFourA
  have hB' : 0 ≤ B' := mul_nonneg (zero_le_one.trans hSB) hSixteenB
  have hAleft : 4 * A ≤ A' := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hSA hFourA
  have hBleft : 16 * B ≤ B' := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hSB hSixteenB
  obtain ⟨M, hM, hBound⟩ := the_actual_relative_w26_gives_its_uniform_finite_window_bound A' B' hA' hB'
  refine ⟨M, hM, ?_⟩
  intro n i j μ
  have hForm : T i j = fun x => (r' j)⁻¹ • (c' i - c' j) + s i j • x :=
    funext fun x => (the_actual_affine_charts_identify_their_common_point
      (c' i) (c' j) (r' i) (r' j) (hR i) (hR j)).2.2.1 x |>.2
  obtain ⟨hXOpen, _, hImage, _⟩ :=
    the_actual_affine_overlap_domains_transport_their_same_open_sets (c' i) (c' j)
      (r' i) (r' j) (W' i) (W' j) (hR i) (hR j) (hOpen i) (hOpen j)
  change IsOpen (X i j) at hXOpen
  change T i j '' X i j ⊆ W' j at hImage
  have hMeasureLeft : μ ≤ (volume : Measure E4).restrict (W' i) :=
    Measure.restrict_mono inter_subset_left le_rfl
  have hMeasureRight : volume.restrict (T i j '' X i j) ≤ (volume : Measure E4).restrict (W' j) :=
    Measure.restrict_mono hImage le_rfl
  have hRightValues (k : Fin 4) := ae_mono hMeasureRight ((hOriginal n j).1 k)
  have hRightJets (k l : Fin 4) := ((hOriginal n j).2 k l).1.mono_measure hMeasureRight
  have hPull := the_actual_affine_scaled_native_rows_keep_their_lp_six_factor
    ((r' j)⁻¹ • (c' i - c' j)) (s i j) (X i j) (a' n j) (J' n j) (4 * A) (hs i j) hXOpen.measurableSet
  rw [hForm] at hRightValues hRightJets
  obtain ⟨hPullValues, hPullJets⟩ := hPull hRightValues hRightJets
  have hValues' (k : Fin 4) : ∀ᵐ x ∂μ, ‖a' n i k x‖ ≤ A' ∧ ‖b' n i j k x‖ ≤ A' := by
    have hRight : ∀ᵐ x ∂μ, ‖b' n i j k x‖ ≤ s i j * (4 * A) := by
      simpa only [b', hForm] using hPullValues k
    filter_upwards [ae_mono hMeasureLeft ((hOriginal n i).1 k), hRight] with x hx hy
    exact ⟨hx.trans hAleft,
      hy.trans (mul_le_mul_of_nonneg_right (hSumsA (i, j)) hFourA)⟩
  have hJets' (k l : Fin 4) :
      MemLp (J' n i k l) 6 μ ∧ MemLp (K' n i j k l) 6 μ ∧
        lpNorm (J' n i k l) 6 μ ≤ B' ∧ lpNorm (K' n i j k l) 6 μ ≤ B' := by
    obtain ⟨hLeftMem, hLeftBound⟩ := (hOriginal n i).2 k l
    have hRightMem : MemLp (K' n i j k l) 6 μ := by
      simpa only [K', hForm] using (hPullJets k l).1
    have hRightEq : lpNorm (K' n i j k l) 6 μ =
        D i j * lpNorm (J' n j k l) 6 (volume.restrict (T i j '' X i j)) := by
      simpa only [K', hForm, D, d] using (hPullJets k l).2
    refine ⟨hLeftMem.mono_measure hMeasureLeft, hRightMem,
      (lpSix_mono_measure hLeftMem hMeasureLeft).trans (hLeftBound.trans hBleft), ?_⟩
    rw [hRightEq]
    have hRightBound := (lpSix_mono_measure ((hOriginal n j).2 k l).1 hMeasureRight).trans
      ((hOriginal n j).2 k l).2
    exact (mul_le_mul_of_nonneg_left hRightBound (hD i j)).trans
      (mul_le_mul_of_nonneg_right (hSumsB (i, j)) hSixteenB)
  exact hBound (X i j) (U' n i) (U' n j ∘ T i j) (a' n i) (b' n i j) (J' n i) (K' n i j)
    (inter_subset_left.trans (hBall i)) (hWeak n i j) hValues' hJets'

end KnotHolonomy.ProofExecution20261113.OriginalOrbitOverlapJetsHaveTheirActualUniformBounds
