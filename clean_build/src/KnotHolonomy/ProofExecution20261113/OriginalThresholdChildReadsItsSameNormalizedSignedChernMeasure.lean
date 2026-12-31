import KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
import KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakPhysicalBallHasItsSameSmoothCurvatureAndUniformMassRead
import KnotHolonomy.ProofExecution20261113.OriginalLogShellMetricHasItsActualSelfDualEnergySplit
import KnotHolonomy.ProofExecution20261113.OriginalStrongColorLimitRecoversItsActualNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallQuadraticCurvatureHasItsActualCriticalProducts
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalThresholdChildReadsItsSameNormalizedSignedChernMeasure

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open private actual_curvatureRow_alternates from
  KnotHolonomy.ProofExecution20261113.OriginalStrongColorLimitRecoversItsActualNativeConnection
open private bracket_zero_diagonal from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallQuadraticCurvatureHasItsActualCriticalProducts

set_option maxHeartbeats 180000 in
theorem the_actual_native_weak_curvature_row_is_alternating_without_a_smooth_derivative :
∀ (A : Fin 4 → V) (J : Fin 4 → Fin 4 → V),
  (∀ i j : Fin 4, curvatureRow A J j i = -curvatureRow A J i j) ∧
  (∀ i : Fin 4, curvatureRow A J i i = 0) := by
  intro A J
  refine ⟨actual_curvatureRow_alternates A J,?_⟩
  intro i
  simp only [curvatureRow,sub_self,zero_add,bracket_zero_diagonal]


open KnotHolonomy.FullContracts20261013
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (nativePairRead)

open OriginalLogShellMetricHasItsActualSelfDualEnergySplit
  (Mat4 metricFrameCurvatureRow actualMetricPlusProjection originalHodgeSlots
    actualOrderedMetricFrame orderedNativeLogWedgeDensity)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms
  (metricTwoSquare coordinateTwoSquare the_actual_inverse_gram_perturbs_its_original_form_fiber_norms)
open private ordinary_six_slots_have_the_real_hodge_split raw_metric_square_reads_the_same_six_coefficients from
  KnotHolonomy.ProofExecution20261113.OriginalLogShellMetricHasItsActualSelfDualEnergySplit

set_option maxHeartbeats 380000 in
/-- Identity frame restriction of the native signed B2848 formula, with zero
actual self-dual part, on the unchanged alternating weak curvature type. -/
theorem the_actual_original_signed_native_wedge_is_exactly_weighted_flat_asd_energy :
∀ (F : Fin 4 → Fin 4 → V),
  (∀ i j : Fin 4, F j i = -F i j) →
  (∀ i : Fin 4, F i i = 0) →
  (∀ l : Fin 6, nativePairRead F l + nativePairRead F (ASDGeometry.complementaryPair l) = 0) →
  4 * Real.pi^2 * orderedNativeLogWedgeDensity F = coordinateTwoSquare F := by
  intro F hSkew _hDiag hASD
  have hFrame : metricFrameCurvatureRow (1 : Mat4) F = F := by
    funext i j
    unfold metricFrameCurvatureRow
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [Matrix.one_apply,hk]
      · simp
    · intro k _ hk
      exact Finset.sum_eq_zero fun l _ => by simp [Matrix.one_apply,hk]
    · simp
  have hPlus (l : Fin 6) : actualMetricPlusProjection (1 : Mat4) F l = 0 := by
    simp only [actualMetricPlusProjection,hFrame]
    change (1/2 : ℝ) • (nativePairRead F l + nativePairRead F (ASDGeometry.complementaryPair l)) = 0
    rw [hASD l,smul_zero]
  have hQ : actualOrderedMetricFrame (1 : Mat4) 1 := by
    simp [actualOrderedMetricFrame]
  have hI : metricTwoSquare 1 F = coordinateTwoSquare F := by
    have h := (the_actual_inverse_gram_perturbs_its_original_form_fiber_norms
      1 0 le_rfl (by simp)).2 F
    simpa only [mul_zero,zero_mul,abs_nonpos_iff,sub_eq_zero] using h
  have hS := ordinary_six_slots_have_the_real_hodge_split (1 : Mat4) F hSkew
  rw [hFrame] at hS
  have hSum : (∑ l : Fin 6, ‖actualMetricPlusProjection (1 : Mat4) F l‖^2) = 0 := by
    exact Finset.sum_eq_zero fun l _ => by rw [hPlus l,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [hSum,mul_zero,add_zero] at hS
  have hM := raw_metric_square_reads_the_same_six_coefficients (1 : Mat4) (1 : Mat4) F hQ hSkew
  have hInv : (1 : Mat4)⁻¹ = 1 := by simp
  rw [hInv,hI,hFrame] at hM
  exact hS.symm.trans hM.symm


open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise InnerProductSpace
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart (B2904K B2904O B2904P)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)

set_option maxHeartbeats 500000 in
theorem the_actual_native_weak_limit_has_its_normalized_signed_density_on_the_protected_chart :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
  (s : ℕ → NativeCoulombStage X) (L : NativeCoulombLimit B2904K m),
  NativeCoulombLimitOf B2904O B2904P b s L →
  ∀ᵐ x ∂((volume : Measure E4).restrict B2904P),
    orderedNativeLogWedgeDensity (actualCommonLimitCurvature b L x) =
      coordinateTwoSquare (actualCommonLimitCurvature b L x) / (4 * Real.pi^2) := by
  intro m b X s L h
  obtain ⟨_,_,_,_,_,hASD,_,_,_,_,_⟩ := h
  have hPK : B2904P ⊆ B2904K :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hASDtyped :
      ∀ᵐ x ∂((volume : Measure E4).restrict B2904K), ∀ p : Fin 6,
        nativePairRead (actualCommonLimitCurvature b L x) p +
          nativePairRead (actualCommonLimitCurvature b L x) (ASDGeometry.complementaryPair p) = (0 : V) :=
    hASD
  have hp := ae_mono (Measure.restrict_mono hPK
    (le_refl (volume : Measure E4))) hASDtyped
  filter_upwards [hp] with x hx
  let F : Fin 4 → Fin 4 → V := actualCommonLimitCurvature b L x
  have hRows :
      (∀ i j : Fin 4, F j i = -F i j) ∧ (∀ i : Fin 4, F i i = 0) := by
    dsimp only [F,actualCommonLimitCurvature]
    exact the_actual_native_weak_curvature_row_is_alternating_without_a_smooth_derivative _ _
  have hFormula : 4 * Real.pi^2 * orderedNativeLogWedgeDensity F =
      coordinateTwoSquare F :=
    the_actual_original_signed_native_wedge_is_exactly_weighted_flat_asd_energy F hRows.1 hRows.2 hx
  have hπ : (4 * Real.pi^2 : ℝ) ≠ 0 := by positivity
  apply (eq_div_iff hπ).2
  exact (mul_comm _ _).trans hFormula



open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (stageCurvature)
open private NativeL1Pair NativeStrongCurvaturePair
  actual_same_signed_native_wedge_curvature_mass_l1 nativeL1Pair_uniform_over_all_actual_portions from
  KnotHolonomy.ProofExecution20261113.OriginalAffineWeakPhysicalBallHasItsSameSmoothCurvatureAndUniformMassRead

def B2920WeightedOriginalChern (F : Fin 4 → Fin 4 → V) : ℝ :=
  4 * Real.pi^2 * orderedNativeLogWedgeDensity F

/-- The original prelimit native curvature, its actual weak limit, and uniform
control of every moving test within the same protected chart measure. -/
def B2920ActualNativeProtectedChartSignedL1 {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (s : ℕ → NativeCoulombStage X) (L : NativeCoulombLimit B2904K m) : Prop :=
  let ν := (volume : Measure E4).restrict B2904P
  let c := fun n x => B2920WeightedOriginalChern (stageCurvature (s n) x)
  let cLim := fun x => B2920WeightedOriginalChern (actualCommonLimitCurvature b L x)
  (∀ n, Integrable (c n) ν) ∧ Integrable cLim ν ∧
  Tendsto (fun n => ∫ x, |c n x - cLim x| ∂ν) atTop (𝓝 0) ∧
  (∀ᵐ x ∂ν, cLim x = coordinateTwoSquare (actualCommonLimitCurvature b L x)) ∧
  ∀ (n : ℕ) (Z : Set E4),
    |(∫ x in Z, c n x ∂ν) - ∫ x in Z, cLim x ∂ν| ≤ ∫ x, |c n x - cLim x| ∂ν

set_option maxHeartbeats 540000 in
theorem the_same_native_weak_chart_has_its_strong_signed_limit_and_uniform_test_error :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
  (s : ℕ → NativeCoulombStage X) (L : NativeCoulombLimit B2904K m),
  NativeCoulombLimitOf B2904O B2904P b s L →
  B2920ActualNativeProtectedChartSignedL1 b s L := by
  intro m b X s L h
  have hNorm :=
    the_actual_native_weak_limit_has_its_normalized_signed_density_on_the_protected_chart b s L h
  obtain ⟨_,_,_,_,_,_,hPre,hLim,hStrong,_,_⟩ := h
  let ν := (volume : Measure E4).restrict B2904P
  let fn := fun n i j x => stageCurvature (s n) x i j
  let f := fun i j x => actualCommonLimitCurvature b L x i j
  have hPair : NativeStrongCurvaturePair ν fn f :=
    fun i j => ⟨hLim i j,fun n => hPre n i j,hStrong i j⟩
  have hPK : B2904P ⊆ B2904K :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hSigned := actual_same_signed_native_wedge_curvature_mass_l1
    (K := B2904K) (W := B2904P)
    (isCompact_closedBall (0 : E4) (3/16)) Metric.isClosed_closedBall.measurableSet hPK fn f hPair
  have hClean : NativeL1Pair ν
      (fun n x => B2920WeightedOriginalChern (stageCurvature (s n) x))
      (fun x => B2920WeightedOriginalChern (actualCommonLimitCurvature b L x)) :=
    hSigned
  refine ⟨hClean.1,hClean.2.1,hClean.2.2,?_,?_⟩
  · filter_upwards [hNorm] with x hx
    change 4 * Real.pi^2 * orderedNativeLogWedgeDensity (actualCommonLimitCurvature b L x) =
      coordinateTwoSquare (actualCommonLimitCurvature b L x)
    exact (mul_comm _ _).trans ((eq_div_iff (by positivity : (4 * Real.pi^2 : ℝ) ≠ 0)).1 hx)
  · intro n Z
    exact nativeL1Pair_uniform_over_all_actual_portions hClean n Z



open private actual_signed_native_wedge_weighted_formula from
  KnotHolonomy.ProofExecution20261113.OriginalAffineWeakPhysicalBallHasItsSameSmoothCurvatureAndUniformMassRead
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball MetricField μ)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart
  (B2904Index B2904Scale B2904PhysicalChart)
open OriginalThresholdChildHasItsActualNativeOverlap (B2907OriginalChildChartData)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)

set_option maxHeartbeats 380000 in
/-- On this actual adjoint Hilbert fiber the native Chern wedge is real quadratic
and a common SU(2) gauge preserves its signed pairing. -/
theorem the_actual_ordered_signed_native_wedge_keeps_adjoint_frame_and_quadratic_scale :
∀ (U : SU2) (F : Fin 4 → Fin 4 → V) (aScale : ℝ),
  B2920WeightedOriginalChern (fun i j => actualAd U (aScale • F i j)) =
    aScale^2 * B2920WeightedOriginalChern F := by
  intro U F aScale
  let g : Fin 4 → Fin 4 → V := fun i j => actualAd U (aScale • F i j)
  let w (x y z : ℝ) : ℝ := (-2 : ℝ) * x + 2 * y + (-2 : ℝ) * z
  have hg : B2920WeightedOriginalChern g =
      w (inner ℝ (g 0 1) (g 2 3)) (inner ℝ (g 0 2) (g 1 3))
        (inner ℝ (g 0 3) (g 1 2)) :=
    actual_signed_native_wedge_weighted_formula g
  have hF : B2920WeightedOriginalChern F =
      w (inner ℝ (F 0 1) (F 2 3)) (inner ℝ (F 0 2) (F 1 3))
        (inner ℝ (F 0 3) (F 1 2)) :=
    actual_signed_native_wedge_weighted_formula F
  have h (x y : KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel) :
      inner ℝ (actualAd U (aScale • x)) (actualAd U (aScale • y)) =
        aScale^2 * inner ℝ x y := by
    calc
      inner ℝ (actualAd U (aScale • x)) (actualAd U (aScale • y)) =
          inner ℝ (aScale • x) (aScale • y) :=
        LinearIsometryEquiv.inner_map_map (𝕜 := ℝ)
          (E := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel)
          (E' := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel)
          (actualAd U) (aScale • x) (aScale • y)
      _ = aScale * inner ℝ x (aScale • y) :=
        real_inner_smul_left (F := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel)
          x (aScale • y) aScale
      _ = aScale * (aScale * inner ℝ x y) :=
        congrArg (fun r : ℝ => aScale * r)
          (real_inner_smul_right (F := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel)
            x y aScale)
      _ = aScale^2 * inner ℝ x y :=
        (mul_assoc _ _ _).symm.trans
          (congrArg (fun r : ℝ => r * inner ℝ x y) (pow_two aScale).symm)
  have hw (r x y z : ℝ) : w (r^2*x) (r^2*y) (r^2*z) = r^2 * w x y z := by
    dsimp only [w]
    ring
  have h01 : inner ℝ (g 0 1) (g 2 3) = aScale^2 * inner ℝ (F 0 1) (F 2 3) :=
    h (F 0 1) (F 2 3)
  have h02 : inner ℝ (g 0 2) (g 1 3) = aScale^2 * inner ℝ (F 0 2) (F 1 3) :=
    h (F 0 2) (F 1 3)
  have h03 : inner ℝ (g 0 3) (g 1 2) = aScale^2 * inner ℝ (F 0 3) (F 1 2) :=
    h (F 0 3) (F 1 2)
  exact hg.trans ((congrArg₂ (fun (x : ℝ) (yz : ℝ × ℝ) => w x yz.1 yz.2)
    h01 (congrArg₂ Prod.mk h02 h03)).trans
      ((hw _ _ _ _).trans (congrArg (fun r : ℝ => aScale^2 * r) hF.symm)))

set_option maxHeartbeats 480000 in
/-- This is the actual signed curvature of an original sampled child row, read in
its actual Coulomb frame and the same oriented physical affine chart. -/
theorem the_actual_retained_child_stage_wedge_reads_its_original_physical_row :
∀ {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
  (δ E Q C₃ C₆ Csec M : ℝ) (U : Set E4) (g : MetricField)
  (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
  (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
  (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
  (i : B2904Index) (k : ℕ), d.N i ≤ k →
  ∀ᵐ x ∂((volume : Measure E4).restrict B2904P),
    B2920WeightedOriginalChern (stageCurvature (d.stage i (k-d.N i)) x) =
      (B2904Scale ρ k)^4 *
      B2920WeightedOriginalChern (curvatureRow
        (fun a => A (row k) a (B2904PhysicalChart y ρ (d.z i) k x))
        (fun a c => J (row k) a c (B2904PhysicalChart y ρ (d.z i) k x))) := by
  intro m b X δ E Q C₃ C₆ Csec M U g A J e row y ρ d i k hk
  let s := d.stage i (k-d.N i)
  let l := B2904Scale ρ k
  let ψ := B2904PhysicalChart y ρ (d.z i) k
  let F := fun q => curvatureRow (fun a => A (row k) a q) (fun a c => J (row k) a c q)
  have hp : B2904P ⊆ Ball :=
    Metric.closedBall_subset_ball (by norm_num)
  have hGauge : ∀ᵐ x ∂μ, ∀ a c : Fin 4,
      stageCurvature s x a c = actualAd (s.aGauge x) (s.rawCurvature a c x) := by
    obtain ⟨_,_,_,_,hBounds⟩ := d.bounds i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hCurv,_⟩ := hBounds (k-d.N i)
    exact hCurv
  have hRaw : ∀ᵐ x ∂μ, ∀ a c : Fin 4, s.rawCurvature a c x = l^2 • F (ψ x) a c := by
    have hh := d.physical i (k-d.N i)
    rw [Nat.sub_add_cancel hk] at hh
    exact Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr (fun c => hh.2.2.2.2.2.1 a c))
  have hs₁ := ae_mono (Measure.restrict_mono hp le_rfl) hGauge
  have hs₂ := ae_mono (Measure.restrict_mono hp le_rfl) hRaw
  filter_upwards [hs₁,hs₂] with x hx h₂
  have hR : stageCurvature s x = fun a c => actualAd (s.aGauge x) (l^2 • F (ψ x) a c) :=
    funext fun a => funext fun c => (hx a c).trans (congrArg (actualAd (s.aGauge x)) (h₂ a c))
  change B2920WeightedOriginalChern (stageCurvature s x) =
    l^4 * B2920WeightedOriginalChern (F (ψ x))
  exact (congrArg B2920WeightedOriginalChern hR).trans
    ((the_actual_ordered_signed_native_wedge_keeps_adjoint_frame_and_quadratic_scale
      (s.aGauge x) (F (ψ x)) (l^2)).trans
        (congrArg (fun r : ℝ => r * B2920WeightedOriginalChern (F (ψ x)))
          (show (l^2)^2 = l^4 by ring)))


open OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
  (B2916NormalizedProtectedChart B2916ProtectedBaseSet B2916ActualLimitChartMeasure
    B2916ChartPhysicalSquare the_actual_chart_curvature_square_is_nonnegative
    the_actual_limit_chart_measure_reads_its_native_protected_test)
open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_overlap_measure_has_its_fourth_power_factor)
open private affine_pull_integral from
  KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap

set_option maxHeartbeats 580000 in
theorem the_actual_signed_physical_affine_integral_cancels_its_true_fourth_power
    (q : E4) (l : ℝ) (hℓ : 0 < l) (D : Set E4) (f : E4 → ℝ) :
    (∫ x in D, l^4 * f (q + l • x)) = ∫ x in (fun y => q + l • y) '' D, f x := by
  have h := affine_pull_integral (Y := ℝ) q l hℓ D f
  change (∫ x in D, f (q + l • x)) =
    (l^4)⁻¹ * (∫ x in (fun y => q + l • y) '' D, f x) at h
  rw [integral_const_mul,h,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hℓ.ne'),one_mul]

set_option maxHeartbeats 580000 in
theorem the_actual_B2916_protected_test_is_the_same_normalized_signed_curvature
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (s : ℕ → NativeCoulombStage X) (L G : NativeCoulombLimit B2904K m)
    (z : E4) (ν : Measure E4)
    (hLim : NativeCoulombLimitOf B2904O B2904P b s L)
    (hSame : ∀ x, actualCommonLimitCurvature b L x = actualCommonLimitCurvature b G x)
    (hμ : ν.restrict (B2916ProtectedBaseSet z) =
      (B2916ActualLimitChartMeasure b z G).restrict (B2916ProtectedBaseSet z))
    (D : Set E4) (hD : MeasurableSet D) (hDP : D ⊆ B2904P) :
    ν (B2916NormalizedProtectedChart z '' D) =
      ENNReal.ofReal (4 * Real.pi^2 *
        (∫ x in D, orderedNativeLogWedgeDensity (actualCommonLimitCurvature b G x))) := by
  let κ := (volume : Measure E4).restrict B2904P
  let a := fun x => B2920WeightedOriginalChern (actualCommonLimitCurvature b G x)
  let c := fun x => B2920WeightedOriginalChern (actualCommonLimitCurvature b L x)
  have hExpr : ∀ x, c x = a x := fun x => congrArg B2920WeightedOriginalChern (hSame x)
  have hh :=
    the_same_native_weak_chart_has_its_strong_signed_limit_and_uniform_test_error b s L hLim
  have hc : Integrable c κ := hh.2.1
  have ha : Integrable a κ := hc.congr (Eventually.of_forall hExpr)
  have hCL : a =ᵐ[κ] B2916ChartPhysicalSquare b G := by
    filter_upwards [hh.2.2.2.1] with x hx
    change a x = coordinateTwoSquare (actualCommonLimitCurvature b G x)
    change c x = coordinateTwoSquare (actualCommonLimitCurvature b L x) at hx
    exact (hExpr x).symm.trans (hx.trans (congrArg coordinateTwoSquare (hSame x)))
  have hI : Integrable (B2916ChartPhysicalSquare b G) κ := ha.congr hCL
  have hn : ∀ x, 0 ≤ B2916ChartPhysicalSquare b G x :=
    the_actual_chart_curvature_square_is_nonnegative b G
  let S := B2916NormalizedProtectedChart z '' D
  have hs : S ⊆ B2916ProtectedBaseSet z := Set.image_mono hDP
  have hEmb : MeasurableEmbedding (B2916NormalizedProtectedChart z) :=
    (the_actual_affine_overlap_measure_has_its_fourth_power_factor z (1/8)
      D (by norm_num) hD).1
  have hS : MeasurableSet S := hEmb.measurableSet_image' hD
  have hv : ν S = B2916ActualLimitChartMeasure b z G S := by
    have h := congrArg (fun m : Measure E4 => m S) hμ
    simpa only [Measure.restrict_apply hS, Set.inter_eq_left.mpr hs] using h
  have hTestC : a =ᵐ[(volume : Measure E4).restrict D] B2916ChartPhysicalSquare b G :=
    ae_mono (Measure.restrict_mono hDP le_rfl) hCL
  have hVal :
      (∫ x in D, B2916ChartPhysicalSquare b G x) =
        4 * Real.pi^2 * (∫ x in D, orderedNativeLogWedgeDensity (actualCommonLimitCurvature b G x)) := by
    calc
      _ = ∫ x in D, a x := integral_congr_ae hTestC.symm
      _ = _ := integral_const_mul _ _
  exact hv.trans ((the_actual_limit_chart_measure_reads_its_native_protected_test
    b z G hI hn D hD hDP).trans (congrArg ENNReal.ofReal hVal))


def B2920OriginalRawSignedAt
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (row : ℕ → ℕ) (k : ℕ) (x : E4) : ℝ :=
  B2920WeightedOriginalChern
    (curvatureRow (fun a => A (row k) a x) (fun a c => J (row k) a c x))

set_option maxHeartbeats 580000 in
theorem the_actual_stage_signed_integral_reads_the_same_original_physical_test
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (δ E Q C₃ C₆ Csec M : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (i : B2904Index) (k : ℕ) (hk : d.N i ≤ k)
    (D : Set E4) (hDP : D ⊆ B2904P) :
    (∫ x in D, B2920WeightedOriginalChern (stageCurvature (d.stage i (k-d.N i)) x)) =
      ∫ x in (B2904PhysicalChart y ρ (d.z i) k) '' D, B2920OriginalRawSignedAt A J row k x := by
  have hP := d.physical i (k-d.N i)
  rw [Nat.sub_add_cancel hk] at hP
  have hl : 0 < B2904Scale ρ k := hP.2.1.1
  have h := the_actual_retained_child_stage_wedge_reads_its_original_physical_row
    b δ E Q C₃ C₆ Csec M U g A J e row y ρ d i k hk
  have hD := ae_mono (Measure.restrict_mono hDP (le_refl (volume : Measure E4))) h
  calc
    _ = ∫ x in D, (B2904Scale ρ k)^4 *
        B2920OriginalRawSignedAt A J row k (B2904PhysicalChart y ρ (d.z i) k x) :=
      integral_congr_ae hD
    _ = _ := the_actual_signed_physical_affine_integral_cancels_its_true_fourth_power
      (y k + ρ k • d.z i) (B2904Scale ρ k) hl D (B2920OriginalRawSignedAt A J row k)

set_option maxHeartbeats 580000 in
theorem the_retained_signed_anchor_has_its_true_positive_normalized_lower_bound
    {α c t : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hh : ENNReal.ofReal α ≤ ENNReal.ofReal (c*t)) :
    0 < t ∧ α/c ≤ t := by
  have hpos : 0 < ENNReal.ofReal (c*t) :=
    (ENNReal.ofReal_pos.mpr hα).trans_le hh
  have hp : 0 < c*t := ENNReal.ofReal_pos.mp hpos
  have ht : 0 < t := (mul_pos_iff_of_pos_left hc).mp hp
  have hh' : α ≤ c*t := (ENNReal.ofReal_le_ofReal_iff hp.le).mp hh
  exact ⟨ht,(div_le_iff₀ hc).2 (hh'.trans_eq (mul_comm _ _))⟩

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open OriginalThresholdChildHasItsActualNativeOverlap (B2907AbsoluteStage B2907Overlap B2907Transition)
open OriginalThresholdChildHasItsActualCovariantCurvatureOverlap (B2909CurvatureDescent)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart (B2904LimitMass)
open OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
  (B2916NativeGlobalMeasureRead B2916OriginalRescaledPhysicalMeasure B2916SamePositiveChildGlobalEnergy)

def B2920SameOriginalNativeGlobalSignedRead
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (δ E Q C₃ C₆ Csec M minMass cap : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (absolute : ℕ → ℕ) (startC : B2904Index → ℕ)
    (G : B2904Index → NativeCoulombLimit B2904K m) (anchor : B2904Index) : Prop :=
  ∃ (r : ℕ → ℕ) (L : B2904Index → NativeCoulombLimit B2904K m)
    (H : B2904Index × B2904Index → E4 → Matrix2) (ν : Measure E4),
    let k := fun v n => absolute (r (startC v+n))
    let s := fun v n => B2907AbsoluteStage d.N absolute d.stage v (r (startC v+n))
    let φ := fun v => B2916NormalizedProtectedChart (d.z v)
    let Ψ := fun v n => B2904PhysicalChart y ρ (d.z v) (k v n)
    let strong := fun v => B2920ActualNativeProtectedChartSignedL1 b (s v) (L v)
    let nativeSigned := fun v x => orderedNativeLogWedgeDensity (actualCommonLimitCurvature b (G v) x)
    StrictMono r ∧ (∀ v n, d.N v ≤ k v n) ∧
    (∀ v, NativeCoulombLimitOf B2904O B2904P b (s v) (L v)) ∧
    (∀ v x, actualCommonLimitCurvature b (L v) x = actualCommonLimitCurvature b (G v) x) ∧
    (∀ ij x, x ∈ B2907Overlap d.z ij.1 ij.2 → H ij x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ i j x, x ∈ B2907Overlap d.z i j →
      H (j,i) (B2907Transition d.z i j x) = (H (i,j) x)ᴴ) ∧
    (∀ i j k x, x ∈ B2907Overlap d.z i j → B2907Transition d.z i j x ∈ B2907Overlap d.z j k →
      x ∈ B2907Overlap d.z i k → H (i,j) x * H (j,k) (B2907Transition d.z i j x) = H (i,k) x) ∧
    B2909CurvatureDescent b d.z G H ∧
    0 < ν Set.univ ∧ ν Set.univ ≤ ENNReal.ofReal cap ∧ ν Set.univ < ⊤ ∧
    ENNReal.ofReal minMass ≤ ν (B2916ProtectedBaseSet (d.z anchor)) ∧
    0 < ν (B2916ProtectedBaseSet (d.z anchor)) ∧
    (∀ v, ν.restrict (B2916ProtectedBaseSet (d.z v)) =
      (B2916ActualLimitChartMeasure b (d.z v) (G v)).restrict (B2916ProtectedBaseSet (d.z v))) ∧
    (∀ v, strong v) ∧
    (∀ v D, MeasurableSet D → D ⊆ B2904P →
      ν (φ v '' D) = ENNReal.ofReal (4 * Real.pi^2 * (∫ x in D, nativeSigned v x))) ∧
    (∀ v D, MeasurableSet D → D ⊆ B2916ProtectedBaseSet (d.z v) →
      Tendsto (fun n => B2916OriginalRescaledPhysicalMeasure e row y ρ (absolute (r n)) D)
        atTop (𝓝 (ν D))) ∧
    (∀ v n, Ψ v n '' B2904P ⊆ U) ∧
    (∀ v n D, D ⊆ B2904P →
      (∫ x in D, B2920WeightedOriginalChern (stageCurvature (s v n) x)) =
        ∫ x in Ψ v n '' D, B2920OriginalRawSignedAt A J row (k v n) x) ∧
    (∀ (v : B2904Index) (D : ℕ → Set E4), (∀ n, D n ⊆ B2904P) →
      Tendsto (fun n =>
        |(∫ x in Ψ v n '' D n, B2920OriginalRawSignedAt A J row (k v n) x) -
         4 * Real.pi^2 * (∫ x in D n, nativeSigned v x)|) atTop (𝓝 0)) ∧
    0 < (∫ x in B2904P, nativeSigned anchor x) ∧
    minMass/(4 * Real.pi^2) ≤ ∫ x in B2904P, nativeSigned anchor x

set_option maxHeartbeats 1400000 in
theorem the_same_local_energy_measure_reads_the_actual_weak_signed_stages
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (δ E Q C₃ C₆ Csec M minMass cap : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (absolute : ℕ → ℕ) (startC : B2904Index → ℕ)
    (G : B2904Index → NativeCoulombLimit B2904K m) (anchor : B2904Index)
    (hMin : 0 < minMass) (hMass : minMass ≤ B2904LimitMass b (G anchor))
    (hOrig : B2916NativeGlobalMeasureRead b δ E Q C₃ C₆ Csec M cap U g A J e row y ρ
      d absolute startC G anchor) :
    B2920SameOriginalNativeGlobalSignedRead b δ E Q C₃ C₆ Csec M minMass cap
      U g A J e row y ρ d absolute startC G anchor := by
  obtain ⟨r,L,H,ν,hr,hN,hL,hSame,hSU,hOpp,hCoc,hCov,_hSquare,hCap,hFin,hAnchor,hPos,
    hGlobalPos,hLocal,hLimit⟩ := hOrig
  let k := fun v n => absolute (r (startC v+n))
  let s := fun v n => B2907AbsoluteStage d.N absolute d.stage v (r (startC v+n))
  let Ψ := fun v n => B2904PhysicalChart y ρ (d.z v) (k v n)
  let f := fun v x => orderedNativeLogWedgeDensity (actualCommonLimitCurvature b (G v) x)
  have hI (v : B2904Index) := the_same_native_weak_chart_has_its_strong_signed_limit_and_uniform_test_error
    b (s v) (L v) (hL v)
  have hTest (v : B2904Index) (D : Set E4) (hD : MeasurableSet D) (hDP : D ⊆ B2904P) :
      ν (B2916NormalizedProtectedChart (d.z v) '' D) =
        ENNReal.ofReal (4 * Real.pi^2 * (∫ x in D, f v x)) :=
    the_actual_B2916_protected_test_is_the_same_normalized_signed_curvature b (s v) (L v) (G v)
      (d.z v) ν (hL v) (hSame v) (hLocal v) D hD hDP
  have hTrueInterior (v : B2904Index) (n : ℕ) : Ψ v n '' B2904P ⊆ U := by
    have hr := d.physical v (k v n-d.N v)
    rw [Nat.sub_add_cancel (hN v n)] at hr
    have hPUnit : B2904P ⊆ ClosedBall :=
      Metric.closedBall_subset_closedBall (by norm_num)
    exact (Set.image_mono hPUnit).trans hr.2.1.2.2
  have hPhys (v : B2904Index) (n : ℕ) (D : Set E4) (hDP : D ⊆ B2904P) :
      (∫ x in D, B2920WeightedOriginalChern (stageCurvature (s v n) x)) =
        ∫ x in Ψ v n '' D, B2920OriginalRawSignedAt A J row (k v n) x :=
    the_actual_stage_signed_integral_reads_the_same_original_physical_test b δ E Q C₃ C₆ Csec M
      U g A J e row y ρ d v (k v n) (hN v n) D hDP
  have hBound : ENNReal.ofReal minMass ≤ ν (B2916ProtectedBaseSet (d.z anchor)) :=
    (ENNReal.ofReal_le_ofReal hMass).trans_eq hAnchor.symm
  have hActualAnchor : ENNReal.ofReal minMass ≤
      ENNReal.ofReal (4 * Real.pi^2 * (∫ x in B2904P, f anchor x)) :=
    hBound.trans_eq (hTest anchor B2904P Metric.isClosed_closedBall.measurableSet Set.Subset.rfl)
  have hPair := the_retained_signed_anchor_has_its_true_positive_normalized_lower_bound
    hMin (by positivity : 0 < (4 * Real.pi^2 : ℝ)) hActualAnchor
  refine ⟨r,L,H,ν,hr,hN,hL,hSame,hSU,hOpp,hCoc,hCov,hGlobalPos,hCap,hFin,hBound,hPos,hLocal,hI,
    hTest,hLimit,hTrueInterior,hPhys,?_,hPair.1,hPair.2⟩
  intro v D hDP
  let κ := (volume : Measure E4).restrict B2904P
  let c := fun n x => B2920WeightedOriginalChern (stageCurvature (s v n) x)
  let cLim := fun x => B2920WeightedOriginalChern (actualCommonLimitCurvature b (L v) x)
  have hCL (n : ℕ) :
      (∫ x in D n, cLim x ∂κ) = 4 * Real.pi^2 * (∫ x in D n, f v x) := by
    have hR : κ.restrict (D n) = (volume : Measure E4).restrict (D n) :=
      Measure.restrict_restrict_of_subset (hDP n)
    change (∫ x, cLim x ∂κ.restrict (D n)) = _
    rw [hR]
    calc
      _ = ∫ x in D n, B2920WeightedOriginalChern (actualCommonLimitCurvature b (G v) x) :=
        integral_congr_ae (Eventually.of_forall fun x =>
          congrArg B2920WeightedOriginalChern (hSame v x))
      _ = _ := integral_const_mul _ _
  have hpR (n : ℕ) :
      (∫ x in D n, c n x ∂κ) = ∫ x in Ψ v n '' D n, B2920OriginalRawSignedAt A J row (k v n) x := by
    have hR : κ.restrict (D n) = (volume : Measure E4).restrict (D n) :=
      Measure.restrict_restrict_of_subset (hDP n)
    change (∫ x, c n x ∂κ.restrict (D n)) = _
    rw [hR]
    exact hPhys v n (D n) (hDP n)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hI v).2.2.1
  · intro n
    exact abs_nonneg _
  · intro n
    change |(∫ x in Ψ v n '' D n, B2920OriginalRawSignedAt A J row (k v n) x) -
      4 * Real.pi^2 * (∫ x in D n, f v x)| ≤ ∫ x, |c n x - cLim x| ∂κ
    exact (congrArg₂ (fun a b : ℝ => |a-b|) (hpR n).symm (hCL n).symm).trans_le
      ((hI v).2.2.2.2 n (D n))

def B2920SamePositiveChildSignedChernRead
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (δ E Q C₃ C₆ Csec M α cap : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ) : Prop :=
  ∃ d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ,
    ∃ C : Finset B2904Index, C.Nonempty ∧
      B2904P ⊆ ⋃ i ∈ C, Metric.ball (d.z i) (1/64) ∧
      ∀ (t : ℕ → ℕ), StrictMono t →
        ∃ (i j : B2904Index) (x : E4) (η : ℝ)
          (r q : ℕ → ℕ) (startC : B2904Index → ℕ)
          (G : B2904Index → NativeCoulombLimit B2904K m),
          let absolute := fun n => t (r (q n)) + C.sup d.N
          i ∈ C ∧ j ≠ i ∧ d.z j ≠ d.z i ∧ 0 < η ∧
          Metric.closedBall x η ⊆ B2907Overlap d.z i j ∧
          StrictMono r ∧ StrictMono q ∧ startC i = 0 ∧
          B2920SameOriginalNativeGlobalSignedRead b δ E Q C₃ C₆ Csec M (α/(C.card : ℝ)) cap
            U g A J e row y ρ d absolute startC G i

set_option maxHeartbeats 900000 in
theorem the_same_selected_child_energy_measure_has_its_original_signed_chart_read
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (δ E Q C₃ C₆ Csec M α cap : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (hα : 0 < α)
    (h : B2916SamePositiveChildGlobalEnergy b X δ E Q C₃ C₆ Csec M α cap U g A J e row y ρ) :
    B2920SamePositiveChildSignedChernRead b X δ E Q C₃ C₆ Csec M α cap U g A J e row y ρ := by
  obtain ⟨d,C,hC,hCover,hOrig⟩ := h
  refine ⟨d,C,hC,hCover,?_⟩
  intro t ht
  obtain ⟨i,j,x,η,r,q,startC,G,hi,hij,hzij,hη,hD,hr,hq,hStart,hSize,_hPos,hGlobal⟩ := hOrig t ht
  refine ⟨i,j,x,η,r,q,startC,G,hi,hij,hzij,hη,hD,hr,hq,hStart,?_⟩
  have hCpos : (0 : ℝ) < ↑C.card := by exact_mod_cast Finset.card_pos.mpr hC
  exact the_same_local_energy_measure_reads_the_actual_weak_signed_stages
    b δ E Q C₃ C₆ Csec M (α/(C.card : ℝ)) cap U g A J e row y ρ
    d (fun n => t (r (q n)) + C.sup d.N) startC G i (div_pos hα hCpos) hSize hGlobal



open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit (actualLargeWeakLogInverseDilation)
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD (B2895NativeRetainedChildRead)
open OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas (B2903ActualCountableChildStages)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
  (the_original_threshold_child_has_its_same_global_positive_finite_physical_energy)

set_option maxHeartbeats 1700000 in
/-- The original threshold selection, original weak Coulomb charts and existing
physical finite energy now read the same normalized signed Chern integrals on
each protected window, including moving measurable test portions. -/
theorem the_original_threshold_child_reads_its_same_normalized_signed_chern_measure :
∀
    (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (εg δg E Q C₃ C₆ Csec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < εg ∧ 0 < δg ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < Csec ∧
      ∀ (x₀ p : E4) (K₀ O U Kwin : Set E4) (θ : E4 → ℝ) (g : MetricField)
        (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
        (M E₀ d : ℝ) (source j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
        (physical : ℕ → Measure E4) (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4),
      let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
      let e := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
      Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
      g x₀ = 1 → Measurable g →
      (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
      (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
      (∀ x ∈ K₀, (g x).PosDef) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
      0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
      IsCompact Kwin → 0 < d → Metric.closedBall p d ⊆ interior Kwin →
      0 ≤ E₀ → (∀ n, (∫ x, e (source n) x) ≤ E₀) →
      StrictMono j → Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) → (∀ n, 0 < s n) →
      ENNReal.ofReal (εg^2/2) ≤ (Lpad : Measure E4) {p} → Tendsto pad atTop (𝓝 Lpad) →
      (∀ n, physical n = (volume : Measure E4).withDensity
        (fun x => ENNReal.ofReal (e (source (j n)) x))) →
      (∀ n, (pad n : Measure E4) =
        (Measure.map (actualLargeWeakLogInverseDilation (Y n) (s n)) (physical n)).restrict Kwin) →
      (∀ᶠ n in atTop, (fun x : E4 => Y n + s n • x) '' Kwin ⊆ U ∧
        ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
          (pad n : Measure E4) B = ENNReal.ofReal
            (∫ x in (fun x : E4 => Y n + s n • x) '' B, raw (j n) x)) →
      ∃ w : B2895NativeRetainedChildRead x₀ p Kwin U (εg^2/2) j Y s raw pad Lpad,
        let c := w.parameter
        let row := source ∘ c.physicalRow j
        let y := c.center Y s
        let ρ := c.scale s
        0 < c.retainedMass ∧ c.retainedMass < εg^2/2 ∧
        (∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8),
          (ρ n)^4 * e (row n) (c.chart Y s n x)) = c.retainedMass) ∧
        B2903ActualCountableChildStages b X εg δg E Q C₃ C₆ Csec M x₀ U g A J e row y ρ ∧
        B2920SamePositiveChildSignedChernRead b X δg E Q C₃ C₆ Csec M c.retainedMass E₀ U g A J e row y ρ := by
  intro m b
  obtain ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,hAtlas⟩ :=
    the_original_threshold_child_has_its_same_global_positive_finite_physical_energy m b
  refine ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,?_⟩
  intro x₀ p K₀ O U Kwin θ g A J M E₀ d source j Y s physical pad Lpad raw e
    hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
    hWeak hLp hM hForce hKwin hd hDisk hE₀ hCap hj hY hs hsPos hAtom hPadWeak hPhys hPad hRead
  obtain ⟨w,hα,hαδ,hInner,hCount,hSame⟩ :=
    hAtlas x₀ p K₀ O U Kwin θ g A J M E₀ d source j Y s physical pad Lpad
      hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
      hWeak hLp hM hForce hKwin hd hDisk hE₀ hCap hj hY hs hsPos hAtom hPadWeak hPhys hPad hRead
  refine ⟨w,hα,hαδ,hInner,hCount,?_⟩
  let c := w.parameter
  exact the_same_selected_child_energy_measure_has_its_original_signed_chart_read
    b X δg E Q C₃ C₆ Csec M c.retainedMass E₀ U g A J e
    (source ∘ c.physicalRow j) (c.center Y s) (c.scale s) hα hSame


end KnotHolonomy.ProofExecution20261113.OriginalThresholdChildReadsItsSameNormalizedSignedChernMeasure
