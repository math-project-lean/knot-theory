import KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet
import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets

noncomputable section

open Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalInfinityComparisonGaugeHasItsActualWeakRow

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 Ball μ)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)

local instance : ContinuousENorm Matrix2 := SeminormedAddGroup.toContinuousENorm

def ExpectedWholeB2582 : Prop :=
  ∀ (W : Set E4) (χ : E4 → ℝ) (v : GaugeSecondJet) (U H : E4 → SU2)
    (raw before after : Fin 4 → E4 → V),
    IsOpen W → W ⊆ Ball → ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ W →
    weakMatrixSecond v →
    ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
    ContDiffOn ℝ ∞ (fun x : E4 => (H x : Matrix2)) W →
    (∀ᵐ x ∂μ, ∀ i, v.2.1 i x =
      (U x : Matrix2) * matrixRead (before i x) - matrixRead (after i x) * (U x : Matrix2)) →
    (∀ i x, x ∈ W →
      derivativeRow (fun y => (H y : Matrix2)) i x =
        (H x : Matrix2) * matrixRead (raw i x) - matrixRead (before i x) * (H x : Matrix2)) →
    let compare := fun x : E4 => (U x : Matrix2) * (H x : Matrix2)
    let cut := fun x : E4 => χ x • compare x
    let D := fun i x => direction χ i x • compare x +
      χ x • (compare x * matrixRead (raw i x) - matrixRead (after i x) * compare x)
    ∀ i (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ball →
      Integrable (fun x => φ x • D i x) μ ∧
      Integrable (fun x => direction φ i x • cut x) μ ∧
      (∫ x, φ x • D i x ∂μ) = -(∫ x, direction φ i x • cut x ∂μ)

open Filter
open scoped _root_.Topology ENNReal

open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapWeakDerivative the_actual_weak_gauges_restrict_to_their_original_overlap
    the_actual_weak_matrix_star_keeps_its_transposed_derivative)
open private matrix_test_ibp integral_star_comm memLp_star
  direction_continuous direction_hasCompactSupport direction_tsupport_subset
  memLp_matrix_mul_left_top memLp_matrix_mul_right_top memLp_matrix_mul_top from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

private theorem cutoff_matrix_contDiff {W : Set E4} {χ : E4 → ℝ} {H : E4 → Matrix2}
    (hW : IsOpen W) (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ W)
    (hH : ContDiffOn ℝ ∞ H W) : ContDiff ℝ ∞ (fun x => χ x • H x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ W
  · exact hχ.contDiffAt.smul (hH.contDiffAt (hW.mem_nhds hx))
  · have hx' : x ∈ (tsupport χ)ᶜ := fun h => hx (hs h)
    have hZero : (fun y => χ y • H y) =ᶠ[𝓝 x] (fun _ => (0 : Matrix2)) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx'] with y hy
      simp only [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hZero

private theorem direction_smul_at {χ : E4 → ℝ} {H : E4 → Matrix2} {x : E4}
    (hχ : DifferentiableAt ℝ χ x) (hH : DifferentiableAt ℝ H x) (i : Fin 4) :
    direction (fun y => χ y • H y) i x =
      direction χ i x • H x + χ x • direction H i x := by
  simp only [direction, fderiv_fun_smul hχ hH, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply]
  exact add_comm _ _

private theorem right_matrix_test {u P : E4 → Matrix2} {i : Fin 4}
    (hu : MemLp u ⊤ μ) (hP : MemLp P 2 μ) (hWeak : overlapWeakDerivative Ball u P i)
    {Ψ : E4 → Matrix2} (hΨ : ContDiff ℝ ∞ Ψ) (hcs : HasCompactSupport Ψ)
    (hΨB : tsupport Ψ ⊆ Ball) :
    (∫ x, P x * Ψ x ∂μ) = -(∫ x, u x * direction Ψ i x ∂μ) := by
  have hStarSmooth : ContDiff ℝ ∞ (fun x => star (Ψ x)) :=
    (starL' ℝ : Matrix2 ≃L[ℝ] Matrix2).toContinuousLinearMap.contDiff.comp hΨ
  have hStarCompact : HasCompactSupport (fun x => star (Ψ x)) :=
    hcs.comp_left (star_zero Matrix2)
  have hStarSupp : tsupport (fun x => star (Ψ x)) ⊆ Ball :=
    (tsupport_comp_subset (star_zero Matrix2) Ψ).trans hΨB
  have hStarRow : overlapWeakDerivative Ball (fun x => star (u x)) (fun x => star (P x)) i :=
    the_actual_weak_matrix_star_keeps_its_transposed_derivative Ball u P i hWeak
  have hLeft :
      (∫ x, star (Ψ x) * star (P x) ∂μ) =
        -(∫ x, direction (fun y => star (Ψ y)) i x * star (u x) ∂μ) :=
    matrix_test_ibp (O := Ball) Subset.rfl (memLp_star hu) (memLp_star hP) hStarRow
      hStarSmooth hStarCompact hStarSupp
  have hStarDirection (x : E4) :
      direction (fun y => star (Ψ y)) i x = star (direction Ψ i x) :=
    DFunLike.congr_fun fderiv_star (S4StereographicMetric.basis i)
  have hRight :
      (∫ x, star (P x * Ψ x) ∂μ) = -(∫ x, star (u x * direction Ψ i x) ∂μ) := by
    simpa only [hStarDirection, star_mul] using hLeft
  rw [integral_star_comm, integral_star_comm, ← star_neg] at hRight
  exact star_injective hRight

set_option maxHeartbeats 1600000 in
theorem the_same_infinity_comparison_gauge_has_its_actual_weak_row :
    ExpectedWholeB2582 := by
  intro W χ v U H raw before after hW hWB hχ hχc hχW hWeak hUV hH hUrow hHrow
    compare cut D i φ hφ hφc _hφB
  obtain ⟨hUTop, hRows⟩ :=
    the_actual_weak_gauges_restrict_to_their_original_overlap Ball v U
      Metric.isOpen_ball Subset.rfl hWeak hUV
  let u : E4 → Matrix2 := fun x => (U x : Matrix2)
  let P : E4 → Matrix2 := fun x => v.2.1 i x
  let F : E4 → Matrix2 := fun x => χ x • (H x : Matrix2)
  have hF : ContDiff ℝ ∞ F := cutoff_matrix_contDiff hW hχ hχW hH
  have hFS : tsupport F ⊆ tsupport χ := tsupport_smul_subset_left χ _
  have hFc : HasCompactSupport F := hχc.isCompact.of_isClosed_subset (isClosed_tsupport F) hFS
  have hFB : tsupport F ⊆ Ball := hFS.trans (hχW.trans hWB)
  let Ψ : E4 → Matrix2 := fun x => φ x • F x
  have hΨ : ContDiff ℝ ∞ Ψ := hφ.smul hF
  have hΨS : tsupport Ψ ⊆ tsupport F := tsupport_smul_subset_right φ F
  have hΨc : HasCompactSupport Ψ := hFc.isCompact.of_isClosed_subset (isClosed_tsupport Ψ) hΨS
  have hIBP : (∫ x, P x * Ψ x ∂μ) = -(∫ x, u x * direction Ψ i x ∂μ) :=
    right_matrix_test hUTop (hRows i).1 (hRows i).2 hΨ hΨc (hΨS.trans hFB)
  let : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hFTop : MemLp F ⊤ μ := hF.continuous.memLp_top_of_hasCompactSupport hFc μ
  have hDFTop : MemLp (direction F i) ⊤ μ :=
    (direction_continuous hF i).memLp_top_of_hasCompactSupport (direction_hasCompactSupport hFc i) μ
  have hφTop : MemLp φ ⊤ μ := hφ.continuous.memLp_top_of_hasCompactSupport hφc μ
  have hDφTop : MemLp (direction φ i) ⊤ μ :=
    (direction_continuous hφ i).memLp_top_of_hasCompactSupport (direction_hasCompactSupport hφc i) μ
  let a : E4 → Matrix2 := fun x => φ x • (P x * F x)
  let b : E4 → Matrix2 := fun x => φ x • (u x * direction F i x)
  let c : E4 → Matrix2 := fun x => direction φ i x • (u x * F x)
  have ha₂ : MemLp a 2 μ := hφTop.smul (memLp_matrix_mul_right_top (hRows i).1 hFTop)
  have ha : Integrable a μ := ha₂.integrable (by norm_num)
  have hb : Integrable b μ :=
    (hφTop.smul (memLp_matrix_mul_top hUTop hDFTop)).integrable le_top
  have hc : Integrable c μ :=
    (hDφTop.smul (memLp_matrix_mul_top hUTop hFTop)).integrable le_top
  have hLeft : (fun x => P x * Ψ x) = a := by
    funext x
    exact Matrix.mul_smul _ _ _
  have hRight : (fun x => u x * direction Ψ i x) = fun x => c x + b x := by
    funext x
    rw [direction_smul_at (hφ.differentiable (by simp) x) (hF.differentiable (by simp) x)]
    simp only [Matrix.mul_add, Matrix.mul_smul, c, b]
  rw [hLeft, hRight, integral_add hc hb] at hIBP
  have hIntegrated : (∫ x, a x + b x ∂μ) = -(∫ x, c x ∂μ) := by
    rw [integral_add ha hb, hIBP]
    abel
  have hCut (x : E4) : u x * F x = cut x := Matrix.mul_smul _ _ _
  have hProductRow : ∀ᵐ x ∂μ, P x * F x + u x * direction F i x = D i x := by
    filter_upwards [hUrow] with x hx
    by_cases hxW : x ∈ W
    · have hDiff : DifferentiableAt ℝ (fun y => (H y : Matrix2)) x :=
        (hH.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by simp)
      have hDir : direction F i x =
          direction χ i x • (H x : Matrix2) + χ x • derivativeRow (fun y => (H y : Matrix2)) i x :=
        direction_smul_at (hχ.differentiable (by simp) x) hDiff i
      have hP : P x = u x * matrixRead (before i x) - matrixRead (after i x) * u x := hx i
      have hCancel :
          (u x * matrixRead (before i x) - matrixRead (after i x) * u x) * (H x : Matrix2) +
            u x * ((H x : Matrix2) * matrixRead (raw i x) - matrixRead (before i x) * (H x : Matrix2)) =
            (u x * (H x : Matrix2)) * matrixRead (raw i x) -
              matrixRead (after i x) * (u x * (H x : Matrix2)) := by
        noncomm_ring
      calc
        _ = direction χ i x • (u x * (H x : Matrix2)) +
            χ x • ((u x * matrixRead (before i x) - matrixRead (after i x) * u x) * (H x : Matrix2) +
              u x * ((H x : Matrix2) * matrixRead (raw i x) - matrixRead (before i x) * (H x : Matrix2))) := by
          rw [hP, hDir, hHrow i x hxW]
          simp only [F, Matrix.mul_smul, Matrix.mul_add, smul_add]
          abel
        _ = _ := congrArg (fun z : Matrix2 => direction χ i x • (u x * (H x : Matrix2)) + χ x • z) hCancel
    · have hχZero : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxW (hχW h))
      have hDχZero : direction χ i x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hxW (hχW (direction_tsupport_subset i h)))
      have hDFZero : direction F i x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hxW (hχW (hFS (direction_tsupport_subset i h))))
      simp only [F, D, hχZero, hDχZero, hDFZero, zero_smul, mul_zero, add_zero]
  have hReadD : (fun x => a x + b x) =ᵐ[μ] fun x => φ x • D i x :=
    hProductRow.mono fun x hx => by
      change φ x • (P x * F x) + φ x • (u x * direction F i x) = _
      rw [← smul_add, hx]
  have hReadCut : c = fun x => direction φ i x • cut x := by
    funext x
    change direction φ i x • (u x * F x) = _
    rw [hCut]
  have hSum : Integrable (a + b) μ := by
    refine ⟨ha.aestronglyMeasurable.add hb.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖(a + b) x‖ₑ ∂μ) < ⊤
    calc
      _ ≤ ∫⁻ x, ‖a x‖ₑ + ‖b x‖ₑ ∂μ := lintegral_mono fun x => by
        change (↑‖a x + b x‖₊ : ℝ≥0∞) ≤ ↑‖a x‖₊ + ↑‖b x‖₊
        exact_mod_cast nnnorm_add_le (a x) (b x)
      _ = (∫⁻ x, ‖a x‖ₑ ∂μ) + (∫⁻ x, ‖b x‖ₑ ∂μ) :=
        lintegral_add_left'
          (((continuous_enorm : Continuous (fun X : Matrix2 => ‖X‖ₑ)).comp_aestronglyMeasurable
            ha.aestronglyMeasurable).aemeasurable) _
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨ha.hasFiniteIntegral, hb.hasFiniteIntegral⟩
  have hIntD : Integrable (fun x => φ x • D i x) μ := (integrable_congr hReadD).mp hSum
  refine ⟨hIntD, hReadCut ▸ hc, ?_⟩
  rw [← integral_congr_ae hReadD, ← hReadCut]
  exact hIntegrated

end KnotHolonomy.ProofExecution20261113.OriginalInfinityComparisonGaugeHasItsActualWeakRow
