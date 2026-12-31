import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasAndStagesKeepTheirActualNativeASDLimits

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothNativeASDWindowHasItsActualClassicalCurvature

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (WeakFirstJet derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)

def ExpectedActualSmoothNativeASDWindowHasItsSameClassicalCurvature : Prop :=
  ∀ (U K W : Set E4) (Bl : Fin 4 → E4 → Matrix2)
    (Jc : Fin 4 → Fin 4 → E4 → Matrix2) (Fc : ℕ → Fin 4 → Fin 4 → E4 → Matrix2),
    let μ := (volume : Measure E4).restrict W
    let Jcl := fun d l => derivativeRow (Bl l) d
    let Fcl := nativeMatrixCurvature Bl Jcl
    IsOpen U → IsCompact K → K ⊆ U → IsOpen W → W ⊆ K →
    (∀ l, ContDiffOn ℝ ∞ (Bl l) U) →
    (∀ l, WeakFirstJet W (Bl l) (fun d => Jc d l)) →
    (∀ᵐ x ∂μ, ∀ p,
      nativeMatrixCurvature Bl Jc (ASDGeometry.pairFirst p) (ASDGeometry.pairSecond p) x +
        nativeMatrixCurvature Bl Jc
          (ASDGeometry.pairFirst (ASDGeometry.complementaryPair p))
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair p)) x = 0) →
    (∀ n l d, MemLp (Fc n l d) 2 μ) →
    (∀ l d, MemLp (nativeMatrixCurvature Bl Jc l d) 2 μ) →
    (∀ l d, Tendsto (fun n => eLpNorm
      (fun x => Fc n l d x - nativeMatrixCurvature Bl Jc l d x) 2 μ) atTop (𝓝 0)) →
    (¬ (∀ᵐ x ∂μ, ∀ l d, nativeMatrixCurvature Bl Jc l d x = 0)) →
    (∀ᵐ x ∂μ, ∀ d l, Jcl d l x = Jc d l x) ∧
    (∀ l d, ContDiffOn ℝ ∞ (Fcl l d) U ∧ MemLp (Fcl l d) 2 μ) ∧
    (∀ x ∈ W, ∀ p,
      Fcl (ASDGeometry.pairFirst p) (ASDGeometry.pairSecond p) x +
        Fcl (ASDGeometry.pairFirst (ASDGeometry.complementaryPair p))
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair p)) x = 0) ∧
    (∀ l d, Tendsto (fun n => eLpNorm (fun x => Fc n l d x - Fcl l d x) 2 μ) atTop (𝓝 0)) ∧
    ∃ x ∈ W, ∃ l d, Fcl l d x ≠ 0


open OriginalWeakPolarComparisonCarriesItsActualSobolevJets
  (StrongSixOn SmoothFirstApproximation the_actual_smooth_approximants_keep_their_same_first_weak_jet)

private theorem classical_row_contDiff {U : Set E4} {f : E4 → Matrix2}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (d : Fin 4) :
    ContDiffOn ℝ ∞ (derivativeRow f d) U :=
  (hf.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const

private theorem compact_window_memLp_six {K W : Set E4} {f : E4 → Matrix2}
    (hK : IsCompact K) (hW : IsOpen W) (hWK : W ⊆ K) (hf : ContinuousOn f K) :
    MemLp f 6 ((volume : Measure E4).restrict W) := by
  let : IsFiniteMeasure ((volume : Measure E4).restrict W) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hWK).trans_lt hK.measure_lt_top⟩
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hf.norm).bddAbove
  refine MemLp.of_bound ((hf.mono hWK).aestronglyMeasurable hW.measurableSet) M ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hW.measurableSet] with x hx
  exact hM ⟨x, hWK hx, rfl⟩

private theorem constant_strong_six {W : Set E4} {f : E4 → Matrix2}
    (hf : MemLp f 6 ((volume : Measure E4).restrict W)) :
    StrongSixOn W (fun _ => f) f := by
  refine ⟨fun _ => hf, hf, ?_⟩
  simp only [sub_self]
  change Tendsto (fun _ : ℕ => eLpNorm (0 : E4 → Matrix2) 6 (volume.restrict W)) atTop (𝓝 0)
  simpa only [eLpNorm_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

private theorem same_weak_directional_values {W : Set E4} {f : E4 → Matrix2}
    {D J : Fin 4 → E4 → Matrix2} (hW : IsOpen W) (hD : WeakFirstJet W f D)
    (hJ : WeakFirstJet W f J) (d : Fin 4)
    [IsFiniteMeasure ((volume : Measure E4).restrict W)] :
    D d =ᵐ[(volume : Measure E4).restrict W] J d := by
  let μ : Measure E4 := volume.restrict W
  have hInt : Integrable (fun x => D d x - J d x) μ :=
    ((hD.2 d).1.integrable (by norm_num)).sub ((hJ.2 d).1.integrable (by norm_num))
  have hZero : ∀ᵐ x ∂μ, x ∈ W → D d x - J d x = 0 := by
    apply hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hInt.locallyIntegrable.locallyIntegrableOn W)
    intro φ hφ hφCompact hφW
    obtain ⟨hDφ, _, hDtest⟩ := (hD.2 d).2 φ hφ hφCompact hφW
    obtain ⟨hJφ, _, hJtest⟩ := (hJ.2 d).2 φ hφ hφCompact hφW
    simp_rw [smul_sub]
    rw [integral_sub hDφ hJφ, hDtest, hJtest, sub_self]
  filter_upwards [hZero, ae_restrict_mem (μ := (volume : Measure E4)) hW.measurableSet] with x hx hxW
  exact sub_eq_zero.mp (hx hxW)

theorem the_actual_smooth_native_asd_window_has_its_same_classical_curvature :
    ExpectedActualSmoothNativeASDWindowHasItsSameClassicalCurvature := by
  intro U K W Bl Jc Fc μ Jcl Fcl hU hK hKU hW hWK hBl hWeak hASD _ hCurvLp hLimit hNonflat
  have hWU := hWK.trans hKU
  let : IsFiniteMeasure ((volume : Measure E4).restrict W) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hWK).trans_lt hK.measure_lt_top⟩
  have hJcl (d l : Fin 4) : ContDiffOn ℝ ∞ (Jcl d l) U :=
    classical_row_contDiff hU (hBl l) d
  have hClassicalWeak (l : Fin 4) : WeakFirstJet W (Bl l) (fun d => Jcl d l) := by
    apply the_actual_smooth_approximants_keep_their_same_first_weak_jet
      Matrix2 W (fun _ => Bl l) (Bl l) (fun d => Jcl d l) hW
    refine ⟨fun _ => (hBl l).mono hWU, ?_, constant_strong_six (hWeak l).1, ?_⟩
    · exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
        Eventually.of_forall fun _ _ _ => by simpa using hε
    · intro d
      exact constant_strong_six (compact_window_memLp_six hK hW hWK
        ((hJcl d l).continuousOn.mono hKU))
  have hJetEq : ∀ᵐ x ∂μ, ∀ d l, Jcl d l x = Jc d l x := by
    refine ae_all_iff.mpr fun d => ae_all_iff.mpr fun l => ?_
    exact same_weak_directional_values hW (hClassicalWeak l) (hWeak l) d
  have hCurvEq : ∀ᵐ x ∂μ, ∀ l d, Fcl l d x = nativeMatrixCurvature Bl Jc l d x := by
    filter_upwards [hJetEq] with x hx l d
    change Jcl l d x - Jcl d l x + (Bl l x * Bl d x - Bl d x * Bl l x) =
      Jc l d x - Jc d l x + (Bl l x * Bl d x - Bl d x * Bl l x)
    rw [hx l d, hx d l]
  have hFcl (l d : Fin 4) : ContDiffOn ℝ ∞ (Fcl l d) U :=
    ((hJcl l d).sub (hJcl d l)).add (((hBl l).mul (hBl d)).sub ((hBl d).mul (hBl l)))
  refine ⟨hJetEq, ?_, ?_, ?_, ?_⟩
  · intro l d
    exact ⟨hFcl l d, (memLp_congr_ae (hCurvEq.mono fun _ hx => hx l d)).mpr (hCurvLp l d)⟩
  · intro x hx p
    let a := ASDGeometry.pairFirst p
    let b := ASDGeometry.pairSecond p
    let c := ASDGeometry.pairFirst (ASDGeometry.complementaryPair p)
    let e := ASDGeometry.pairSecond (ASDGeometry.complementaryPair p)
    have hAE : (fun y => Fcl a b y + Fcl c e y) =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [hCurvEq, hASD] with y hEq hRow
      rw [hEq a b, hEq c e]
      exact hRow p
    exact Measure.eqOn_open_of_ae_eq hAE hW
      (((hFcl a b).continuousOn.add (hFcl c e).continuousOn).mono hWU) continuousOn_const hx
  · intro l d
    refine (hLimit l d).congr' (Eventually.of_forall fun n => ?_)
    exact eLpNorm_congr_ae (hCurvEq.mono fun x hx =>
      congrArg (fun F => Fc n l d x - F) (hx l d).symm)
  · by_contra! hFlat
    apply hNonflat
    filter_upwards [hCurvEq, ae_restrict_mem (μ := (volume : Measure E4)) hW.measurableSet] with x hx hxW l d
    exact (hx l d).symm.trans (hFlat x hxW l d)


end KnotHolonomy.ProofExecution20261113.OriginalSmoothNativeASDWindowHasItsActualClassicalCurvature
