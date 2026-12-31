import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows

noncomputable section
open Set Filter Matrix MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalExhaustedStageTransitionsKeepTheirActualPhysicalFirstJets

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)

def ExpectedActualContinuousStageRepresentativesKeepTheirSameOverlapWeakJet : Prop :=
  ∀ (W : Set E4) (H H' : E4 → Matrix2) (D D' : Fin 4 → E4 → Matrix2)
    (Q : Fin 4 → Fin 4 → E4 → Matrix2),
    let μW : Measure E4 := volume.restrict W
    MatrixOverlapJet W H D Q → H' =ᵐ[μW] H → (∀ k, D' k =ᵐ[μW] D k) →
    MatrixOverlapJet W H' D' Q

def ExpectedActualStageOverlapContinuousReadsAreItsExactPhysicalFirstJets : Prop :=
  ∀ (U : Set E4) (φ : E4 ≃ₜ E4) (c : E4) (r : ℝ)
    (H G : E4 → Matrix2) (D P : Fin 4 → E4 → Matrix2)
    (Q : Fin 4 → Fin 4 → E4 → Matrix2),
    let W := φ ⁻¹' U
    let μU : Measure E4 := volume.restrict U
    IsOpen U → W ⊆ Ball → 0 < r →
    (∀ y : E4, φ.symm y = r⁻¹ • (y - c)) →
    Measure.QuasiMeasurePreserving φ volume volume →
    MatrixOverlapJet W H D Q →
    ContinuousOn G U → (∀ k, ContinuousOn (P k) U) →
    G =ᵐ[μU] (H ∘ φ.symm) → (∀ k, P k =ᵐ[μU] (D k ∘ φ.symm)) →
    MatrixOverlapJet W (G ∘ φ) (fun k => P k ∘ φ) Q ∧
    (∀ k x, x ∈ W → derivativeRow (G ∘ φ) k x = P k (φ x)) ∧
    ContDiffOn ℝ 1 G U ∧
    ∀ k x, x ∈ U → derivativeRow G k x = r⁻¹ • P k x


open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapWeakDerivative)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows
  (actualTransitionDerivative
    the_actual_four_matrix_rows_rebuild_their_real_continuous_derivative
    the_actual_weak_matrix_overlap_has_its_same_continuous_classical_first_jet)

private theorem overlap_weak_derivative_congr_ae {W : Set E4} {f f' D D' : E4 → Matrix2}
    {i : Fin 4}
    (hf : f' =ᵐ[(volume : Measure E4).restrict W] f)
    (hD : D' =ᵐ[(volume : Measure E4).restrict W] D)
    (h : overlapWeakDerivative W f D i) :
    overlapWeakDerivative W f' D' i := by
  intro test htest hCompact hSupport
  obtain ⟨hLeft, hRight, hIntegral⟩ := h test htest hCompact hSupport
  have hTestD : (fun x => test x • D' x) =ᵐ[(volume : Measure E4).restrict W]
      (fun x => test x • D x) :=
    hD.mono fun x hx => congrArg (fun M : Matrix2 => test x • M) hx
  have hTestF : (fun x => direction test i x • f' x) =ᵐ[(volume : Measure E4).restrict W]
      (fun x => direction test i x • f x) :=
    hf.mono fun x hx => congrArg (fun M : Matrix2 => direction test i x • M) hx
  refine ⟨(integrable_congr (hTestD.mono fun _ hx => congrArg norm hx)).2 hLeft,
    (integrable_congr (hTestF.mono fun _ hx => congrArg norm hx)).2 hRight, ?_⟩
  rw [integral_congr_ae hTestD, integral_congr_ae hTestF]
  exact hIntegral

theorem the_actual_continuous_stage_representatives_keep_their_same_overlap_weak_jet :
    ExpectedActualContinuousStageRepresentativesKeepTheirSameOverlapWeakJet := by
  intro W H H' D D' Q μW hJet hH hD
  refine ⟨(memLp_congr_ae hH).2 hJet.1, ?_, ?_⟩
  · intro k
    obtain ⟨hLp, hWeak⟩ := hJet.2.1 k
    exact ⟨(memLp_congr_ae (hD k)).2 hLp, overlap_weak_derivative_congr_ae hH (hD k) hWeak⟩
  · intro j k
    obtain ⟨hLp, hWeak⟩ := hJet.2.2 j k
    exact ⟨hLp, overlap_weak_derivative_congr_ae (hD k) EventuallyEq.rfl hWeak⟩

theorem the_actual_stage_overlap_continuous_reads_are_its_exact_physical_first_jets :
    ExpectedActualStageOverlapContinuousReadsAreItsExactPhysicalFirstJets := by
  intro U φ c r H G D P Q W μU hU hBall _hr hInv hPres hJet hG hP hGae hPae
  have hW : IsOpen W := hU.preimage φ.continuous
  have hRestrict : Measure.QuasiMeasurePreserving (φ : E4 → E4)
      ((volume : Measure E4).restrict W) μU := by
    refine ⟨hPres.measurable, ?_⟩
    change ((volume : Measure E4).restrict (φ ⁻¹' U)).map φ ≪ volume.restrict U
    rw [← Measure.restrict_map hPres.measurable hU.measurableSet]
    exact hPres.absolutelyContinuous.restrict U
  have pullBack {f g : E4 → Matrix2} (hfg : f =ᵐ[μU] (g ∘ φ.symm)) :
      f ∘ φ =ᵐ[(volume : Measure E4).restrict W] g := by
    filter_upwards [hRestrict.ae_eq_comp hfg] with x hx
    simpa only [Function.comp_apply, φ.symm_apply_apply] using hx
  have hActualJet : MatrixOverlapJet W (G ∘ φ) (fun k => P k ∘ φ) Q :=
    the_actual_continuous_stage_representatives_keep_their_same_overlap_weak_jet
      W H (G ∘ φ) D (fun k => P k ∘ φ) Q hJet (pullBack hGae) (fun k => pullBack (hPae k))
  obtain ⟨hDerivative, hRows, hSmooth⟩ :=
    the_actual_weak_matrix_overlap_has_its_same_continuous_classical_first_jet
      W (G ∘ φ) (fun k => P k ∘ φ) Q hW hBall
      (hG.comp φ.continuous.continuousOn (fun _ hx => hx))
      (fun k => (hP k).comp φ.continuous.continuousOn (fun _ hx => hx)) hActualJet
  have hMapsBack : MapsTo (φ.symm : E4 → E4) U W := by
    intro x hx
    change φ (φ.symm x) ∈ U
    rw [φ.apply_symm_apply]
    exact hx
  have hAffine : (φ.symm : E4 → E4) = fun x => r⁻¹ • (x - c) := funext hInv
  have hAffineSmooth : ContDiff ℝ 1 (φ.symm : E4 → E4) := by
    rw [hAffine]
    exact (contDiff_id.sub contDiff_const).const_smul r⁻¹
  have hRestore : (G ∘ φ) ∘ φ.symm = G := by
    funext x
    exact congrArg G (φ.apply_symm_apply x)
  refine ⟨hActualJet, hRows, ?_, ?_⟩
  · rw [← hRestore]
    exact hSmooth.comp hAffineSmooth.contDiffOn hMapsBack
  · intro k x hx
    have hInvDerivative : HasFDerivAt (φ.symm : E4 → E4)
        (r⁻¹ • ContinuousLinearMap.id ℝ E4) x := by
      rw [hAffine]
      exact ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c).const_smul r⁻¹
    have hPhysical := (hDerivative (φ.symm x) (hMapsBack hx)).comp x hInvDerivative
    rw [hRestore] at hPhysical
    unfold derivativeRow
    rw [hPhysical.fderiv]
    change actualTransitionDerivative (fun l => P l (φ (φ.symm x)))
      (r⁻¹ • (S4StereographicMetric.basis k)) = r⁻¹ • P k x
    rw [map_smul, the_actual_four_matrix_rows_rebuild_their_real_continuous_derivative.1,
      φ.apply_symm_apply]

end KnotHolonomy.ProofExecution20261113.OriginalExhaustedStageTransitionsKeepTheirActualPhysicalFirstJets
