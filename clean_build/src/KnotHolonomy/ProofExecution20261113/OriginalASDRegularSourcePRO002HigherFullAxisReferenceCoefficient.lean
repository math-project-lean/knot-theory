import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisCovariantRow
import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients

noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open scoped Topology ContDiff Manifold InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisReferenceCoefficient
universe u

open private Hilb hbr h0 h1 h2 hilbertBracketCoordinates hilbertExt hilbertAxes modelIso
  colorBracketAxis from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients

private theorem literal_hilbert_skew_map_is_inner (D : Hilb →L[ℝ] Hilb)
    (hD : ∀ v w : Hilb, inner ℝ (D v) w + inner ℝ v (D w) = 0) :
    ∃ p : Hilb, ∀ v : Hilb, D v = hbr p v := by
  let X := D h0
  let Y := D h1
  let Z := D h2
  have h00 : inner ℝ X h0 + inner ℝ h0 X = 0 := hD h0 h0
  have h11 : inner ℝ Y h1 + inner ℝ h1 Y = 0 := hD h1 h1
  have h22 : inner ℝ Z h2 + inner ℝ h2 Z = 0 := hD h2 h2
  have h01 : inner ℝ X h1 + inner ℝ h0 Y = 0 := hD h0 h1
  have h02 : inner ℝ X h2 + inner ℝ h0 Z = 0 := hD h0 h2
  have h12 : inner ℝ Y h2 + inner ℝ h1 Z = 0 := hD h1 h2
  norm_num [WithLp.prod_inner_apply,Real.inner_apply,Complex.inner,
    h0,h1,h2,SU2HilbertTrace.diagonal,SU2HilbertTrace.root,Complex.mul_re,Complex.mul_im]
    at h00 h11 h22 h01 h02 h12
  let p : Hilb := WithLp.toLp 2
    (Y.snd.im / 2, ((-X.snd.im / 2 : ℝ) : ℂ) + ((X.snd.re / 2 : ℝ) : ℂ) * Complex.I)
  have hX : X = hbr p h0 := by
    apply hilbertExt <;>
      simp [hilbertBracketCoordinates,h0,SU2HilbertTrace.diagonal,p,Complex.mul_re,Complex.mul_im] <;>
      linarith
  have hY : Y = hbr p h1 := by
    apply hilbertExt <;>
      simp [hilbertBracketCoordinates,h1,SU2HilbertTrace.root,p,Complex.mul_re,Complex.mul_im] <;>
      linarith
  have hZ : Z = hbr p h2 := by
    apply hilbertExt <;>
      simp [hilbertBracketCoordinates,h2,SU2HilbertTrace.root,p,Complex.mul_re,Complex.mul_im] <;>
      linarith
  have hp0 : D h0 = SU2HilbertTrace.bracketCoordinates p h0 := hX
  have hp1 : D h1 = SU2HilbertTrace.bracketCoordinates p h1 := hY
  have hp2 : D h2 = SU2HilbertTrace.bracketCoordinates p h2 := hZ
  refine ⟨p,fun v => ?_⟩
  change D v = SU2HilbertTrace.bracketCoordinates p v
  rw [← SU2HilbertTrace.adjoint_eq_bracketCoordinates,hilbertAxes v]
  simp only [map_add,map_smul,SU2HilbertTrace.adjoint_eq_bracketCoordinates,hp0,hp1,hp2]

/-- A skew endomorphism of the literal original adjoint model is recovered
by the already retained fixed adjoint-coefficient recovery map. -/
theorem same_original_model_skew_map_is_its_recovered_adjoint_action
    (D : ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (hD : ∀ v w : ASDAdjoint.AdjointModel, inner ℝ (D v) w + inner ℝ v (D w) = 0) :
    D = originalModelCommutatorBilinear (originalModelAdjointCoefficientRecovery D) := by
  let F := modelIso.toContinuousLinearMap.comp (D.comp modelIso.symm.toContinuousLinearMap)
  have hF (v w : Hilb) : inner ℝ (F v) w + inner ℝ v (F w) = 0 := by
    have h := hD (modelIso.symm v) (modelIso.symm w)
    rw [← modelIso.inner_map_map (D (modelIso.symm v)) (modelIso.symm w),
      ← modelIso.inner_map_map (modelIso.symm v) (D (modelIso.symm w))] at h
    change inner ℝ (modelIso (D (modelIso.symm v))) w +
      inner ℝ v (modelIso (D (modelIso.symm w))) = 0
    simpa only [LinearIsometryEquiv.apply_symm_apply] using h
  obtain ⟨p,hp⟩ := literal_hilbert_skew_map_is_inner F hF
  have hBr (v w : ASDAdjoint.AdjointModel) :
      modelIso (originalModelCommutatorBilinear v w) = hbr (modelIso v) (modelIso w) :=
    original_literal_model_identification_preserves_commutator
      AdjointModelIdentification.modelIdentification v w
  have hInner : D = originalModelCommutatorBilinear (modelIso.symm p) := by
    apply ContinuousLinearMap.ext
    intro v
    apply modelIso.injective
    have h := hp (modelIso v)
    change modelIso (D (modelIso.symm (modelIso v))) = _ at h
    rw [LinearIsometryEquiv.symm_apply_apply] at h
    rwa [hBr,LinearIsometryEquiv.apply_symm_apply]
  rw [hInner]
  have hRecover := original_model_adjoint_coefficient_recovery_value
    AdjointModelIdentification.modelIdentification (modelIso.symm p)
  change originalModelAdjointCoefficientRecovery
    (originalModelCommutatorBilinear (modelIso.symm p)) = modelIso.symm p at hRecover
  rw [hRecover]

/-- The same actual smooth reference connection on the original full-axis
chart has its literal smooth su(2) coefficient and the same three-color
structure constants. This is derived from the skew field already in its
CoverConnectionCondition, including at the normal axis. -/
theorem same_actual_full_axis_reference_connection_has_its_smooth_original_adjoint_coefficient
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk)
      (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      ASDAdjoint.CoverConnectionCondition S.bundle (S.atlas.charts s) S.adjoint
        S.reference.val.val S.nativeAdjoint B →
      let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
      let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      ∀ hColor : Module.finrank ℝ ASDAdjoint.AdjointModel = 3,
      let idx := fun i : Fin 3 => Fin.cast hColor.symm i
      let kappa := fun i j l : Fin 3 =>
        b.repr (originalModelCommutatorBilinear (b (idx j)) (b (idx l))) (idx i)
      ∃ (A : Model 4 → Fin 4 → ASDAdjoint.AdjointModel)
        (coeff : Model 4 → Fin 3 → Fin 4 → ℝ),
        ContDiffOn ℝ ∞ A U ∧ ContDiffOn ℝ ∞ coeff U ∧
        (∀ z ∈ U, ∀ j : Fin 4, B z (EuclideanSpace.single j 1) =
          originalModelCommutatorBilinear (A z j)) ∧
        (∀ z (i : Fin 3) (j : Fin 4), coeff z i j = b.repr (A z j) (idx i)) ∧
        ∀ z ∈ U, ∀ (j : Fin 4) (i l : Fin 3),
          b.repr (B z (EuclideanSpace.single j 1) (b (idx l))) (idx i) =
            ∑ c : Fin 3, kappa i c l * coeff z c j := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s B hB U b hColor idx kappa
  let A := fun (z : Model 4) (j : Fin 4) =>
    originalModelAdjointCoefficientRecovery (B z (EuclideanSpace.single j 1))
  let coeff := fun (z : Model 4) (i : Fin 3) (j : Fin 4) => b.repr (A z j) (idx i)
  have hASmooth (j : Fin 4) : ContDiffOn ℝ ∞ (fun z => A z j) U :=
    originalModelAdjointCoefficientRecovery.contDiff.comp_contDiffOn
      (hB.1.clm_apply contDiffOn_const)
  have hCoeff : ContDiffOn ℝ ∞ coeff U := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    exact ((PiLp.proj 2 _ (idx i)).contDiff.comp b.repr.toContinuousLinearMap.contDiff).comp_contDiffOn
      (hASmooth j)
  have hValue (z : Model 4) (hz : z ∈ U) (j : Fin 4) :
      B z (EuclideanSpace.single j 1) = originalModelCommutatorBilinear (A z j) :=
    same_original_model_skew_map_is_its_recovered_adjoint_action _
      (hB.2.1 z hz (EuclideanSpace.single j 1))
  refine ⟨A,coeff,contDiffOn_pi.mpr hASmooth,hCoeff,hValue,fun _ _ _ => rfl,?_⟩
  intro z hz j i l
  rw [hValue z hz j]
  exact colorBracketAxis hColor b (A z j) i l

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisReferenceCoefficient
