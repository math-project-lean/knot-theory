import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCenteredComplexReadoutWeakJet

open MeasureTheory Set Complex Function
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators ENNReal _root_.Topology InnerProductSpace ContDiff

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B500:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "CENTERED_BUMP_START"

private theorem smooth_plateau (r : ℝ) (hr : 0 < r) :
    ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ∀ y ∈ Metric.closedBall (0 : E4) r, χ y = 1 ∧
        ∀ i : Fin 4, fderiv ℝ χ y (basis i) = 0 := by
  let bump : ContDiffBump (0 : E4) :=
    ⟨r + 1, r + 2, by linarith, by linarith⟩
  refine ⟨bump, bump.contDiff, bump.hasCompactSupport, ?_⟩
  intro y hy
  have hyBall : y ∈ Metric.ball (0 : E4) bump.rIn := by
    have hyDist : dist y (0 : E4) ≤ r := hy
    change dist y (0 : E4) < r + 1
    linarith
  have hDerivZero : fderiv ℝ (bump : E4 → ℝ) y = 0 := by
    simpa using (bump.eventuallyEq_one_of_mem_ball hyBall).fderiv_eq (𝕜 := ℝ)
  exact ⟨bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hyBall),
    fun i => by simp only [hDerivZero, zero_apply]⟩

run_cmd recordBoundary "CENTERED_BUMP_END"
run_cmd recordBoundary "COMPLEX_DIRECTIONAL_GREEN_START"

private theorem compact_complex_directional_ibp (v : E4) {φ w : E4 → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w) (hwC : HasCompactSupport w) :
    Integrable (fun x : E4 => inner ℂ (φ x) (fderiv ℝ w x v)) volume ∧
    Integrable (fun x : E4 => inner ℂ (fderiv ℝ φ x v) (w x)) volume ∧
    (∫ x : E4, inner ℂ (φ x) (fderiv ℝ w x v)) =
      -(∫ x : E4, inner ℂ (fderiv ℝ φ x v) (w x)) := by
  let cφ : E4 → ℂ := fun x => Complex.conjCLE (φ x)
  have hcφ : ContDiff ℝ ∞ cφ := Complex.conjCLE.contDiff.comp hφ
  have hDerivative (x : E4) :
      fderiv ℝ cφ x v = Complex.conjCLE (fderiv ℝ φ x v) := by
    have h := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x
      (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
    exact congrArg (fun L : E4 →L[ℝ] ℂ => L v) h
  have hWDeriv : ContDiff ℝ ∞ (fun x : E4 => fderiv ℝ w x v) :=
    (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp (hw.fderiv_right (by simp))
  have hPhiDeriv : ContDiff ℝ ∞ (fun x : E4 => fderiv ℝ cφ x v) :=
    (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp (hcφ.fderiv_right (by simp))
  have hRight : Integrable (fun x : E4 => cφ x * fderiv ℝ w x v) volume :=
    (hcφ.continuous.mul hWDeriv.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.fderiv_apply ℝ hwC v).mul_left
  have hLeft : Integrable (fun x : E4 => fderiv ℝ cφ x v * w x) volume :=
    (hPhiDeriv.continuous.mul hw.continuous).integrable_of_hasCompactSupport hwC.mul_left
  have hProduct : Integrable (fun x : E4 => cφ x * w x) volume :=
    (hcφ.continuous.mul hw.continuous).integrable_of_hasCompactSupport hwC.mul_left
  have hPairRight (x : E4) : inner ℂ (φ x) (fderiv ℝ w x v) =
      cφ x * fderiv ℝ w x v := RCLike.inner_apply' _ _
  have hPairLeft (x : E4) : inner ℂ (fderiv ℝ φ x v) (w x) =
      fderiv ℝ cφ x v * w x := by
    rw [hDerivative]
    exact RCLike.inner_apply' _ _
  simp_rw [hPairRight, hPairLeft]
  exact ⟨hRight, hLeft, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hLeft hRight hProduct
    (fun x _ => hcφ.differentiable (by simp) x) (fun x _ => hw.differentiable (by simp) x)⟩

private theorem integrable_norm_sq_of_compact_support {F : Type} [NormedAddCommGroup F]
    {f : E4 → F} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => ‖f x‖ ^ 2) volume := by
  simp_rw [pow_two]
  exact (hf.norm.mul hf.norm).integrable_of_hasCompactSupport hc.norm.mul_right

run_cmd recordBoundary "COMPLEX_DIRECTIONAL_GREEN_END"
run_cmd recordBoundary "PUBLIC_CENTERED_READOUT_START"

theorem original_centered_same_complex_readout_has_actual_weak_coordinate_jet :
  let μ : Measure E4 := volume;
    let B := Fin 2 × Fin 2;
    let C := EuclideanSpace ℂ B;
    let D := fun (φ : E4 → ℂ) (i : Fin 4) (x : E4) => fderiv ℝ φ x (basis i);
    ∀ (x₀ : E4) (r : ℝ) (z : E4 → C),
      0 < r → ContDiff ℝ ∞ z → Function.support z ⊆ Metric.closedBall x₀ r →
      let K := Metric.closedBall (0 : E4) r;
      let u := fun (a : B) (y : E4) => (z (y + x₀)) a;
      let g := fun (a : B) (i : Fin 4) (y : E4) => (fderiv ℝ z (y + x₀) (basis i)) a;
      (∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        ∀ y ∈ K, χ y = 1 ∧ ∀ i : Fin 4, fderiv ℝ χ y (basis i) = 0) ∧
      ∀ a : B, ContDiff ℝ ∞ (u a) ∧ MemLp (u a) 2 μ ∧ Function.support (u a) ⊆ K ∧
        (∀ i : Fin 4, MemLp (g a i) 2 μ ∧ Function.support (g a i) ⊆ K ∧ D (u a) i = g a i) ∧
        (∀ (i : Fin 4) (φ : E4 → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x : E4 => inner ℂ (φ x) (g a i x)) μ ∧
          Integrable (fun x : E4 => inner ℂ (D φ i x) (u a x)) μ ∧
          (∫ x : E4, inner ℂ (φ x) (g a i x) ∂μ) =
            -(∫ x : E4, inner ℂ (D φ i x) (u a x) ∂μ)) ∧
        (∫ y : E4, ‖u a y‖ ^ 2 ∂μ) ≤ ∫ x : E4, ‖z x‖ ^ 2 ∂μ ∧
        (∑ i : Fin 4, ∫ y : E4, ‖g a i y‖ ^ 2 ∂μ) ≤
          4 * (∫ x : E4, ‖fderiv ℝ z x‖ ^ 2 ∂μ) := by
  classical
  intro μ B C D x₀ r z hr hz hSupport K u g
  refine ⟨smooth_plateau r hr, ?_⟩
  have hDist (y : E4) : dist (y + x₀) x₀ = dist y 0 := by
    simp only [dist_eq_norm, add_sub_cancel_right, sub_zero]
  have hShift (y : E4) :
      y + x₀ ∈ Metric.closedBall x₀ r ↔ y ∈ K := by
    change dist (y + x₀) x₀ ≤ r ↔ dist y 0 ≤ r
    rw [hDist y]
  have htSupport : tsupport z ⊆ Metric.closedBall x₀ r :=
    closure_minimal hSupport Metric.isClosed_closedBall
  have hZZero (y : E4) (hy : y ∉ K) : z (y + x₀) = 0 := by
    apply Function.notMem_support.mp
    exact fun h => hy ((hShift y).mp (hSupport h))
  have hLZero (y : E4) (hy : y ∉ K) : fderiv ℝ z (y + x₀) = 0 := by
    apply fderiv_of_notMem_tsupport
    exact fun h => hy ((hShift y).mp (htSupport h))
  have hAdd : ContDiff ℝ ∞ (fun y : E4 => y + x₀) :=
    contDiff_id.add contDiff_const
  have hZSmooth : ContDiff ℝ ∞ (fun y : E4 => z (y + x₀)) := hz.comp hAdd
  have hLSmooth : ContDiff ℝ ∞ (fun y : E4 => fderiv ℝ z (y + x₀)) :=
    (hz.fderiv_right (by simp)).comp hAdd
  have hK : IsCompact K := isCompact_closedBall _ _
  have hZCompact : HasCompactSupport (fun y : E4 => z (y + x₀)) :=
    HasCompactSupport.of_support_subset_isCompact hK fun y hy => by
      by_contra h
      exact hy (hZZero y h)
  have hLCompact : HasCompactSupport (fun y : E4 => fderiv ℝ z (y + x₀)) :=
    HasCompactSupport.of_support_subset_isCompact hK fun y hy => by
      by_contra h
      exact hy (hLZero y h)
  have hZEnergy : Integrable (fun y : E4 => ‖z (y + x₀)‖ ^ 2) μ :=
    integrable_norm_sq_of_compact_support hZSmooth.continuous hZCompact
  have hLEnergy : Integrable (fun y : E4 => ‖fderiv ℝ z (y + x₀)‖ ^ 2) μ :=
    integrable_norm_sq_of_compact_support hLSmooth.continuous hLCompact
  have hTranslate (q : E4 → ℝ) :
      (∫ y : E4, q (y + x₀) ∂μ) = ∫ x : E4, q x ∂μ :=
    (measurePreserving_add_right μ x₀).integral_comp
      (MeasurableEquiv.addRight x₀).measurableEmbedding q
  intro a
  let coord : C →L[ℝ] ℂ := (EuclideanSpace.proj a).restrictScalars ℝ
  have hu : ContDiff ℝ ∞ (u a) := coord.contDiff.comp hZSmooth
  have huSupport : Function.support (u a) ⊆ K := by
    intro y hy
    by_contra h
    exact hy (by simp [u, hZZero y h])
  have huCompact : HasCompactSupport (u a) :=
    HasCompactSupport.of_support_subset_isCompact hK huSupport
  have hActualDerivative (i : Fin 4) : D (u a) i = g a i := by
    funext y
    have hAddAt := (hasFDerivAt_id (𝕜 := ℝ) y).add_const x₀
    have hzAt := (hz.differentiable (by simp) (y + x₀)).hasFDerivAt
    have hAt := (coord.hasFDerivAt.comp y (hzAt.comp y hAddAt)).fderiv
    exact congrArg (fun L : E4 →L[ℝ] ℂ => L (basis i)) hAt
  have hg (i : Fin 4) : ContDiff ℝ ∞ (g a i) := by
    rw [← hActualDerivative i]
    exact (ContinuousLinearMap.apply ℝ ℂ (basis i)).contDiff.comp
      (hu.fderiv_right (by simp))
  have hgSupport (i : Fin 4) : Function.support (g a i) ⊆ K := by
    intro y hy
    by_contra h
    exact hy (by simp [g, hLZero y h])
  have hgCompact (i : Fin 4) : HasCompactSupport (g a i) :=
    HasCompactSupport.of_support_subset_isCompact hK (hgSupport i)
  refine ⟨hu, hu.continuous.memLp_of_hasCompactSupport huCompact, huSupport,
    fun i => ⟨(hg i).continuous.memLp_of_hasCompactSupport (hgCompact i), hgSupport i,
      hActualDerivative i⟩, ?_, ?_, ?_⟩
  · intro i φ hφ _
    rw [← hActualDerivative i]
    exact compact_complex_directional_ibp (basis i) hφ hu huCompact
  · calc
      (∫ y : E4, ‖u a y‖ ^ 2 ∂μ) ≤ ∫ y : E4, ‖z (y + x₀)‖ ^ 2 ∂μ :=
        integral_mono (integrable_norm_sq_of_compact_support hu.continuous huCompact)
          hZEnergy fun y =>
          pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (z (y + x₀)) a) 2
      _ = ∫ x : E4, ‖z x‖ ^ 2 ∂μ := hTranslate (fun x => ‖z x‖ ^ 2)
  · have hSingle (i : Fin 4) :
        (∫ y : E4, ‖g a i y‖ ^ 2 ∂μ) ≤ ∫ x : E4, ‖fderiv ℝ z x‖ ^ 2 ∂μ := by
      have hBasis : ‖basis i‖ = 1 := by
        rw [basis, PiLp.norm_single, norm_one]
      calc
        (∫ y : E4, ‖g a i y‖ ^ 2 ∂μ) ≤ ∫ y : E4, ‖fderiv ℝ z (y + x₀)‖ ^ 2 ∂μ := by
          refine integral_mono
            (integrable_norm_sq_of_compact_support (hg i).continuous (hgCompact i))
            hLEnergy fun y => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          calc
            ‖g a i y‖ ≤ ‖fderiv ℝ z (y + x₀) (basis i)‖ := PiLp.norm_apply_le _ a
            _ ≤ ‖fderiv ℝ z (y + x₀)‖ * ‖basis i‖ :=
              (fderiv ℝ z (y + x₀)).le_opNorm (basis i)
            _ = ‖fderiv ℝ z (y + x₀)‖ := by rw [hBasis, mul_one]
        _ = ∫ x : E4, ‖fderiv ℝ z x‖ ^ 2 ∂μ := hTranslate (fun x => ‖fderiv ℝ z x‖ ^ 2)
    calc
      (∑ i : Fin 4, ∫ y : E4, ‖g a i y‖ ^ 2 ∂μ) ≤
          ∑ _ : Fin 4, ∫ x : E4, ‖fderiv ℝ z x‖ ^ 2 ∂μ :=
        Finset.sum_le_sum fun i _ => hSingle i
      _ = 4 * (∫ x : E4, ‖fderiv ℝ z x‖ ^ 2 ∂μ) := by
        simp [nsmul_eq_mul]

run_cmd recordBoundary "PUBLIC_CENTERED_READOUT_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCenteredComplexReadoutWeakJet
