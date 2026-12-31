import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open Set Function Filter MeasureTheory
open KnotHolonomy.ProofExecution20261113
open S4StereographicMetric
open scoped ContDiff Topology MeasureTheory ENNReal Pointwise Convolution

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4FourCoordinateMollifierWeakDerivative

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B267:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7a430b995c62_B267_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B267" then
    IO.FS.withFile "B267_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev μ : Measure E4 := volume
private abbrev scalarAction : ℝ →L[ℝ] Coordinates →L[ℝ] Coordinates :=
  ContinuousLinearMap.lsmul ℝ ℝ

private def scaledKernel (k : E4 → ℝ) (ε : ℝ) (y : E4) : ℝ :=
  (ε ^ Module.finrank ℝ E4)⁻¹ * k (ε⁻¹ • y)

private theorem scaled_kernel_smooth (k : E4 → ℝ) (ε : ℝ) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (scaledKernel k ε) := by
  have hScale : ContDiff ℝ ∞ (fun y : E4 => ε⁻¹ • y) := contDiff_const_smul _
  exact contDiff_const.mul (hk.comp hScale)

private theorem scaled_kernel_compact (k : E4 → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hk : HasCompactSupport k) : HasCompactSupport (scaledKernel k ε) := by
  let dilation : E4 ≃ₜ E4 := Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε.ne')
  have hScale : HasCompactSupport (fun y : E4 => k (ε⁻¹ • y)) :=
    hk.comp_homeomorph dilation
  exact hScale.mul_left (f := fun _ : E4 => (ε ^ Module.finrank ℝ E4)⁻¹)

private theorem volume_neg_invariant : μ.IsNegInvariant := by
  refine ⟨?_⟩
  change Measure.map (fun y : E4 => -y) μ = μ
  have hDim : Module.finrank ℝ E4 = 4 := by
    simpa [E4] using (@finrank_euclideanSpace_fin ℝ _ 4)
  have hMap := Measure.map_addHaar_smul μ (r := (-1 : ℝ)) (by norm_num)
  simpa [hDim, neg_one_smul] using hMap

private theorem averaging_eq_convolution (k : E4 → ℝ) {ε : ℝ} (hε : 0 < ε)
    (v : E4 → Coordinates) :
    (fun x : E4 => ∫ z : E4, k z • v (x - ε • z) ∂μ) =
      scaledKernel k ε ⋆[scalarAction, μ] v := by
  funext x
  let F (z : E4) : Coordinates := k z • v (x - ε • z)
  have hChange :=
    Measure.integral_comp_inv_smul_of_nonneg μ F hε.le
  have hIntegrand (y : E4) : F (ε⁻¹ • y) = k (ε⁻¹ • y) • v (x - y) := by
    dsimp only [F]
    rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  change (∫ z : E4, F z ∂μ) =
    ∫ y : E4, scaledKernel k ε y • v (x - y) ∂μ
  calc
    (∫ z : E4, F z ∂μ) =
        (ε ^ Module.finrank ℝ E4)⁻¹ • (∫ y : E4, F (ε⁻¹ • y) ∂μ) := by
      rw [hChange, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hε.ne'), one_smul]
    _ = ∫ y : E4, scaledKernel k ε y • v (x - y) ∂μ := by
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards with y
      rw [hIntegrand, smul_smul]
      rfl

run_cmd recordBoundary "EXACT_DILATION_AND_AVERAGING_CONVOLUTION_END"

private theorem integral_inner_right {f : E4 → Coordinates} (hf : Integrable f μ)
    (a : Coordinates) :
    (∫ y : E4, inner ℂ (f y) a ∂μ) = inner ℂ (∫ y : E4, f y ∂μ) a := by
  calc
    (∫ y : E4, inner ℂ (f y) a ∂μ) =
        ∫ y : E4, starRingEnd ℂ (inner ℂ a (f y)) ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      exact (inner_conj_symm (𝕜 := ℂ) (f y) a).symm
    _ = starRingEnd ℂ (∫ y : E4, inner ℂ a (f y) ∂μ) := integral_conj
    _ = inner ℂ (∫ y : E4, f y ∂μ) a := by
      rw [integral_inner hf a]
      exact inner_conj_symm (𝕜 := ℂ) _ _

private theorem inner_move_real_smul (r : ℝ) (a b : Coordinates) :
    inner ℂ a (r • b) = inner ℂ (r • a) b := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r b, RCLike.real_smul_eq_coe_smul (K := ℂ) r a,
    inner_smul_real_right, inner_smul_real_left]

private theorem reflected_kernel_test (K : E4 → ℝ) (hK : ContDiff ℝ ∞ K)
    (hCompact : HasCompactSupport K) (x : E4) (a : Coordinates) :
    ContDiff ℝ ∞ (fun y : E4 => K (x - y) • a) ∧
    HasCompactSupport (fun y : E4 => K (x - y) • a) ∧
    ∀ (y b : E4),
      fderiv ℝ (fun z : E4 => K (x - z) • a) y b =
        -(fderiv ℝ K (x - y) b) • a := by
  have hReflect : ContDiff ℝ ∞ (fun y : E4 => x - y) :=
    contDiff_const.sub contDiff_id
  have hComp : HasCompactSupport (fun y : E4 => K (x - y)) :=
    hCompact.comp_homeomorph (Homeomorph.subLeft x)
  refine ⟨(hK.comp hReflect).smul_const a,
    hComp.smul_right (f' := fun _ : E4 => a), ?_⟩
  intro y b
  have hDReflect : HasFDerivAt (fun z : E4 => x - z) (-(ContinuousLinearMap.id ℝ E4)) y := by
    exact (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
  have hDK : HasFDerivAt K (fderiv ℝ K (x - y)) (x - y) :=
    ((hK.differentiable (by simp)) (x - y)).hasFDerivAt
  have hDPhi : HasFDerivAt (fun z : E4 => K (x - z) • a)
      (((fderiv ℝ K (x - y)).comp (-(ContinuousLinearMap.id ℝ E4))).smulRight a) y :=
    (hDK.comp y hDReflect).smul_const a
  rw [hDPhi.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg]

run_cmd recordBoundary "EXACT_REFLECTED_VECTOR_TEST_AND_HERMITIAN_PAIRING_END"

theorem four_coordinate_mollification_commutes_with_weak_derivative :
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    let μ : Measure E4 := volume;
    ∀ (k : E4 → ℝ), ContDiff ℝ ∞ k → HasCompactSupport k →
      ∀ (u w : E4 → C) (i : Fin 4),
        MemLp u 2 μ → MemLp w 2 μ →
        (∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x : E4 => inner ℂ (w x) (φ x)) μ ∧
          Integrable (fun x : E4 => inner ℂ (u x) (fderiv ℝ φ x (basis i))) μ ∧
          (∫ x : E4, inner ℂ (w x) (φ x) ∂μ) =
            -(∫ x : E4, inner ℂ (u x) (fderiv ℝ φ x (basis i)) ∂μ)) →
        ∀ (ε : ℝ), 0 < ε →
          let m := fun (v : E4 → C) (x : E4) => ∫ z : E4, k z • v (x - ε • z) ∂μ;
          ∀ x : E4, fderiv ℝ (m u) x (basis i) = m w x := by
  dsimp only
  intro k hk hkCompact u w i hu hw hWeak ε hε
  letI : μ.IsNegInvariant := volume_neg_invariant
  let m (v : E4 → Coordinates) (x : E4) := ∫ z : E4, k z • v (x - ε • z) ∂μ
  let K := scaledKernel k ε
  let dK (y : E4) := fderiv ℝ K y (basis i)
  have hK : ContDiff ℝ ∞ K := scaled_kernel_smooth k ε hk
  have hKCompact : HasCompactSupport K := scaled_kernel_compact k hε hkCompact
  have huLocal : LocallyIntegrable u μ := hu.locallyIntegrable (by norm_num)
  have hwLocal : LocallyIntegrable w μ := hw.locallyIntegrable (by norm_num)
  have hOne : ContDiff ℝ 1 K := hK.of_le (by simp)
  have hDKCont : Continuous (fderiv ℝ K) := hOne.continuous_fderiv one_ne_zero
  have hM (v : E4 → Coordinates) : m v = K ⋆[scalarAction, μ] v :=
    averaging_eq_convolution k hε v
  intro x
  change fderiv ℝ (m u) x (basis i) = m w x
  have hDerivative : fderiv ℝ (m u) x (basis i) =
      ∫ y : E4, dK (x - y) • u y ∂μ := by
    have hConvDeriv := (hKCompact.hasFDerivAt_convolution_right
      scalarAction.flip huLocal hOne x).fderiv
    rw [hM u, ← convolution_flip scalarAction, hConvDeriv,
      convolution_precompR_apply scalarAction.flip huLocal (hKCompact.fderiv ℝ)
        hDKCont x (basis i)]
    rfl
  have hAverage : m w x = ∫ y : E4, K (x - y) • w y ∂μ := by
    calc
      m w x = (K ⋆[scalarAction, μ] w) x := congrFun (hM w) x
      _ = _ := convolution_eq_swap (μ := μ) scalarAction
  have hIntU : Integrable (fun y : E4 => dK (x - y) • u y) μ :=
    (hKCompact.fderiv_apply ℝ (basis i)).convolutionExists_right scalarAction.flip huLocal
      (hDKCont.clm_apply continuous_const) x
  have hIntW : Integrable (fun y : E4 => K (x - y) • w y) μ :=
    hKCompact.convolutionExists_right scalarAction.flip hwLocal hK.continuous x
  rw [hDerivative, hAverage]
  apply (ext_iff_inner_right ℂ).mpr
  intro a
  let φ (y : E4) := K (x - y) • a
  obtain ⟨hSmoothPhi, hCompactPhi, hDiffPhi⟩ := reflected_kernel_test K hK hKCompact x a
  have hWeakPhi := (hWeak φ hSmoothPhi hCompactPhi).2.2
  have hMoved :
      (∫ y : E4, inner ℂ (K (x - y) • w y) a ∂μ) =
        ∫ y : E4, inner ℂ (dK (x - y) • u y) a ∂μ := by
    calc
      (∫ y : E4, inner ℂ (K (x - y) • w y) a ∂μ) =
          ∫ y : E4, inner ℂ (w y) (φ y) ∂μ := by
        apply integral_congr_ae
        filter_upwards with y
        exact (inner_move_real_smul (K (x - y)) (w y) a).symm
      _ = -(∫ y : E4, inner ℂ (u y) (fderiv ℝ φ y (basis i)) ∂μ) := hWeakPhi
      _ = ∫ y : E4, inner ℂ (dK (x - y) • u y) a ∂μ := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards with y
        change -inner ℂ (u y) (fderiv ℝ (fun z : E4 => K (x - z) • a) y (basis i)) = _
        rw [hDiffPhi y (basis i), neg_smul, inner_neg_right, neg_neg]
        exact inner_move_real_smul (dK (x - y)) (u y) a
  rw [← integral_inner_right hIntU a, ← integral_inner_right hIntW a]
  exact hMoved.symm

run_cmd recordBoundary "ACTUAL_WEAK_DERIVATIVE_COMMUTES_WITH_AVERAGING_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4FourCoordinateMollifierWeakDerivative

set_option linter.ambiguousOpen false
