import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateFriedrichsPointwiseIdentity

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped ContDiff MeasureTheory BigOperators InnerProductSpace Convolution

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B323:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_79c7899cc690_B323_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B323" then
    IO.FS.withFile "B323_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Fiber := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Operator := Fiber →L[ℂ] Fiber
private abbrev μ : Measure E4 := volume
private abbrev scalarAction : ℝ →L[ℝ] Fiber →L[ℝ] Fiber := ContinuousLinearMap.lsmul ℝ ℝ

private theorem volume_neg_invariant : μ.IsNegInvariant := by
  refine ⟨?_⟩
  change Measure.map (fun y : E4 => -y) μ = μ
  have hDim : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  have hMap := Measure.map_addHaar_smul μ (r := (-1 : ℝ)) (by norm_num)
  simpa [hDim, neg_one_smul] using hMap

local instance : μ.IsNegInvariant := volume_neg_invariant

private abbrev dilationFactor (ε : ℝ) : ℝ := ε ^ Module.finrank ℝ E4

private def scaledKernel (k : E4 → ℝ) (ε : ℝ) (y : E4) : ℝ :=
  (dilationFactor ε)⁻¹ * k (ε⁻¹ • y)

private def mollify (k : E4 → ℝ) (ε : ℝ) (w : E4 → Fiber) (x : E4) : Fiber :=
  ∫ z : E4, k z • w (x - ε • z) ∂μ

private theorem scaled_kernel_smooth (k : E4 → ℝ) (ε : ℝ) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (scaledKernel k ε) := by
  have hScale : ContDiff ℝ ∞ (fun y : E4 => ε⁻¹ • y) := contDiff_const_smul _
  exact contDiff_const.mul (hk.comp hScale)

private theorem scaled_kernel_compact (k : E4 → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hCompact : HasCompactSupport k) : HasCompactSupport (scaledKernel k ε) := by
  let dilation : E4 ≃ₜ E4 := Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε.ne')
  have hScale : HasCompactSupport (fun y : E4 => k (ε⁻¹ • y)) :=
    hCompact.comp_homeomorph dilation
  exact hScale.mul_left (f := fun _ : E4 => (dilationFactor ε)⁻¹)

private theorem scaled_kernel_at_dilation (k : E4 → ℝ) {ε : ℝ} (hε : 0 < ε) (z : E4) :
    scaledKernel k ε (ε • z) = (dilationFactor ε)⁻¹ * k z := by
  unfold scaledKernel
  rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul]

private theorem scaled_kernel_directional (k : E4 → ℝ) (hk : ContDiff ℝ ∞ k)
    {ε : ℝ} (hε : 0 < ε) (z : E4) (i : Fin 4) :
    fderiv ℝ (scaledKernel k ε) (ε • z) (basis i) =
      (dilationFactor ε)⁻¹ * (fderiv ℝ k z (basis i) / ε) := by
  let scale : E4 →L[ℝ] E4 := ε⁻¹ • ContinuousLinearMap.id ℝ E4
  have hIn : HasFDerivAt (fun y : E4 => ε⁻¹ • y) scale (ε • z) := scale.hasFDerivAt
  have hPoint : ε⁻¹ • (ε • z) = z := by
    rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  have hOut := ((hk.differentiable (by simp)) (ε⁻¹ • (ε • z))).hasFDerivAt
  have hD := ((hOut.comp (ε • z) hIn).const_smul (dilationFactor ε)⁻¹)
  change HasFDerivAt (scaledKernel k ε) _ (ε • z) at hD
  rw [hD.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, scale,
    ContinuousLinearMap.id_apply, hPoint, map_smul, smul_eq_mul, div_eq_mul_inv]
  ring

private theorem averaging_eq_convolution (k : E4 → ℝ) {ε : ℝ} (hε : 0 < ε)
    (w : E4 → Fiber) :
    mollify k ε w = scaledKernel k ε ⋆[scalarAction, μ] w := by
  funext x
  let F (z : E4) : Fiber := k z • w (x - ε • z)
  have hChange := Measure.integral_comp_inv_smul_of_nonneg μ F hε.le
  have hIntegrand (y : E4) : F (ε⁻¹ • y) = k (ε⁻¹ • y) • w (x - y) := by
    dsimp only [F]
    rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  change (∫ z : E4, F z ∂μ) = ∫ y : E4, scaledKernel k ε y • w (x - y) ∂μ
  calc
    _ = (dilationFactor ε)⁻¹ • (∫ y : E4, F (ε⁻¹ • y) ∂μ) := by
      rw [hChange, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hε.ne'), one_smul]
    _ = _ := by
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards with y
      rw [hIntegrand, smul_smul]
      rfl

private theorem mollify_physical (k : E4 → ℝ) {ε : ℝ} (hε : 0 < ε)
    (w : E4 → Fiber) (x : E4) :
    mollify k ε w x = ∫ y : E4, scaledKernel k ε (x - y) • w y ∂μ := by
  rw [averaging_eq_convolution k hε w]
  exact convolution_eq_swap (μ := μ) scalarAction

private theorem mollify_fderiv (k : E4 → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hk : ContDiff ℝ ∞ k) (hCompact : HasCompactSupport k)
    (w : E4 → Fiber) (hw : LocallyIntegrable w μ) (x : E4) (i : Fin 4) :
    fderiv ℝ (mollify k ε w) x (basis i) =
      ∫ y : E4, fderiv ℝ (scaledKernel k ε) (x - y) (basis i) • w y ∂μ := by
  let K := scaledKernel k ε
  have hK : ContDiff ℝ 1 K := (scaled_kernel_smooth k ε hk).of_le (by simp)
  have hKCompact : HasCompactSupport K := scaled_kernel_compact k hε hCompact
  have hDCont : Continuous (fderiv ℝ K) := hK.continuous_fderiv one_ne_zero
  have hDerivative := (hKCompact.hasFDerivAt_convolution_right scalarAction.flip hw hK x).fderiv
  rw [averaging_eq_convolution k hε w, ← convolution_flip scalarAction, hDerivative,
    convolution_precompR_apply scalarAction.flip hw (hKCompact.fderiv ℝ) hDCont x (basis i)]
  rfl

private theorem transport_scaled_integral {F G : E4 → Fiber} (x : E4)
    {ε : ℝ} (hε : 0 < ε) (hF : Integrable F μ)
    (hG : ∀ z : E4, F (x - ε • z) = (dilationFactor ε)⁻¹ • G z) :
    Integrable G μ ∧ (∫ z : E4, G z ∂μ) = ∫ y : E4, F y ∂μ := by
  have hFactor : dilationFactor ε ≠ 0 := pow_ne_zero _ hε.ne'
  have hEq : G = fun z : E4 => dilationFactor ε • F (x - ε • z) := by
    funext z
    rw [hG z, smul_smul, mul_inv_cancel₀ hFactor, one_smul]
  have hPhysical : Integrable (fun z : E4 => F (x - ε • z)) μ :=
    (hF.comp_sub_left x).comp_smul hε.ne'
  have hVolume :
      (∫ z : E4, F (x - ε • z) ∂μ) = (dilationFactor ε)⁻¹ • (∫ y : E4, F y ∂μ) := by
    calc
      _ = (dilationFactor ε)⁻¹ • (∫ y : E4, F (x - y) ∂μ) :=
        Measure.integral_comp_smul_of_nonneg μ (fun y : E4 => F (x - y)) ε (hR := hε.le)
      _ = _ := by rw [integral_sub_left_eq_self F μ x]
  refine ⟨hEq.symm ▸ hPhysical.smul (dilationFactor ε), ?_⟩
  rw [hEq, integral_smul, hVolume, smul_smul, mul_inv_cancel₀ hFactor, one_smul]

run_cmd recordBoundary "ACTUAL_SCALED_KERNEL_DERIVATIVE_AND_HAAR_CHANGE_END"

private theorem weighted_operator_integrable (s : E4 → ℝ) (hs : Continuous s)
    (hsCompact : HasCompactSupport s) (Q : E4 → Operator) (hQ : Continuous Q)
    (w : E4 → Fiber) (hw : LocallyIntegrable w μ) :
    Integrable (fun y : E4 => s y • Q y (w y)) μ := by
  let U (y : E4) : Operator := s y • Q y
  have hU : Continuous U := hs.smul hQ
  have hUc : HasCompactSupport U := hsCompact.smul_right (f' := Q)
  have hSupport : Function.support (fun y : E4 => U y (w y)) ⊆ tsupport U := by
    intro y hy
    by_contra hNot
    have hZero : U y = 0 := image_eq_zero_of_notMem_tsupport hNot
    apply hy
    change U y (w y) = 0
    rw [hZero, zero_apply]
  change Integrable (fun y : E4 => U y (w y)) μ
  apply (integrableOn_iff_integrable_of_support_subset hSupport).mp
  obtain ⟨M, hBound⟩ := hUc.bddAbove_image hU.norm.continuousOn
  have hInt : IntegrableOn (fun y : E4 => M * ‖w y‖) (tsupport U) μ :=
    (hw.integrableOn_isCompact hUc).norm.const_mul M
  have hMeas : AEStronglyMeasurable (fun y : E4 => U y (w y)) μ := by
    have hEval : Continuous (fun p : Operator × Fiber => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hEval.comp_aestronglyMeasurable (hU.aestronglyMeasurable.prodMk hw.aestronglyMeasurable)
  refine hInt.mono' (hMeas.mono_measure Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem (μ := μ) (isClosed_tsupport U).measurableSet] with y hy
  exact ((U y).le_opNorm (w y)).trans
    (mul_le_mul_of_nonneg_right (hBound ⟨y, hy, rfl⟩) (norm_nonneg _))

run_cmd recordBoundary "COMPACT_OPERATOR_INTEGRABILITY_END"

private def adjointReal : Operator →L[ℝ] Operator where
  toFun Q := Q.adjoint
  map_add' := map_add ContinuousLinearMap.adjoint
  map_smul' := fun r Q => by
    change (r • Q).adjoint = r • Q.adjoint
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r Q,
      RCLike.real_smul_eq_coe_smul (K := ℂ) r Q.adjoint, map_smulₛₗ]
    simp
  cont := ContinuousLinearMap.adjoint.continuous

private theorem adjoint_eval_fderiv (A : E4 → Operator) (hA : ContDiff ℝ ∞ A)
    (φ : E4 → Fiber) (hφ : ContDiff ℝ ∞ φ) (y d : E4) :
    fderiv ℝ (fun t : E4 => (A t).adjoint (φ t)) y d =
      (A y).adjoint (fderiv ℝ φ y d) + (fderiv ℝ A y d).adjoint (φ y) := by
  let L : Operator →L[ℝ] (Fiber →L[ℝ] Fiber) :=
    (ContinuousLinearMap.restrictScalarsL ℂ Fiber Fiber ℝ ℝ).comp adjointReal
  have hLeft := L.hasFDerivAt.comp y ((hA.differentiable (by simp) y).hasFDerivAt)
  have hRight := (hφ.differentiable (by simp) y).hasFDerivAt
  exact congrArg (fun D : E4 →L[ℝ] Fiber => D d) (hLeft.clm_apply hRight).fderiv

private theorem reflected_kernel_test (K : E4 → ℝ) (hK : ContDiff ℝ ∞ K)
    (hCompact : HasCompactSupport K) (x : E4) (c : Fiber) :
    ContDiff ℝ ∞ (fun y : E4 => K (x - y) • c) ∧
    HasCompactSupport (fun y : E4 => K (x - y) • c) ∧
    ∀ (y d : E4), fderiv ℝ (fun t : E4 => K (x - t) • c) y d =
      -(fderiv ℝ K (x - y) d) • c := by
  have hReflect : ContDiff ℝ ∞ (fun y : E4 => x - y) := contDiff_const.sub contDiff_id
  have hComp : HasCompactSupport (fun y : E4 => K (x - y)) :=
    hCompact.comp_homeomorph (Homeomorph.subLeft x)
  refine ⟨(hK.comp hReflect).smul_const c, hComp.smul_right (f' := fun _ : E4 => c), ?_⟩
  intro y d
  have hIn : HasFDerivAt (fun t : E4 => x - t) (-(ContinuousLinearMap.id ℝ E4)) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
  have hOut := ((hK.differentiable (by simp)) (x - y)).hasFDerivAt
  have hDPhi : HasFDerivAt (fun t : E4 => K (x - t) • c)
      (((fderiv ℝ K (x - y)).comp (-(ContinuousLinearMap.id ℝ E4))).smulRight c) y :=
    (hOut.comp y hIn).smul_const c
  rw [hDPhi.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg]

private theorem inner_move_real_smul (r : ℝ) (c v : Fiber) :
    inner ℂ c (r • v) = inner ℂ (r • c) v := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r v, RCLike.real_smul_eq_coe_smul (K := ℂ) r c,
    inner_smul_real_right, inner_smul_real_left]

private def formalAdjoint (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (φ : E4 → Fiber) (y : E4) : Fiber :=
  -(∑ i : Fin 4, fderiv ℝ (fun t : E4 => (A i t).adjoint (φ t)) y (basis i)) +
    (B y).adjoint (φ y)

private theorem adjoint_reflected_pair (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (v c : Fiber) (x y : E4)
    (K : E4 → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) :
    inner ℂ (formalAdjoint A B (fun t : E4 => K (x - t) • c) y) v =
      inner ℂ c ((∑ i : Fin 4,
        (fderiv ℝ K (x - y) (basis i) • A i y v -
          K (x - y) • (fderiv ℝ (A i) y (basis i)) v)) + K (x - y) • B y v) := by
  let φ (t : E4) := K (x - t) • c
  obtain ⟨hφ, _, hDφ⟩ := reflected_kernel_test K hK hKc x c
  have hTerm (i : Fin 4) :
      inner ℂ (-(fderiv ℝ (fun t : E4 => (A i t).adjoint (φ t)) y (basis i))) v =
        inner ℂ c (fderiv ℝ K (x - y) (basis i) • A i y v -
          K (x - y) • (fderiv ℝ (A i) y (basis i)) v) := by
    have hφDeriv : fderiv ℝ φ y (basis i) = -(fderiv ℝ K (x - y) (basis i)) • c :=
      hDφ y (basis i)
    rw [adjoint_eval_fderiv (A i) (hA i) φ hφ y (basis i), hφDeriv]
    change inner ℂ
      (-((A i y).adjoint (-(fderiv ℝ K (x - y) (basis i)) • c) +
         (fderiv ℝ (A i) y (basis i)).adjoint (K (x - y) • c))) v = _
    simp only [sub_eq_add_neg, inner_neg_left, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left, neg_smul, neg_add_rev, neg_neg, inner_add_right,
      inner_neg_right, inner_move_real_smul]
    exact add_comm _ _
  have hB : inner ℂ ((B y).adjoint (φ y)) v = inner ℂ c (K (x - y) • B y v) :=
    ((B y).adjoint_inner_left v (φ y)).trans (inner_move_real_smul (K (x - y)) c (B y v)).symm
  change inner ℂ (formalAdjoint A B φ y) v = _
  calc
    _ = (∑ i : Fin 4, inner ℂ
          (-(fderiv ℝ (fun t : E4 => (A i t).adjoint (φ t)) y (basis i))) v) +
        inner ℂ ((B y).adjoint (φ y)) v := by
      simp only [formalAdjoint, inner_add_left, inner_neg_left, sum_inner, Finset.sum_neg_distrib]
    _ = _ := by
      rw [inner_add_right, inner_sum, hB]
      exact congrArg (· + inner ℂ c (K (x - y) • B y v)) (Finset.sum_congr rfl (fun i _ => hTerm i))

run_cmd recordBoundary "ADJOINT_TEST_REFLECTION_AND_COMPACT_INTEGRABILITY_END"

private theorem integral_inner_left {F : E4 → Fiber} (hF : Integrable F μ) (c : Fiber) :
    (∫ y : E4, inner ℂ c (F y) ∂μ) = inner ℂ c (∫ y : E4, F y ∂μ) :=
  ((innerSL ℂ c).restrictScalars ℝ).integral_comp_comm hF

theorem original_weak_dirac_mollifier_commutator_identity :
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    let μ : Measure E4 := volume;
    ∀ (A : Fin 4 → E4 → C →L[ℂ] C) (B : E4 → C →L[ℂ] C),
      (∀ i : Fin 4, ContDiff ℝ ∞ (A i)) → ContDiff ℝ ∞ B →
    ∀ v g : E4 → C, MemLp v 2 μ → MemLp g 2 μ →
      let testAdj := fun (φ : E4 → C) (x : E4) =>
        -(∑ i : Fin 4, fderiv ℝ (fun y : E4 => (A i y).adjoint (φ y)) x (basis i)) +
          (B x).adjoint (φ x);
      (∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Integrable (fun x : E4 => inner ℂ (φ x) (g x)) μ ∧
        Integrable (fun x : E4 => inner ℂ (testAdj φ x) (v x)) μ ∧
        (∫ x : E4, inner ℂ (φ x) (g x) ∂μ) = ∫ x : E4, inner ℂ (testAdj φ x) (v x) ∂μ) →
    ∀ (k : E4 → ℝ), ContDiff ℝ ∞ k → HasCompactSupport k → ∀ ε : ℝ, 0 < ε →
      let m := fun (w : E4 → C) (x : E4) => ∫ z : E4, k z • w (x - ε • z) ∂μ;
      let Dk := fun (i : Fin 4) (z : E4) => fderiv ℝ k z (basis i);
      let ΔA := fun (i : Fin 4) (x z : E4) => A i x - A i (x - ε • z);
      let r := fun (i : Fin 4) (x z : E4) => (Dk i z / ε) • ΔA i x z (v (x - ε • z)) +
        k z • (fderiv ℝ (A i) (x - ε • z) (basis i)) (v (x - ε • z));
      let r0 := fun (x z : E4) => k z • (B x - B (x - ε • z)) (v (x - ε • z));
      ∀ x : E4, (∀ i : Fin 4, Integrable (r i x) μ) ∧ Integrable (r0 x) μ ∧
        (∑ i : Fin 4, A i x (fderiv ℝ (m v) x (basis i))) + B x (m v x) =
          m g x + (∑ i : Fin 4, ∫ z : E4, r i x z ∂μ) + ∫ z : E4, r0 x z ∂μ := by
  dsimp only
  intro A B hA hB v g hv hg hWeak k hk hkCompact ε hε x
  have hvLocal : LocallyIntegrable v μ := hv.locallyIntegrable (by norm_num)
  have hgLocal : LocallyIntegrable g μ := hg.locallyIntegrable (by norm_num)
  let K := scaledKernel k ε
  let S (y : E4) := K (x - y)
  let D (i : Fin 4) (y : E4) := fderiv ℝ K (x - y) (basis i)
  let DA (i : Fin 4) (y : E4) := fderiv ℝ (A i) y (basis i)
  let P (i : Fin 4) (y : E4) := D i y • A i x (v y)
  let Q (i : Fin 4) (y : E4) := D i y • A i y (v y) - S y • DA i y (v y)
  let R (i : Fin 4) (y : E4) := D i y • (A i x - A i y) (v y) + S y • DA i y (v y)
  let P0 (y : E4) := S y • B x (v y)
  let Q0 (y : E4) := S y • B y (v y)
  let R0 (y : E4) := S y • (B x - B y) (v y)
  let r (i : Fin 4) (z : E4) :=
    (fderiv ℝ k z (basis i) / ε) • (A i x - A i (x - ε • z)) (v (x - ε • z)) +
      k z • DA i (x - ε • z) (v (x - ε • z))
  let r0 (z : E4) := k z • (B x - B (x - ε • z)) (v (x - ε • z))
  change (∀ i : Fin 4, Integrable (r i) μ) ∧ Integrable r0 μ ∧
    (∑ i : Fin 4, A i x (fderiv ℝ (mollify k ε v) x (basis i))) + B x (mollify k ε v x) =
      mollify k ε g x + (∑ i : Fin 4, ∫ z : E4, r i z ∂μ) + ∫ z : E4, r0 z ∂μ
  have hK : ContDiff ℝ ∞ K := scaled_kernel_smooth k ε hk
  have hKCompact : HasCompactSupport K := scaled_kernel_compact k hε hkCompact
  have hReflect : Continuous (fun y : E4 => x - y) := continuous_const.sub continuous_id
  have hS : Continuous S := hK.continuous.comp hReflect
  have hSCompact : HasCompactSupport S := hKCompact.comp_homeomorph (Homeomorph.subLeft x)
  have hK'Deriv (i : Fin 4) : Continuous (fun y : E4 => fderiv ℝ K y (basis i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (basis i)).continuous.comp (hK.continuous_fderiv (by simp))
  have hD (i : Fin 4) : Continuous (D i) := (hK'Deriv i).comp hReflect
  have hDCompact (i : Fin 4) : HasCompactSupport (D i) :=
    (HasCompactSupport.fderiv_apply ℝ hKCompact (basis i)).comp_homeomorph (Homeomorph.subLeft x)
  have hDA (i : Fin 4) : Continuous (DA i) :=
    (ContinuousLinearMap.apply ℝ Operator (basis i)).continuous.comp
      ((hA i).continuous_fderiv (by simp))
  have hSg : Integrable (fun y : E4 => S y • g y) μ :=
    hKCompact.convolutionExists_right scalarAction.flip hgLocal hK.continuous x
  have hSv : Integrable (fun y : E4 => S y • v y) μ :=
    hKCompact.convolutionExists_right scalarAction.flip hvLocal hK.continuous x
  have hDv (i : Fin 4) : Integrable (fun y : E4 => D i y • v y) μ :=
    (HasCompactSupport.fderiv_apply ℝ hKCompact (basis i)).convolutionExists_right
      scalarAction.flip hvLocal (hK'Deriv i) x
  have hCorrection (i : Fin 4) : Integrable (fun y : E4 => S y • DA i y (v y)) μ :=
    weighted_operator_integrable S hS hSCompact (DA i) (hDA i) v hvLocal
  have hQ (i : Fin 4) : Integrable (Q i) μ :=
    (weighted_operator_integrable (D i) (hD i) (hDCompact i) (A i)
      (hA i).continuous v hvLocal).sub (hCorrection i)
  have hQ0 : Integrable Q0 μ :=
    weighted_operator_integrable S hS hSCompact B hB.continuous v hvLocal
  have hR (i : Fin 4) : Integrable (R i) μ :=
    (weighted_operator_integrable (D i) (hD i) (hDCompact i) (fun y => A i x - A i y)
      (continuous_const.sub (hA i).continuous) v hvLocal).add (hCorrection i)
  have hR0 : Integrable R0 μ :=
    weighted_operator_integrable S hS hSCompact (fun y => B x - B y)
      (continuous_const.sub hB.continuous) v hvLocal
  have hDensity : Integrable (fun y : E4 => (∑ i : Fin 4, Q i y) + Q0 y) μ :=
    (integrable_finsetSum Finset.univ (fun i _ => hQ i)).add hQ0
  have hWeakVector :
      mollify k ε g x = ∫ y : E4, (∑ i : Fin 4, Q i y) + Q0 y ∂μ := by
    apply (ext_iff_inner_left ℂ).mpr
    intro c
    obtain ⟨hTestSmooth, hTestCompact, _⟩ := reflected_kernel_test K hK hKCompact x c
    have hWeakTest := (hWeak (fun y : E4 => S y • c) hTestSmooth hTestCompact).2.2
    rw [mollify_physical k hε g x, ← integral_inner_left hSg c, ← integral_inner_left hDensity c]
    calc
      _ = ∫ y : E4, inner ℂ (S y • c) (g y) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y => inner_move_real_smul (S y) c (g y))
      _ = ∫ y : E4, inner ℂ (formalAdjoint A B (fun t : E4 => S t • c) y) (v y) ∂μ :=
        hWeakTest
      _ = _ := integral_congr_ae
        (Eventually.of_forall fun y => adjoint_reflected_pair A B hA (v y) c x y K hK hKCompact)
  have hAP (i : Fin 4) :
      A i x (fderiv ℝ (mollify k ε v) x (basis i)) = ∫ y : E4, P i y ∂μ := by
    rw [mollify_fderiv k hε hk hkCompact v hvLocal x i]
    calc
      A i x (∫ y : E4, D i y • v y ∂μ) = ∫ y : E4, A i x (D i y • v y) ∂μ :=
        (((A i x).restrictScalars ℝ).integral_comp_comm (hDv i)).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun y =>
        ((A i x).restrictScalars ℝ).map_smul (D i y) (v y))
  have hBP : B x (mollify k ε v x) = ∫ y : E4, P0 y ∂μ := by
    rw [mollify_physical k hε v x]
    calc
      B x (∫ y : E4, S y • v y ∂μ) = ∫ y : E4, B x (S y • v y) ∂μ :=
        (((B x).restrictScalars ℝ).integral_comp_comm hSv).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun y =>
        ((B x).restrictScalars ℝ).map_smul (S y) (v y))
  have hPSplit (i : Fin 4) : P i = fun y => Q i y + R i y := by
    funext y
    simp only [P, Q, R, sub_apply, smul_sub]
    abel
  have hP0Split : P0 = fun y => Q0 y + R0 y := by
    funext y
    simp only [P0, Q0, R0, sub_apply, smul_sub]
    abel
  have hWeakSum : mollify k ε g x = (∑ i : Fin 4, ∫ y : E4, Q i y ∂μ) + ∫ y : E4, Q0 y ∂μ := by
    rw [hWeakVector, integral_add (integrable_finsetSum Finset.univ (fun i _ => hQ i)) hQ0,
      integral_finsetSum Finset.univ (fun i _ => hQ i)]
  have hPR (i : Fin 4) : (∫ y : E4, P i y ∂μ) = (∫ y : E4, Q i y ∂μ) + ∫ y : E4, R i y ∂μ := by
    rw [hPSplit i, integral_add (hQ i) (hR i)]
  have hP0R : (∫ y : E4, P0 y ∂μ) = (∫ y : E4, Q0 y ∂μ) + ∫ y : E4, R0 y ∂μ := by
    rw [hP0Split, integral_add hQ0 hR0]
  have hPhysicalResult :
      (∑ i : Fin 4, A i x (fderiv ℝ (mollify k ε v) x (basis i))) + B x (mollify k ε v x) =
        mollify k ε g x + (∑ i : Fin 4, ∫ y : E4, R i y ∂μ) + ∫ y : E4, R0 y ∂μ := by
    simp_rw [hAP, hBP, hPR, hP0R, hWeakSum, Finset.sum_add_distrib]
    abel
  have hShift (z : E4) : x - (x - ε • z) = ε • z := by abel
  have hScaledR (i : Fin 4) :
      Integrable (r i) μ ∧ (∫ z : E4, r i z ∂μ) = ∫ y : E4, R i y ∂μ :=
    transport_scaled_integral x hε (hR i) (fun z => by
      simp only [R, r, D, S, K, hShift z, scaled_kernel_at_dilation k hε z,
        scaled_kernel_directional k hk hε z i, smul_add, smul_smul])
  have hScaledR0 : Integrable r0 μ ∧ (∫ z : E4, r0 z ∂μ) = ∫ y : E4, R0 y ∂μ :=
    transport_scaled_integral x hε hR0 (fun z => by
      simp only [R0, r0, S, K, hShift z, scaled_kernel_at_dilation k hε z, smul_smul])
  refine ⟨fun i => (hScaledR i).1, hScaledR0.1, ?_⟩
  have hIntegralR (i : Fin 4) : (∫ z : E4, r i z ∂μ) = ∫ y : E4, R i y ∂μ :=
    (hScaledR i).2
  simp_rw [hIntegralR, hScaledR0.2]
  exact hPhysicalResult

run_cmd recordBoundary "ACTUAL_POINTWISE_COMMUTATOR_AND_POSITIVE_COEFFICIENT_DERIVATIVE_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateFriedrichsPointwiseIdentity
