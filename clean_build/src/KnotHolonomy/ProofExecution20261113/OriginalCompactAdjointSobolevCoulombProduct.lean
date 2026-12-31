import KnotHolonomy.ProofExecution20261113.OriginalAdjointCoulombDomainIsItsActualCompleteWeakJetGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct

open scoped Convolution

private abbrev E4 := S4StereographicMetric.E4
private abbrev C₀ := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
private abbrev B : Set E4 := Metric.ball (0 : E4) 1
private abbrev μ : Measure E4 := (volume : Measure E4).restrict B
private abbrev b := S4StereographicMetric.basis
private abbrev dir {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (f : E4 → D) (i : Fin 4) (x : E4) : D := fderiv ℝ f x (b i)
private abbrev Test (ψ : E4 → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ B

local instance {D : Type*} [TopologicalSpace D] : SecondCountableTopologyEither E4 D :=
  secondCountableTopologyEither_of_left E4 D

private lemma finrank_E4 : Module.finrank ℝ E4 = 4 := by
  simp [E4, S4StereographicMetric.E4]

private lemma e4_repr (v : E4) : v = ∑ i : Fin 4, v i • b i := by
  ext j
  simp [b, S4StereographicMetric.basis, Finset.sum_apply, Pi.single_apply]

private lemma opNorm_le_sum_basis {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (L : E4 →L[ℝ] D) :
    ‖L‖ ≤ ∑ i : Fin 4, ‖L (b i)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound L (Finset.sum_nonneg fun i _ => norm_nonneg _) ?_
  intro v
  conv_lhs => rw [e4_repr v]
  rw [map_sum]
  calc
    ‖∑ i : Fin 4, L (v i • b i)‖ ≤ ∑ i : Fin 4, ‖L (v i • b i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin 4, ‖v i‖ * ‖L (b i)‖ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, norm_smul]
    _ ≤ ∑ i : Fin 4, ‖v‖ * ‖L (b i)‖ := by
      refine Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (norm_nonneg _)
    _ = (∑ i : Fin 4, ‖L (b i)‖) * ‖v‖ := by
      rw [← Finset.mul_sum, mul_comm]

private lemma eLpNorm_add_le_real {E : Type*} [NormedAddCommGroup E] {ν : Measure E4}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {f g : E4 → E}
    (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν) :
    eLpNorm (fun x => f x + g x) p ν ≤ eLpNorm f p ν + eLpNorm g p ν := by
  calc
    eLpNorm (fun x => f x + g x) p ν
        ≤ eLpNorm (fun x => ‖f x‖ + ‖g x‖) p ν := by
          refine eLpNorm_mono_ae (hf.add hg) (Eventually.of_forall fun x => ?_)
          rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact norm_add_le (f x) (g x)
    _ ≤ eLpNorm (fun x => ‖f x‖) p ν + eLpNorm (fun x => ‖g x‖) p ν :=
          eLpNorm_add_le (f := fun x => ‖f x‖) (g := fun x => ‖g x‖) hp1
    _ = eLpNorm f p ν + eLpNorm g p ν := by
          rw [eLpNorm_norm _ hf, eLpNorm_norm _ hg]

private lemma eLpNorm_finset_sum_le_real {E : Type*} [NormedAddCommGroup E] {ν : Measure E4}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {ι : Type*} (s : Finset ι) {f : ι → E4 → E}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) ν) :
    eLpNorm (fun x => ∑ i ∈ s, f i x) p ν ≤ ∑ i ∈ s, eLpNorm (f i) p ν := by
  calc
    eLpNorm (fun x => ∑ i ∈ s, f i x) p ν
        ≤ eLpNorm (fun x => ∑ i ∈ s, ‖f i x‖) p ν := by
          refine eLpNorm_mono_ae (Finset.aestronglyMeasurable_fun_sum s hf)
            (Eventually.of_forall fun x => ?_)
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
          exact norm_sum_le s (fun i => f i x)
    _ = eLpNorm (∑ i ∈ s, fun x => ‖f i x‖) p ν := by
          congr 1; funext x; rw [Finset.sum_apply]
    _ ≤ ∑ i ∈ s, eLpNorm (fun x => ‖f i x‖) p ν := eLpNorm_sum_le hp1
    _ = ∑ i ∈ s, eLpNorm (f i) p ν :=
          Finset.sum_congr rfl fun i hi => eLpNorm_norm _ (hf i hi)

private lemma eLpNorm_clm_eq_norm {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {ν : Measure E4} {p : ℝ≥0∞} {F : E4 → (E4 →L[ℝ] D)} (hF : Continuous F) :
    eLpNorm F p ν = eLpNorm (fun x => ‖F x‖) p ν :=
  (eLpNorm_norm F hF.aestronglyMeasurable).symm

/-! ### Part 1: Hestenes C¹ compact extension and smooth unit-ball Sobolev bound -/

private def chiExt : ContDiffBump (0 : E4) where
  rIn := 11 / 10
  rOut := 6 / 5
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def invPow (k : ℕ) (x : E4) : E4 := ((‖x‖ ^ 2) ^ k)⁻¹ • x

private def invPowDeriv (k : ℕ) (x : E4) : E4 →L[ℝ] E4 :=
  ((‖x‖ ^ 2) ^ k)⁻¹ • ContinuousLinearMap.id ℝ E4 +
    (-(2 * (k : ℝ) * ((‖x‖ ^ 2) ^ (k + 1))⁻¹)) •
      ContinuousLinearMap.smulRight (innerSL ℝ x) x

private lemma invPow_eq_self_of_norm_eq_one (k : ℕ) {x : E4} (hx : ‖x‖ = 1) :
    invPow k x = x := by
  simp [invPow, hx]

private lemma invPow_norm (k : ℕ) (x : E4) :
    ‖invPow k x‖ = ((‖x‖ ^ 2) ^ k)⁻¹ * ‖x‖ := by
  rw [invPow, norm_smul, Real.norm_of_nonneg (by positivity)]

private lemma hasFDerivAt_invPow {k : ℕ} (hk : 1 ≤ k) {x : E4} (hx : x ≠ 0) :
    HasFDerivAt (invPow k) (invPowDeriv k x) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
  have hsq : HasFDerivAt (fun y : E4 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro v
    simp [two_smul]
  have hpow : HasFDerivAt (fun y : E4 => (‖y‖ ^ 2) ^ k)
      (((k : ℝ) * (‖x‖ ^ 2) ^ (k - 1)) • ((2 : ℝ) • innerSL ℝ x)) x := by
    simpa [smul_smul] using hsq.pow k
  have hinv : HasFDerivAt (fun y : E4 => ((‖y‖ ^ 2) ^ k)⁻¹)
      ((-(((‖x‖ ^ 2) ^ k) ^ 2)⁻¹ * ((k : ℝ) * (‖x‖ ^ 2) ^ (k - 1) * (2 : ℝ))) • innerSL ℝ x) x := by
    have hc : HasFDerivAt (fun y : E4 => ((‖y‖ ^ 2) ^ k)⁻¹)
        ((-(((‖x‖ ^ 2) ^ k) ^ 2)⁻¹) • (((k : ℝ) * (‖x‖ ^ 2) ^ (k - 1)) • ((2 : ℝ) • innerSL ℝ x))) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_inv (pow_ne_zero k hsq_pos.ne')).comp_hasFDerivAt x hpow
    convert hc using 1
    apply ContinuousLinearMap.ext
    intro v
    simp [smul_smul, neg_smul, mul_assoc]
  have hsmul : HasFDerivAt (invPow k)
      (((‖x‖ ^ 2) ^ k)⁻¹ • ContinuousLinearMap.id ℝ E4 +
        ((-(((‖x‖ ^ 2) ^ k) ^ 2)⁻¹ * ((k : ℝ) * (‖x‖ ^ 2) ^ (k - 1) * (2 : ℝ))) •
          innerSL ℝ x).smulRight x) x :=
    hinv.smul (hasFDerivAt_id x)
  convert hsmul using 1
  apply ContinuousLinearMap.ext
  intro v
  change ((‖x‖ ^ 2) ^ k)⁻¹ • v +
      (-(2 * (k : ℝ) * ((‖x‖ ^ 2) ^ (k + 1))⁻¹)) • (⟪x, v⟫_ℝ • x) =
    ((‖x‖ ^ 2) ^ k)⁻¹ • v +
      ((-(((‖x‖ ^ 2) ^ k) ^ 2)⁻¹ * ((k : ℝ) * (‖x‖ ^ 2) ^ (k - 1) * (2 : ℝ))) * ⟪x, v⟫_ℝ) • x
  congr 1
  rw [smul_smul]
  congr 1
  have hpow_eq : (‖x‖ ^ 2) ^ k = (‖x‖ ^ 2) ^ (k - 1) * (‖x‖ ^ 2) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hpow_succ : (‖x‖ ^ 2) ^ (k + 1) = (‖x‖ ^ 2) ^ k * (‖x‖ ^ 2) := pow_succ _ _
  have hne : (‖x‖ ^ 2) ≠ 0 := hsq_pos.ne'
  have hne_km1 : (‖x‖ ^ 2) ^ (k - 1) ≠ 0 := pow_ne_zero _ hne
  rw [hpow_succ, hpow_eq]
  field_simp [hne, hne_km1]

private lemma contDiffAt_invPow (k : ℕ) {x : E4} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (invPow k) x := by
  have hsq : ContDiffAt ℝ ∞ (fun y : E4 => ‖y‖ ^ 2) x := (contDiff_norm_sq ℝ).contDiffAt
  have hpow : ContDiffAt ℝ ∞ (fun y : E4 => (‖y‖ ^ 2) ^ k) x := hsq.pow k
  have hinv : ContDiffAt ℝ ∞ (fun y : E4 => ((‖y‖ ^ 2) ^ k)⁻¹) x :=
    hpow.inv (pow_ne_zero k (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne')
  exact hinv.smul contDiffAt_id

private lemma det_fin_four_rankOne (a b x0 x1 x2 x3 : ℝ) :
    Matrix.det
      !![a + b * x0 * x0, b * x1 * x0, b * x2 * x0, b * x3 * x0;
         b * x0 * x1, a + b * x1 * x1, b * x2 * x1, b * x3 * x1;
         b * x0 * x2, b * x1 * x2, a + b * x2 * x2, b * x3 * x2;
         b * x0 * x3, b * x1 * x3, b * x2 * x3, a + b * x3 * x3] =
      a ^ 3 * (a + b * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2)) := by
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
      !![a + b * x0 * x0, b * x1 * x0, b * x2 * x0, b * x3 * x0;
         b * x0 * x1, a + b * x1 * x1, b * x2 * x1, b * x3 * x1;
         b * x0 * x2, b * x1 * x2, a + b * x2 * x2, b * x3 * x2;
         b * x0 * x3, b * x1 * x3, b * x2 * x3, a + b * x3 * x3]
  change M.det = _
  have hs00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have hs01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have hs02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have hs10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have hs11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have hs12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have hs20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have hs21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have hs22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have hs30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have hs31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have hs32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have h00 : M 0 0 = a + b * x0 * x0 := rfl
  have h01 : M 0 1 = b * x1 * x0 := rfl
  have h02 : M 0 2 = b * x2 * x0 := rfl
  have h03 : M 0 3 = b * x3 * x0 := rfl
  have h10 : M 1 0 = b * x0 * x1 := rfl
  have h11 : M 1 1 = a + b * x1 * x1 := rfl
  have h12 : M 1 2 = b * x2 * x1 := rfl
  have h13 : M 1 3 = b * x3 * x1 := rfl
  have h20 : M 2 0 = b * x0 * x2 := rfl
  have h21 : M 2 1 = b * x1 * x2 := rfl
  have h22 : M 2 2 = a + b * x2 * x2 := rfl
  have h23 : M 2 3 = b * x3 * x2 := rfl
  have h30 : M 3 0 = b * x0 * x3 := rfl
  have h31 : M 3 1 = b * x1 * x3 := rfl
  have h32 : M 3 2 = b * x2 * x3 := rfl
  have h33 : M 3 3 = a + b * x3 * x3 := rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
    hs00, hs01, hs02, hs10, hs11, hs12, hs20, hs21, hs22, hs30, hs31, hs32,
    Fin.val_zero, Fin.val_one, Fin.val_two, hv3,
    h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
  ring

private lemma det_id_add_rankOne (a b : ℝ) (x : E4) :
    LinearMap.det
      ((a • ContinuousLinearMap.id ℝ E4 +
        b • ContinuousLinearMap.smulRight (innerSL ℝ x) x).toLinearMap) =
      a ^ 3 * (a + b * ‖x‖ ^ 2) := by
  let B4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [← LinearMap.det_toMatrix B4]
  have hM : LinearMap.toMatrix B4 B4
      ((a • ContinuousLinearMap.id ℝ E4 +
        b • ContinuousLinearMap.smulRight (innerSL ℝ x) x).toLinearMap) =
      !![a + b * x 0 * x 0, b * x 1 * x 0, b * x 2 * x 0, b * x 3 * x 0;
         b * x 0 * x 1, a + b * x 1 * x 1, b * x 2 * x 1, b * x 3 * x 1;
         b * x 0 * x 2, b * x 1 * x 2, a + b * x 2 * x 2, b * x 3 * x 2;
         b * x 0 * x 3, b * x 1 * x 3, b * x 2 * x 3, a + b * x 3 * x 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [B4, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr, EuclideanSpace.inner_single_right]; try ring)
  rw [hM, det_fin_four_rankOne]
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  rw [hnorm]

private lemma abs_det_invPowDeriv {k : ℕ} (hk : 1 ≤ k) {x : E4} (hx : x ≠ 0) :
    |(invPowDeriv k x).toLinearMap.det| = (2 * (k : ℝ) - 1) / (‖x‖ ^ 2) ^ (4 * k) := by
  rw [invPowDeriv, det_id_add_rankOne]
  have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hne : (‖x‖ ^ 2) ≠ 0 := hsq_pos.ne'
  have hval :
      (((‖x‖ ^ 2) ^ k)⁻¹) ^ 3 *
          (((‖x‖ ^ 2) ^ k)⁻¹ + -(2 * (k : ℝ) * ((‖x‖ ^ 2) ^ (k + 1))⁻¹) * ‖x‖ ^ 2) =
        -((2 * (k : ℝ) - 1) / (‖x‖ ^ 2) ^ (4 * k)) := by
    rw [pow_succ, show 4 * k = k + k + k + k by omega]
    simp only [pow_add]
    field_simp [hne]
    ring
  rw [hval, abs_neg, abs_of_nonneg]
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact div_nonneg (by linarith) (pow_nonneg hsq_pos.le _)

private lemma hestenes_deriv_match {x : E4} (hx : ‖x‖ = 1) :
    (2 : ℝ) • invPowDeriv 1 x - invPowDeriv 2 x = ContinuousLinearMap.id ℝ E4 := by
  apply ContinuousLinearMap.ext
  intro v
  simp [invPowDeriv, hx]; module

private def extOuter {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (f : E4 → D) (x : E4) : D :=
  chiExt x • ((2 : ℝ) • f (invPow 1 x) - f (invPow 2 x))

private def extFun {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (f : E4 → D) (x : E4) : D :=
  if ‖x‖ ≤ 1 then f x else extOuter f x

private def extDeriv {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (f : E4 → D) (x : E4) : E4 →L[ℝ] D :=
  if ‖x‖ ≤ 1 then fderiv ℝ f x else fderiv ℝ (extOuter f) x

private lemma extOuter_contDiffAt {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : E4 → D} (hf : ContDiff ℝ ∞ f) {x : E4} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (extOuter f) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y => f (invPow 1 y)) x :=
    hf.contDiffAt.comp x (contDiffAt_invPow 1 hx)
  have h2 : ContDiffAt ℝ ∞ (fun y => f (invPow 2 y)) x :=
    hf.contDiffAt.comp x (contDiffAt_invPow 2 hx)
  exact chiExt.contDiff.contDiffAt.smul ((h1.const_smul (2 : ℝ)).sub h2)

private lemma extOuter_eq_and_fderiv_on_sphere {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : E4 → D} (hf : ContDiff ℝ ∞ f)
    {x : E4} (hx : ‖x‖ = 1) :
    extOuter f x = f x ∧ HasFDerivAt (extOuter f) (fderiv ℝ f x) x := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hx_in : x ∈ Metric.ball (0 : E4) chiExt.rIn := by
    simp only [chiExt, Metric.mem_ball, dist_zero_right, hx]
    norm_num
  have hchi : chiExt =ᶠ[𝓝 x] 1 := chiExt.eventuallyEq_one_of_mem_ball hx_in
  have hval : extOuter f x = f x := by
    have hcx : chiExt x = 1 := hchi.self_of_nhds
    simp [extOuter, hcx, invPow_eq_self_of_norm_eq_one 1 hx,
      invPow_eq_self_of_norm_eq_one 2 hx]; module
  have hloc : extOuter f =ᶠ[𝓝 x] (fun y => (2 : ℝ) • f (invPow 1 y) - f (invPow 2 y)) := by
    filter_upwards [hchi] with y hy
    simp [extOuter, hy]
  have hd1 : HasFDerivAt (fun y => f (invPow 1 y))
      ((fderiv ℝ f x).comp (invPowDeriv 1 x)) x := by
    have hcomp := (hf.differentiable (by simp) (invPow 1 x)).hasFDerivAt.comp x
      (hasFDerivAt_invPow (by norm_num) hx0)
    rwa [invPow_eq_self_of_norm_eq_one 1 hx] at hcomp
  have hd2 : HasFDerivAt (fun y => f (invPow 2 y))
      ((fderiv ℝ f x).comp (invPowDeriv 2 x)) x := by
    have hcomp := (hf.differentiable (by simp) (invPow 2 x)).hasFDerivAt.comp x
      (hasFDerivAt_invPow (by norm_num) hx0)
    rwa [invPow_eq_self_of_norm_eq_one 2 hx] at hcomp
  have hcomb : HasFDerivAt (fun y => (2 : ℝ) • f (invPow 1 y) - f (invPow 2 y))
      ((2 : ℝ) • ((fderiv ℝ f x).comp (invPowDeriv 1 x)) -
        ((fderiv ℝ f x).comp (invPowDeriv 2 x))) x :=
    (hd1.const_smul (2 : ℝ)).sub hd2
  have hcomb' :
      (2 : ℝ) • ((fderiv ℝ f x).comp (invPowDeriv 1 x)) -
        ((fderiv ℝ f x).comp (invPowDeriv 2 x)) = fderiv ℝ f x := by
    rw [← ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_sub,
      hestenes_deriv_match hx, ContinuousLinearMap.comp_id]
  rw [hcomb'] at hcomb
  exact ⟨hval, hcomb.congr_of_eventuallyEq hloc⟩

private lemma hasFDerivAt_extFun {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : E4 → D} (hf : ContDiff ℝ ∞ f) (x : E4) :
    HasFDerivAt (extFun f) (extDeriv f x) x := by
  rcases lt_trichotomy ‖x‖ 1 with hlt | heq | hgt
  · have hle : ‖x‖ ≤ 1 := hlt.le
    have hev : extFun f =ᶠ[𝓝 x] f := by
      have hmem : Metric.ball (0 : E4) 1 ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds (by simpa using hlt)
      filter_upwards [hmem] with y hy
      have hy' : ‖y‖ ≤ 1 := le_of_lt (by simpa using hy)
      simp [extFun, hy']
    simp only [extDeriv, hle, ↓reduceIte]
    exact (hf.differentiable (by simp) x).hasFDerivAt.congr_of_eventuallyEq hev
  · have hle : ‖x‖ ≤ 1 := heq.le
    simp only [extDeriv, hle, ↓reduceIte]
    obtain ⟨hval, houter⟩ := extOuter_eq_and_fderiv_on_sphere hf heq
    have hf_d : HasFDerivAt f (fderiv ℝ f x) x := (hf.differentiable (by simp) x).hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO] at hf_d houter ⊢
    rw [Asymptotics.isLittleO_iff] at hf_d houter ⊢
    intro c hc
    filter_upwards [hf_d hc, houter hc] with y hy1 hy2
    by_cases hy : ‖y‖ ≤ 1
    · simp only [extFun, hy, hle, ↓reduceIte]
      exact hy1
    · simp only [extFun, hy, hle, ↓reduceIte]
      rw [← hval]
      exact hy2
  · have hnle : ¬ (‖x‖ ≤ 1) := not_le.mpr hgt
    have hx0 : x ≠ 0 := by intro h; simp [h] at hgt; linarith
    have hev : extFun f =ᶠ[𝓝 x] extOuter f := by
      have hopen : IsOpen {y : E4 | 1 < ‖y‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hgt] with y hy
      simp [extFun, not_le.mpr hy]
    simp only [extDeriv, hnle, ↓reduceIte]
    exact ((extOuter_contDiffAt hf hx0).differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq hev

private lemma contDiff_one_extFun {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : E4 → D} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ 1 (extFun f) := by
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨extDeriv f, ?_, fun x => hasFDerivAt_extFun hf x⟩
  have hClosed1 : IsClosed (Metric.closedBall (0 : E4) 1) := Metric.isClosed_closedBall
  have hClosed2 : IsClosed ((Metric.ball (0 : E4) 1)ᶜ) := Metric.isOpen_ball.isClosed_compl
  have hUnion : Metric.closedBall (0 : E4) 1 ∪ (Metric.ball (0 : E4) 1)ᶜ = Set.univ := by
    ext x
    simp only [Set.mem_union, Metric.mem_closedBall, Set.mem_compl_iff, Metric.mem_ball,
      dist_zero_right, Set.mem_univ, iff_true]
    by_cases h : ‖x‖ < 1
    · exact Or.inl h.le
    · exact Or.inr h
  have hCont1 : ContinuousOn (extDeriv f) (Metric.closedBall (0 : E4) 1) := by
    refine (hf.continuous_fderiv (by simp)).continuousOn.congr ?_
    intro x hx
    have hx' : ‖x‖ ≤ 1 := by simpa using hx
    simp [extDeriv, hx']
  have hCont2 : ContinuousOn (extDeriv f) ((Metric.ball (0 : E4) 1)ᶜ) := by
    have hOpen0 : IsOpen ({0}ᶜ : Set E4) := isClosed_singleton.isOpen_compl
    have hSub : (Metric.ball (0 : E4) 1)ᶜ ⊆ ({0}ᶜ : Set E4) := by
      intro x hx
      simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt,
        Set.mem_singleton_iff] at hx ⊢
      intro h0
      simp [h0] at hx
      linarith
    have hCD : ContDiffOn ℝ ∞ (extOuter f) ({0}ᶜ : Set E4) := fun x hx =>
      (extOuter_contDiffAt hf hx).contDiffWithinAt
    have hCF : ContinuousOn (fderiv ℝ (extOuter f)) ((Metric.ball (0 : E4) 1)ᶜ) := by
      have hF : ContinuousOn (fderivWithin ℝ (extOuter f) ({0}ᶜ : Set E4)) ({0}ᶜ : Set E4) :=
        hCD.continuousOn_fderivWithin hOpen0.uniqueDiffOn (by simp)
      refine (hF.mono hSub).congr ?_
      intro x hx
      exact (fderivWithin_of_isOpen hOpen0 (hSub hx)).symm
    refine hCF.congr ?_
    intro x hx
    have hx' : 1 ≤ ‖x‖ := by simpa using hx
    rcases hx'.eq_or_lt with heq | hlt
    · have hle : ‖x‖ ≤ 1 := heq.symm.le
      simp only [extDeriv, hle, ↓reduceIte, (extOuter_eq_and_fderiv_on_sphere hf heq.symm).2.fderiv]
    · simp [extDeriv, not_le.mpr hlt]
  rw [← continuousOn_univ, ← hUnion]
  exact hCont1.union_of_isClosed hCont2 hClosed1 hClosed2

private lemma hasCompactSupport_extFun {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (f : E4 → D) :
    HasCompactSupport (extFun f) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (6 / 5)) ?_
  intro x hx
  simp only [Function.mem_support, Metric.mem_closedBall, dist_zero_right] at hx ⊢
  by_contra hgt
  have hgt' : 6 / 5 < ‖x‖ := lt_of_not_ge hgt
  have hnle : ¬ (‖x‖ ≤ 1) := by linarith
  have hchi0 : chiExt x = 0 := by
    by_contra hne
    have hmem : x ∈ Function.support chiExt := hne
    rw [chiExt.support_eq] at hmem
    simp [chiExt] at hmem
    linarith
  exact hx (by simp [extFun, hnle, extOuter, hchi0])

private abbrev annulusA : Set E4 := {x : E4 | 1 < ‖x‖ ∧ ‖x‖ < 6 / 5}

private lemma isOpen_annulusA : IsOpen annulusA :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private lemma invPow_injOn_annulusA {k : ℕ} (hk : 1 ≤ k) : Set.InjOn (invPow k) annulusA := by
  intro x hx y hy hxy
  have hnx : 0 < ‖x‖ := lt_trans zero_lt_one hx.1
  have hny : 0 < ‖y‖ := lt_trans zero_lt_one hy.1
  have hnorm : ‖invPow k x‖ = ‖invPow k y‖ := congrArg norm hxy
  rw [invPow_norm, invPow_norm] at hnorm
  have hpow_eq : ‖x‖ ^ (2 * k - 1) = ‖y‖ ^ (2 * k - 1) := by
    have h1 : ∀ z : E4, 0 < ‖z‖ → ((‖z‖ ^ 2) ^ k)⁻¹ * ‖z‖ = (‖z‖ ^ (2 * k - 1))⁻¹ := by
      intro z hz
      conv_lhs => rw [← pow_mul, show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ hz.ne', mul_one]
    rw [h1 x hnx, h1 y hny] at hnorm
    exact inv_injective hnorm
  have hnorm_eq : ‖x‖ = ‖y‖ := by
    rcases lt_trichotomy ‖x‖ ‖y‖ with hlt | heq | hgt
    · exfalso; exact (pow_lt_pow_left₀ hlt hnx.le (by omega)).ne hpow_eq
    · exact heq
    · exfalso; exact (pow_lt_pow_left₀ hgt hny.le (by omega)).ne hpow_eq.symm
  have hcoef : ((‖x‖ ^ 2) ^ k)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero k (sq_pos_of_pos hnx).ne')
  unfold invPow at hxy
  rw [hnorm_eq] at hxy
  exact smul_right_injective E4 (by rwa [← hnorm_eq]) hxy

private lemma invPow_mapsTo_ball {k : ℕ} (hk : 1 ≤ k) :
    Set.MapsTo (invPow k) annulusA B := by
  intro x hx
  simp only [B, Metric.mem_ball, dist_zero_right]
  rw [invPow_norm]
  have hnx : 1 < ‖x‖ := hx.1
  have hpow : ‖x‖ < (‖x‖ ^ 2) ^ k := by
    rw [← pow_mul]
    have h2k : 1 < 2 * k := by omega
    calc
      ‖x‖ = ‖x‖ ^ 1 := (pow_one _).symm
      _ < ‖x‖ ^ (2 * k) := pow_lt_pow_right₀ hnx h2k
  have hpos : 0 < (‖x‖ ^ 2) ^ k := lt_trans (lt_trans zero_lt_one hnx) hpow
  rw [inv_mul_lt_iff₀ hpos, mul_one]
  exact hpow

private lemma eLpNorm_comp_invPow_annulusA {D : Type*} [NormedAddCommGroup D]
    {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 ≤ p)
    {G : E4 → D} (hG : Continuous G) :
    eLpNorm (fun x => G (invPow k x)) (ENNReal.ofReal p) (volume.restrict annulusA) ≤
      ENNReal.ofReal ((((6 / 5 : ℝ) ^ 2) ^ (4 * k)) ^ (1 / p)) *
        eLpNorm G (ENNReal.ofReal p) μ := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hep0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hepTop : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hContA : ContinuousOn (fun x => G (invPow k x)) annulusA := by
    intro x hx
    have hx0 : x ≠ 0 := by intro h; subst h; norm_num at hx
    exact (hG.continuousAt.comp (contDiffAt_invPow k hx0).continuousAt).continuousWithinAt
  have hMeasA : AEStronglyMeasurable (fun x => G (invPow k x)) (volume.restrict annulusA) :=
    hContA.aestronglyMeasurable isOpen_annulusA.measurableSet
  have hMeasB : AEStronglyMeasurable G μ := hG.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hep0 hepTop hMeasA,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hep0 hepTop hMeasB, htoReal]
  let c : ℝ := 1 / ((6 / 5 : ℝ) ^ 2) ^ (4 * k)
  have hDeriv : ∀ x ∈ annulusA, HasFDerivWithinAt (invPow k) (invPowDeriv k x) annulusA x := by
    intro x hx
    have hx0 : x ≠ 0 := by intro h; subst h; norm_num at hx
    exact (hasFDerivAt_invPow hk hx0).hasFDerivWithinAt
  have hDet : ∀ x ∈ annulusA, c ≤ |(invPowDeriv k x).toLinearMap.det| := by
    intro x hx
    have hx0 : x ≠ 0 := by intro h; subst h; norm_num at hx
    rw [abs_det_invPowDeriv hk hx0]
    have h1 : (1 : ℝ) ≤ 2 * (k : ℝ) - 1 := by
      have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h2 : (‖x‖ ^ 2) ^ (4 * k) ≤ ((6 / 5 : ℝ) ^ 2) ^ (4 * k) := by
      gcongr
      exact hx.2.le
    calc
      c = 1 / ((6 / 5 : ℝ) ^ 2) ^ (4 * k) := rfl
      _ ≤ 1 / (‖x‖ ^ 2) ^ (4 * k) := by gcongr
      _ ≤ (2 * (k : ℝ) - 1) / (‖x‖ ^ 2) ^ (4 * k) := by gcongr
  have hLint :
      ENNReal.ofReal c * ∫⁻ x in annulusA, ‖G (invPow k x)‖ₑ ^ p ∂volume ≤
        ∫⁻ y in B, ‖G y‖ₑ ^ p ∂volume := by
    calc
      ENNReal.ofReal c * ∫⁻ x in annulusA, ‖G (invPow k x)‖ₑ ^ p ∂volume
          = ∫⁻ x in annulusA, ENNReal.ofReal c * ‖G (invPow k x)‖ₑ ^ p ∂volume :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ x in annulusA,
            ENNReal.ofReal |(invPowDeriv k x).toLinearMap.det| * ‖G (invPow k x)‖ₑ ^ p ∂volume := by
            refine setLIntegral_mono_ae' isOpen_annulusA.measurableSet (Eventually.of_forall ?_)
            intro x hx
            exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hDet x hx)) bot_le
      _ = ∫⁻ y in invPow k '' annulusA, ‖G y‖ₑ ^ p ∂volume :=
            (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume isOpen_annulusA.measurableSet
              hDeriv (invPow_injOn_annulusA hk) (fun y => ‖G y‖ₑ ^ p)).symm
      _ ≤ ∫⁻ y in B, ‖G y‖ₑ ^ p ∂volume :=
            lintegral_mono_set (invPow_mapsTo_ball hk).image_subset
  have hLint' :
      ∫⁻ x in annulusA, ‖G (invPow k x)‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal (((6 / 5 : ℝ) ^ 2) ^ (4 * k)) * ∫⁻ y in B, ‖G y‖ₑ ^ p ∂volume := by
    have hmul : ENNReal.ofReal (((6 / 5 : ℝ) ^ 2) ^ (4 * k)) * ENNReal.ofReal c = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      simp [c]
    calc
      ∫⁻ x in annulusA, ‖G (invPow k x)‖ₑ ^ p ∂volume
          = (ENNReal.ofReal (((6 / 5 : ℝ) ^ 2) ^ (4 * k)) * ENNReal.ofReal c) *
              ∫⁻ x in annulusA, ‖G (invPow k x)‖ₑ ^ p ∂volume := by rw [hmul, one_mul]
      _ = ENNReal.ofReal (((6 / 5 : ℝ) ^ 2) ^ (4 * k)) *
            (ENNReal.ofReal c * ∫⁻ x in annulusA, ‖G (invPow k x)‖ₑ ^ p ∂volume) := mul_assoc _ _ _
      _ ≤ ENNReal.ofReal (((6 / 5 : ℝ) ^ 2) ^ (4 * k)) * ∫⁻ y in B, ‖G y‖ₑ ^ p ∂volume :=
            mul_le_mul_of_nonneg_left hLint bot_le
  calc
    (∫⁻ x in annulusA, ‖G (invPow k x)‖ₑ ^ p ∂volume) ^ (1 / p)
        ≤ (ENNReal.ofReal (((6 / 5 : ℝ) ^ 2) ^ (4 * k)) * ∫⁻ y in B, ‖G y‖ₑ ^ p ∂volume) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hLint' (by positivity)
    _ = ENNReal.ofReal (((6 / 5 : ℝ) ^ 2) ^ (4 * k)) ^ (1 / p) *
          (∫⁻ y in B, ‖G y‖ₑ ^ p ∂volume) ^ (1 / p) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal ((((6 / 5 : ℝ) ^ 2) ^ (4 * k)) ^ (1 / p)) *
          (∫⁻ y in B, ‖G y‖ₑ ^ p ∂volume) ^ (1 / p) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]

private lemma smooth_unit_ball_sobolev_bound
    (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (p : ℝ) (hp₂ : 2 ≤ p) (hp₄ : p < 4) :
    let ep := ENNReal.ofReal p
    let eq := ENNReal.ofReal (4 * p / (4 - p))
    ∃ C > (0 : ℝ), ∀ (f : E4 → D), ContDiff ℝ ∞ f →
      eLpNorm f eq μ ≤
        ENNReal.ofReal C *
          (eLpNorm f ep μ + ∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ) := by
  intro ep eq
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  have h4p : 0 < 4 - p := by linarith
  have hep1 : 1 ≤ ep := by simpa [ep] using ENNReal.ofReal_le_ofReal hp1
  have : Fact (1 ≤ ep) := ⟨hep1⟩
  let pnn : ℝ≥0 := ⟨p, hp_pos.le⟩
  let qnn : ℝ≥0 := ⟨4 * p / (4 - p), by positivity⟩
  have hp_coe : (pnn : ℝ≥0∞) = ep := by
    change (pnn : ℝ≥0∞) = ENNReal.ofReal p
    rw [ENNReal.ofReal_eq_coe_nnreal hp_pos.le]; rfl
  have hq_coe : (qnn : ℝ≥0∞) = eq := by
    change (qnn : ℝ≥0∞) = ENNReal.ofReal (4 * p / (4 - p))
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl
  obtain ⟨zχ, _, hzχ⟩ := (isCompact_closedBall (0 : E4) (6 / 5)).exists_isMaxOn
    ⟨0, by simp only [Metric.mem_closedBall, dist_self]; norm_num⟩
    ((chiExt.contDiff (n := (1 : ℕ∞))).continuous_fderiv one_ne_zero).norm.continuousOn
  let Mχ : ℝ := max 1 ‖fderiv ℝ chiExt zχ‖
  have hMχ_pos : 0 < Mχ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hchi_le : ∀ x, ‖chiExt x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg chiExt.nonneg]
    exact chiExt.le_one
  have hdchi_le : ∀ x ∈ annulusA, ‖fderiv ℝ chiExt x‖ ≤ Mχ := fun x hx =>
    (hzχ (by simp [Metric.mem_closedBall, dist_zero_right, hx.2.le])).trans (le_max_right _ _)
  have hdinv_le : ∀ (k : ℕ) (x : E4), x ∈ annulusA → ‖invPowDeriv k x‖ ≤ 1 + 2 * (k : ℝ) := by
    intro k x hx
    have hx1 : 1 ≤ ‖x‖ := hx.1.le
    have hsq1 : 1 ≤ ‖x‖ ^ 2 := one_le_pow₀ hx1
    have hpow1 : 1 ≤ (‖x‖ ^ 2) ^ k := one_le_pow₀ hsq1
    have hR : ‖ContinuousLinearMap.smulRight (innerSL ℝ x) x‖ ≤ ‖x‖ ^ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v => ?_
      simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
        Real.norm_eq_abs]
      calc
        |⟪x, v⟫_ℝ| * ‖x‖ ≤ (‖x‖ * ‖v‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x v) (norm_nonneg _)
        _ = ‖x‖ ^ 2 * ‖v‖ := by ring
    calc
      ‖invPowDeriv k x‖
          ≤ ‖((‖x‖ ^ 2) ^ k)⁻¹ • ContinuousLinearMap.id ℝ E4‖ +
            ‖(-(2 * (k : ℝ) * ((‖x‖ ^ 2) ^ (k + 1))⁻¹)) •
              ContinuousLinearMap.smulRight (innerSL ℝ x) x‖ := norm_add_le _ _
      _ ≤ 1 + 2 * (k : ℝ) := by
        refine add_le_add ?_ ?_
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          calc
            ((‖x‖ ^ 2) ^ k)⁻¹ * ‖ContinuousLinearMap.id ℝ E4‖
                ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ hpow1)
                  ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        · rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
          calc
            2 * (k : ℝ) * ((‖x‖ ^ 2) ^ (k + 1))⁻¹ *
                ‖ContinuousLinearMap.smulRight (innerSL ℝ x) x‖
                ≤ 2 * (k : ℝ) * ((‖x‖ ^ 2) ^ (k + 1))⁻¹ * (‖x‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hR (by positivity)
            _ = 2 * (k : ℝ) * ((‖x‖ ^ 2) ^ k)⁻¹ := by
              rw [pow_succ]
              have hne : ‖x‖ ^ 2 ≠ 0 := by positivity
              field_simp [hne]
            _ ≤ 2 * (k : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hpow1) (by positivity)
            _ = 2 * (k : ℝ) := mul_one _
  let Csob : ℝ := (MeasureTheory.SNormLESNormFDerivOfEqConst D (volume : Measure E4) pnn : ℝ)
  let J1 : ℝ := (((6 / 5 : ℝ) ^ 2) ^ (4 * 1)) ^ (1 / p)
  let J2 : ℝ := (((6 / 5 : ℝ) ^ 2) ^ (4 * 2)) ^ (1 / p)
  let K : ℝ := max (1 + 6 * J1 + 5 * J2) (2 * Mχ * J1 + Mχ * J2)
  let C : ℝ := max 1 (Csob * K)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun f hf => ?_⟩
  have hC1 : ContDiff ℝ 1 (extFun f) := contDiff_one_extFun hf
  have hSupp : HasCompactSupport (extFun f) := hasCompactSupport_extFun f
  have hSob : eLpNorm (extFun f) eq volume ≤
      ENNReal.ofReal Csob * eLpNorm (fderiv ℝ (extFun f)) ep volume := by
    have hp' : (qnn : ℝ)⁻¹ = (pnn : ℝ)⁻¹ - (Module.finrank ℝ E4 : ℝ)⁻¹ := by
      rw [finrank_E4]
      change (4 * p / (4 - p))⁻¹ = p⁻¹ - (4 : ℝ)⁻¹
      field_simp [hp_pos.ne', h4p.ne']
    have hS := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq (F := D) (volume : Measure E4)
      hC1 hSupp (p := pnn) (p' := qnn) (by exact_mod_cast hp1) (by rw [finrank_E4]; norm_num) hp'
    rw [hq_coe, hp_coe] at hS
    simpa [Csob, ENNReal.ofReal_coe_nnreal] using hS
  have hRes : eLpNorm f eq μ ≤ eLpNorm (extFun f) eq volume := by
    calc
      eLpNorm f eq μ = eLpNorm (extFun f) eq μ := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
        have hx' : ‖x‖ ≤ 1 := le_of_lt (by simpa [B] using hx)
        simp [extFun, hx']
      _ ≤ eLpNorm (extFun f) eq volume := eLpNorm_mono_measure _ Measure.restrict_le_self
  have hZeroOutside : ∀ x : E4, 6 / 5 < ‖x‖ → fderiv ℝ (extFun f) x = 0 := by
    intro x hx
    have hloc : extFun f =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen {y : E4 | 6 / 5 < ‖y‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hx] with y hy
      have hnle : ¬ (‖y‖ ≤ 1) := by linarith
      have hchi0 : chiExt y = 0 := by
        by_contra hne
        have hmem : y ∈ Function.support chiExt := hne
        rw [chiExt.support_eq] at hmem
        simp [chiExt] at hmem
        linarith
      simp [extFun, hnle, extOuter, hchi0]
    simpa using hloc.fderiv_eq
  have hAeSplit :
      (fun x => fderiv ℝ (extFun f) x) =ᵐ[volume]
        (fun x => B.indicator (fderiv ℝ (extFun f)) x +
          annulusA.indicator (fderiv ℝ (extFun f)) x) := by
    have hSph1 : volume (Metric.sphere (0 : E4) 1) = 0 := Measure.addHaar_sphere volume 0 1
    have hSph2 : volume (Metric.sphere (0 : E4) (6 / 5)) = 0 :=
      Measure.addHaar_sphere volume 0 (6 / 5)
    have hCompl : ∀ᵐ x ∂(volume : Measure E4), ‖x‖ ≠ 1 ∧ ‖x‖ ≠ 6 / 5 := by
      have h1 : ∀ᵐ x ∂(volume : Measure E4), x ∉ Metric.sphere (0 : E4) 1 :=
        compl_mem_ae_iff.mpr (by simpa using hSph1)
      have h2 : ∀ᵐ x ∂(volume : Measure E4), x ∉ Metric.sphere (0 : E4) (6 / 5) :=
        compl_mem_ae_iff.mpr (by simpa using hSph2)
      filter_upwards [h1, h2] with x hx1 hx2
      simp only [Metric.mem_sphere, dist_zero_right] at hx1 hx2
      exact ⟨hx1, hx2⟩
    filter_upwards [hCompl] with x ⟨hx1, hx2⟩
    rcases lt_or_gt_of_ne hx1 with hlt1 | hgt1
    · have hB : x ∈ B := by simpa [B] using hlt1
      have hA : x ∉ annulusA := fun h => not_lt_of_gt hlt1 h.1
      simp [Set.indicator_of_mem hB, Set.indicator_of_notMem hA]
    · have hB : x ∉ B := by simp [B, not_lt.mpr hgt1.le]
      rcases lt_or_gt_of_ne hx2 with hlt2 | hgt2
      · have hA : x ∈ annulusA := ⟨hgt1, hlt2⟩
        simp [Set.indicator_of_notMem hB, Set.indicator_of_mem hA]
      · have hA : x ∉ annulusA := fun h => not_lt_of_gt hgt2 h.2
        simp [Set.indicator_of_notMem hB, Set.indicator_of_notMem hA, hZeroOutside x hgt2]
  have hContF : Continuous (fderiv ℝ (extFun f)) := hC1.continuous_fderiv one_ne_zero
  have hSplitNorm :
      eLpNorm (fderiv ℝ (extFun f)) ep volume ≤
        eLpNorm (fderiv ℝ (extFun f)) ep μ +
        eLpNorm (fderiv ℝ (extFun f)) ep (volume.restrict annulusA) := by
    let G : E4 → ℝ := fun x => ‖fderiv ℝ (extFun f) x‖
    have hG_ae : G =ᵐ[volume] fun x => B.indicator G x + annulusA.indicator G x := by
      filter_upwards [hAeSplit] with x hx
      dsimp only [G]
      rw [hx]
      by_cases hxB : x ∈ B
      · have hxA : x ∉ annulusA := fun h => not_lt_of_gt (by simpa [B] using hxB) h.1
        simp [Set.indicator_of_mem hxB, Set.indicator_of_notMem hxA]
      · by_cases hxA : x ∈ annulusA
        · simp [Set.indicator_of_notMem hxB, Set.indicator_of_mem hxA]
        · simp [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxA]
    have h1 : eLpNorm (fderiv ℝ (extFun f)) ep volume = eLpNorm G ep volume :=
      eLpNorm_clm_eq_norm hContF
    have h2 : eLpNorm (fderiv ℝ (extFun f)) ep μ = eLpNorm G ep μ :=
      eLpNorm_clm_eq_norm hContF
    have h3 : eLpNorm (fderiv ℝ (extFun f)) ep (volume.restrict annulusA) =
        eLpNorm G ep (volume.restrict annulusA) :=
      eLpNorm_clm_eq_norm hContF
    rw [h1, h2, h3, eLpNorm_congr_ae hG_ae]
    calc
      eLpNorm (fun x => B.indicator G x + annulusA.indicator G x) ep volume
          = eLpNorm (B.indicator G + annulusA.indicator G) ep volume := rfl
      _ ≤ eLpNorm (B.indicator G) ep volume + eLpNorm (annulusA.indicator G) ep volume :=
            eLpNorm_add_le hep1
      _ = eLpNorm G ep μ + eLpNorm G ep (volume.restrict annulusA) := by
            rw [eLpNorm_indicator_eq_eLpNorm_restrict
                (show MeasurableSet B from Metric.isOpen_ball.measurableSet),
              eLpNorm_indicator_eq_eLpNorm_restrict isOpen_annulusA.measurableSet]
  have hOnB : eLpNorm (fderiv ℝ (extFun f)) ep μ ≤
      ∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ := by
    have hEqB : (fun x => fderiv ℝ (extFun f) x) =ᵐ[μ] (fun x => fderiv ℝ f x) := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have hx' : ‖x‖ ≤ 1 := le_of_lt (by simpa [B] using hx)
      rw [(hasFDerivAt_extFun hf x).fderiv]
      simp only [extDeriv, hx', ↓reduceIte]
    rw [eLpNorm_congr_ae hEqB, eLpNorm_clm_eq_norm (hf.continuous_fderiv (by simp))]
    have hPt : ∀ x : E4, ‖‖fderiv ℝ f x‖‖ ≤ ‖∑ i : Fin 4, ‖dir f i x‖‖ := by
      intro x
      rw [Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
      exact opNorm_le_sum_basis (fderiv ℝ f x)
    calc
      eLpNorm (fun x => ‖fderiv ℝ f x‖) ep μ
          ≤ eLpNorm (fun x => ∑ i : Fin 4, ‖dir f i x‖) ep μ :=
            eLpNorm_mono_ae (hf.continuous_fderiv (by simp)).norm.aestronglyMeasurable
              (Eventually.of_forall hPt)
      _ ≤ ∑ i : Fin 4, eLpNorm (fun x => ‖dir f i x‖) ep μ := by
            rw [show (fun x => ∑ i : Fin 4, ‖dir f i x‖) = ∑ i : Fin 4, (fun x => ‖dir f i x‖) by
              funext x; rw [Finset.sum_apply]]
            exact eLpNorm_sum_le hep1
      _ = ∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ := by
            refine Finset.sum_congr rfl fun i _ =>
              eLpNorm_norm _ ((hf.continuous_fderiv (by simp)).clm_apply
                continuous_const).aestronglyMeasurable
  have hPtA : ∀ x ∈ annulusA,
      ‖fderiv ℝ (extFun f) x‖ ≤
        (2 * Mχ) * ‖f (invPow 1 x)‖ + Mχ * ‖f (invPow 2 x)‖ +
        6 * ∑ i : Fin 4, ‖dir f i (invPow 1 x)‖ +
        5 * ∑ i : Fin 4, ‖dir f i (invPow 2 x)‖ := by
    intro x hx
    have hx0 : x ≠ 0 := by intro h; subst h; norm_num at hx
    have hnle : ¬ (‖x‖ ≤ 1) := not_le.mpr hx.1
    rw [(hasFDerivAt_extFun hf x).fderiv]
    simp only [extDeriv, hnle, ↓reduceIte]
    have h1 : HasFDerivAt (fun y => f (invPow 1 y))
        ((fderiv ℝ f (invPow 1 x)).comp (invPowDeriv 1 x)) x :=
      (hf.differentiable (by simp) _).hasFDerivAt.comp x (hasFDerivAt_invPow (by norm_num) hx0)
    have h2 : HasFDerivAt (fun y => f (invPow 2 y))
        ((fderiv ℝ f (invPow 2 x)).comp (invPowDeriv 2 x)) x :=
      (hf.differentiable (by simp) _).hasFDerivAt.comp x (hasFDerivAt_invPow (by norm_num) hx0)
    have hcomb : HasFDerivAt (fun y => (2 : ℝ) • f (invPow 1 y) - f (invPow 2 y))
        ((2 : ℝ) • ((fderiv ℝ f (invPow 1 x)).comp (invPowDeriv 1 x)) -
          ((fderiv ℝ f (invPow 2 x)).comp (invPowDeriv 2 x))) x :=
      (h1.const_smul (2 : ℝ)).sub h2
    have hprod : HasFDerivAt (extOuter f)
        (chiExt x • ((2 : ℝ) • ((fderiv ℝ f (invPow 1 x)).comp (invPowDeriv 1 x)) -
            ((fderiv ℝ f (invPow 2 x)).comp (invPowDeriv 2 x))) +
          ContinuousLinearMap.smulRight (fderiv ℝ chiExt x)
            ((2 : ℝ) • f (invPow 1 x) - f (invPow 2 x))) x :=
      ((chiExt.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero x).hasFDerivAt.smul hcomb
    rw [hprod.fderiv]
    have hd1_norm : ‖invPowDeriv 1 x‖ ≤ 3 := (hdinv_le 1 x hx).trans_eq (by norm_num)
    have hd2_norm : ‖invPowDeriv 2 x‖ ≤ 5 := (hdinv_le 2 x hx).trans_eq (by norm_num)
    have ht1 : ‖chiExt x • ((2 : ℝ) • ((fderiv ℝ f (invPow 1 x)).comp (invPowDeriv 1 x)) -
          ((fderiv ℝ f (invPow 2 x)).comp (invPowDeriv 2 x)))‖ ≤
        6 * ∑ i : Fin 4, ‖dir f i (invPow 1 x)‖ + 5 * ∑ i : Fin 4, ‖dir f i (invPow 2 x)‖ := by
      rw [norm_smul]
      calc
        ‖chiExt x‖ * ‖(2 : ℝ) • ((fderiv ℝ f (invPow 1 x)).comp (invPowDeriv 1 x)) -
            ((fderiv ℝ f (invPow 2 x)).comp (invPowDeriv 2 x))‖
            ≤ 1 * (2 * (‖fderiv ℝ f (invPow 1 x)‖ * ‖invPowDeriv 1 x‖) +
                (‖fderiv ℝ f (invPow 2 x)‖ * ‖invPowDeriv 2 x‖)) := by
              refine mul_le_mul (hchi_le x) ?_ (norm_nonneg _) zero_le_one
              calc
                ‖(2 : ℝ) • ((fderiv ℝ f (invPow 1 x)).comp (invPowDeriv 1 x)) -
                    ((fderiv ℝ f (invPow 2 x)).comp (invPowDeriv 2 x))‖
                    ≤ ‖(2 : ℝ) • ((fderiv ℝ f (invPow 1 x)).comp (invPowDeriv 1 x))‖ +
                      ‖(fderiv ℝ f (invPow 2 x)).comp (invPowDeriv 2 x)‖ := norm_sub_le _ _
                _ ≤ 2 * (‖fderiv ℝ f (invPow 1 x)‖ * ‖invPowDeriv 1 x‖) +
                      (‖fderiv ℝ f (invPow 2 x)‖ * ‖invPowDeriv 2 x‖) := by
                    refine add_le_add ?_ (ContinuousLinearMap.opNorm_comp_le _ _)
                    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
                    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by norm_num)
        _ ≤ 6 * ∑ i : Fin 4, ‖dir f i (invPow 1 x)‖ + 5 * ∑ i : Fin 4, ‖dir f i (invPow 2 x)‖ := by
              rw [one_mul]
              have hA1 : ‖fderiv ℝ f (invPow 1 x)‖ * ‖invPowDeriv 1 x‖ ≤
                  (∑ i : Fin 4, ‖dir f i (invPow 1 x)‖) * 3 :=
                mul_le_mul (opNorm_le_sum_basis _) hd1_norm (norm_nonneg _)
                  (Finset.sum_nonneg fun i _ => norm_nonneg _)
              have hA2 : ‖fderiv ℝ f (invPow 2 x)‖ * ‖invPowDeriv 2 x‖ ≤
                  (∑ i : Fin 4, ‖dir f i (invPow 2 x)‖) * 5 :=
                mul_le_mul (opNorm_le_sum_basis _) hd2_norm (norm_nonneg _)
                  (Finset.sum_nonneg fun i _ => norm_nonneg _)
              linarith
    have ht2 : ‖ContinuousLinearMap.smulRight (fderiv ℝ chiExt x)
          ((2 : ℝ) • f (invPow 1 x) - f (invPow 2 x))‖ ≤
        (2 * Mχ) * ‖f (invPow 1 x)‖ + Mχ * ‖f (invPow 2 x)‖ := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      calc
        ‖fderiv ℝ chiExt x‖ * ‖(2 : ℝ) • f (invPow 1 x) - f (invPow 2 x)‖
            ≤ Mχ * (2 * ‖f (invPow 1 x)‖ + ‖f (invPow 2 x)‖) := by
              refine mul_le_mul (hdchi_le x hx) ?_ (norm_nonneg _) hMχ_pos.le
              calc
                ‖(2 : ℝ) • f (invPow 1 x) - f (invPow 2 x)‖
                    ≤ ‖(2 : ℝ) • f (invPow 1 x)‖ + ‖f (invPow 2 x)‖ := norm_sub_le _ _
                _ = 2 * ‖f (invPow 1 x)‖ + ‖f (invPow 2 x)‖ := by
                    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ = (2 * Mχ) * ‖f (invPow 1 x)‖ + Mχ * ‖f (invPow 2 x)‖ := by ring
    linarith [norm_add_le
      (chiExt x • ((2 : ℝ) • ((fderiv ℝ f (invPow 1 x)).comp (invPowDeriv 1 x)) -
        ((fderiv ℝ f (invPow 2 x)).comp (invPowDeriv 2 x))))
      (ContinuousLinearMap.smulRight (fderiv ℝ chiExt x)
        ((2 : ℝ) • f (invPow 1 x) - f (invPow 2 x)))]
  have hContComp : ∀ (k : ℕ) (G : E4 → D), Continuous G →
      AEStronglyMeasurable (fun x => G (invPow k x)) (volume.restrict annulusA) := by
    intro k G hG
    refine ContinuousOn.aestronglyMeasurable ?_ isOpen_annulusA.measurableSet
    intro x hx
    have hx0 : x ≠ 0 := by intro h; subst h; norm_num at hx
    exact (hG.continuousAt.comp (contDiffAt_invPow k hx0).continuousAt).continuousWithinAt
  have hDirCont : ∀ i : Fin 4, Continuous (fun x => dir f i x) := fun i =>
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hOnA : eLpNorm (fderiv ℝ (extFun f)) ep (volume.restrict annulusA) ≤
      ENNReal.ofReal (2 * Mχ * J1 + Mχ * J2) * eLpNorm f ep μ +
      ENNReal.ofReal (6 * J1 + 5 * J2) * ∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ := by
    let μA := (volume : Measure E4).restrict annulusA
    have hAeA : ∀ᵐ x ∂μA, ‖fderiv ℝ (extFun f) x‖ ≤
        ‖(2 * Mχ) * ‖f (invPow 1 x)‖ + Mχ * ‖f (invPow 2 x)‖ +
          6 * ∑ i : Fin 4, ‖dir f i (invPow 1 x)‖ +
          5 * ∑ i : Fin 4, ‖dir f i (invPow 2 x)‖‖ := by
      filter_upwards [ae_restrict_mem isOpen_annulusA.measurableSet] with x hx
      have hnn : 0 ≤ (2 * Mχ) * ‖f (invPow 1 x)‖ + Mχ * ‖f (invPow 2 x)‖ +
          6 * ∑ i : Fin 4, ‖dir f i (invPow 1 x)‖ +
          5 * ∑ i : Fin 4, ‖dir f i (invPow 2 x)‖ := by
        have hs1 : 0 ≤ ∑ i : Fin 4, ‖dir f i (invPow 1 x)‖ :=
          Finset.sum_nonneg fun i _ => norm_nonneg _
        have hs2 : 0 ≤ ∑ i : Fin 4, ‖dir f i (invPow 2 x)‖ :=
          Finset.sum_nonneg fun i _ => norm_nonneg _
        exact add_nonneg
          (add_nonneg
            (add_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) hMχ_pos.le) (norm_nonneg _))
              (mul_nonneg hMχ_pos.le (norm_nonneg _)))
            (mul_nonneg (by norm_num) hs1))
          (mul_nonneg (by norm_num) hs2)
      rw [Real.norm_of_nonneg hnn]
      exact hPtA x hx
    have h1 := eLpNorm_comp_invPow_annulusA (k := 1) (by norm_num) hp1 hf.continuous
    have h2 := eLpNorm_comp_invPow_annulusA (k := 2) (by norm_num) hp1 hf.continuous
    have h3 : ∀ i : Fin 4,
        eLpNorm (fun x => dir f i (invPow 1 x)) ep μA ≤
          ENNReal.ofReal J1 * eLpNorm (fun x => dir f i x) ep μ := fun i =>
      eLpNorm_comp_invPow_annulusA (k := 1) (by norm_num) hp1 (hDirCont i)
    have h4 : ∀ i : Fin 4,
        eLpNorm (fun x => dir f i (invPow 2 x)) ep μA ≤
          ENNReal.ofReal J2 * eLpNorm (fun x => dir f i x) ep μ := fun i =>
      eLpNorm_comp_invPow_annulusA (k := 2) (by norm_num) hp1 (hDirCont i)
    have hTerm1 : eLpNorm (fun x => (2 * Mχ) * ‖f (invPow 1 x)‖) ep μA ≤
        ENNReal.ofReal (2 * Mχ * J1) * eLpNorm f ep μ := by
      have hsc := eLpNorm_const_smul (2 * Mχ) (fun x => ‖f (invPow 1 x)‖) ep μA
      rw [Real.enorm_eq_ofReal (by positivity : (0 : ℝ) ≤ 2 * Mχ)] at hsc
      change eLpNorm ((2 * Mχ) • fun x => ‖f (invPow 1 x)‖) ep μA ≤ _
      rw [hsc, eLpNorm_norm _ (hContComp 1 f hf.continuous)]
      calc
        ENNReal.ofReal (2 * Mχ) * eLpNorm (fun x => f (invPow 1 x)) ep μA
            ≤ ENNReal.ofReal (2 * Mχ) * (ENNReal.ofReal J1 * eLpNorm f ep μ) :=
              mul_le_mul_of_nonneg_left h1 bot_le
        _ = ENNReal.ofReal (2 * Mχ * J1) * eLpNorm f ep μ := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hTerm2 : eLpNorm (fun x => Mχ * ‖f (invPow 2 x)‖) ep μA ≤
        ENNReal.ofReal (Mχ * J2) * eLpNorm f ep μ := by
      have hsc := eLpNorm_const_smul Mχ (fun x => ‖f (invPow 2 x)‖) ep μA
      rw [Real.enorm_eq_ofReal hMχ_pos.le] at hsc
      change eLpNorm (Mχ • fun x => ‖f (invPow 2 x)‖) ep μA ≤ _
      rw [hsc, eLpNorm_norm _ (hContComp 2 f hf.continuous), ENNReal.ofReal_mul hMχ_pos.le,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 bot_le
    have hTerm3 : eLpNorm (fun x => 6 * ∑ i : Fin 4, ‖dir f i (invPow 1 x)‖) ep μA ≤
        ENNReal.ofReal (6 * J1) * ∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ := by
      have hsc := eLpNorm_const_smul (6 : ℝ) (fun x => ∑ i : Fin 4, ‖dir f i (invPow 1 x)‖) ep μA
      rw [Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 6)] at hsc
      change eLpNorm ((6 : ℝ) • fun x => ∑ i : Fin 4, ‖dir f i (invPow 1 x)‖) ep μA ≤ _
      rw [hsc, ENNReal.ofReal_mul (by norm_num), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      calc
        eLpNorm (fun x => ∑ i : Fin 4, ‖dir f i (invPow 1 x)‖) ep μA
            ≤ ∑ i : Fin 4, eLpNorm (fun x => ‖dir f i (invPow 1 x)‖) ep μA := by
              rw [show (fun x => ∑ i : Fin 4, ‖dir f i (invPow 1 x)‖) =
                  ∑ i : Fin 4, (fun x => ‖dir f i (invPow 1 x)‖) by funext x; rw [Finset.sum_apply]]
              exact eLpNorm_sum_le hep1
        _ = ∑ i : Fin 4, eLpNorm (fun x => dir f i (invPow 1 x)) ep μA :=
              Finset.sum_congr rfl fun i _ => eLpNorm_norm _ (hContComp 1 _ (hDirCont i))
        _ ≤ ∑ i : Fin 4, ENNReal.ofReal J1 * eLpNorm (fun x => dir f i x) ep μ :=
              Finset.sum_le_sum fun i _ => h3 i
        _ = ENNReal.ofReal J1 * ∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ :=
              (Finset.mul_sum _ _ _).symm
    have hTerm4 : eLpNorm (fun x => 5 * ∑ i : Fin 4, ‖dir f i (invPow 2 x)‖) ep μA ≤
        ENNReal.ofReal (5 * J2) * ∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ := by
      have hsc := eLpNorm_const_smul (5 : ℝ) (fun x => ∑ i : Fin 4, ‖dir f i (invPow 2 x)‖) ep μA
      rw [Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 5)] at hsc
      change eLpNorm ((5 : ℝ) • fun x => ∑ i : Fin 4, ‖dir f i (invPow 2 x)‖) ep μA ≤ _
      rw [hsc, ENNReal.ofReal_mul (by norm_num), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      calc
        eLpNorm (fun x => ∑ i : Fin 4, ‖dir f i (invPow 2 x)‖) ep μA
            ≤ ∑ i : Fin 4, eLpNorm (fun x => ‖dir f i (invPow 2 x)‖) ep μA := by
              rw [show (fun x => ∑ i : Fin 4, ‖dir f i (invPow 2 x)‖) =
                  ∑ i : Fin 4, (fun x => ‖dir f i (invPow 2 x)‖) by funext x; rw [Finset.sum_apply]]
              exact eLpNorm_sum_le hep1
        _ = ∑ i : Fin 4, eLpNorm (fun x => dir f i (invPow 2 x)) ep μA :=
              Finset.sum_congr rfl fun i _ => eLpNorm_norm _ (hContComp 2 _ (hDirCont i))
        _ ≤ ∑ i : Fin 4, ENNReal.ofReal J2 * eLpNorm (fun x => dir f i x) ep μ :=
              Finset.sum_le_sum fun i _ => h4 i
        _ = ENNReal.ofReal J2 * ∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ :=
              (Finset.mul_sum _ _ _).symm
    rw [eLpNorm_clm_eq_norm hContF]
    have hAeA' : ∀ᵐ x ∂μA, ‖‖fderiv ℝ (extFun f) x‖‖ ≤
        ‖(2 * Mχ) * ‖f (invPow 1 x)‖ + Mχ * ‖f (invPow 2 x)‖ +
          6 * ∑ i : Fin 4, ‖dir f i (invPow 1 x)‖ +
          5 * ∑ i : Fin 4, ‖dir f i (invPow 2 x)‖‖ := by
      filter_upwards [hAeA] with x hx
      rwa [Real.norm_of_nonneg (norm_nonneg _)]
    calc
      eLpNorm (fun x => ‖fderiv ℝ (extFun f) x‖) ep μA
          ≤ eLpNorm (fun x => (2 * Mχ) * ‖f (invPow 1 x)‖ + Mχ * ‖f (invPow 2 x)‖ +
              6 * ∑ i : Fin 4, ‖dir f i (invPow 1 x)‖ +
              5 * ∑ i : Fin 4, ‖dir f i (invPow 2 x)‖) ep μA :=
            eLpNorm_mono_ae hContF.norm.aestronglyMeasurable hAeA'
      _ ≤ (eLpNorm (fun x => (2 * Mχ) * ‖f (invPow 1 x)‖) ep μA +
            eLpNorm (fun x => Mχ * ‖f (invPow 2 x)‖) ep μA) +
          (eLpNorm (fun x => 6 * ∑ i : Fin 4, ‖dir f i (invPow 1 x)‖) ep μA +
            eLpNorm (fun x => 5 * ∑ i : Fin 4, ‖dir f i (invPow 2 x)‖) ep μA) := by
          have hStep1 := eLpNorm_add_le
            (f := fun x => (2 * Mχ) * ‖f (invPow 1 x)‖ + Mχ * ‖f (invPow 2 x)‖ +
              6 * ∑ i : Fin 4, ‖dir f i (invPow 1 x)‖)
            (g := fun x => 5 * ∑ i : Fin 4, ‖dir f i (invPow 2 x)‖) (μ := μA) hep1
          have hStep2 := eLpNorm_add_le
            (f := fun x => (2 * Mχ) * ‖f (invPow 1 x)‖ + Mχ * ‖f (invPow 2 x)‖)
            (g := fun x => 6 * ∑ i : Fin 4, ‖dir f i (invPow 1 x)‖) (μ := μA) hep1
          have hStep3 := eLpNorm_add_le
            (f := fun x => (2 * Mχ) * ‖f (invPow 1 x)‖)
            (g := fun x => Mχ * ‖f (invPow 2 x)‖) (μ := μA) hep1
          calc
            _ ≤ eLpNorm (fun x => (2 * Mχ) * ‖f (invPow 1 x)‖ + Mχ * ‖f (invPow 2 x)‖ +
                  6 * ∑ i : Fin 4, ‖dir f i (invPow 1 x)‖) ep μA +
                eLpNorm (fun x => 5 * ∑ i : Fin 4, ‖dir f i (invPow 2 x)‖) ep μA := hStep1
            _ ≤ (eLpNorm (fun x => (2 * Mχ) * ‖f (invPow 1 x)‖ + Mχ * ‖f (invPow 2 x)‖) ep μA +
                  eLpNorm (fun x => 6 * ∑ i : Fin 4, ‖dir f i (invPow 1 x)‖) ep μA) +
                eLpNorm (fun x => 5 * ∑ i : Fin 4, ‖dir f i (invPow 2 x)‖) ep μA :=
                  add_le_add hStep2 le_rfl
            _ ≤ ((eLpNorm (fun x => (2 * Mχ) * ‖f (invPow 1 x)‖) ep μA +
                  eLpNorm (fun x => Mχ * ‖f (invPow 2 x)‖) ep μA) +
                  eLpNorm (fun x => 6 * ∑ i : Fin 4, ‖dir f i (invPow 1 x)‖) ep μA) +
                eLpNorm (fun x => 5 * ∑ i : Fin 4, ‖dir f i (invPow 2 x)‖) ep μA :=
                  add_le_add (add_le_add hStep3 le_rfl) le_rfl
            _ = _ := by rw [add_assoc]
      _ ≤ (ENNReal.ofReal (2 * Mχ * J1) * eLpNorm f ep μ +
            ENNReal.ofReal (Mχ * J2) * eLpNorm f ep μ) +
          (ENNReal.ofReal (6 * J1) * ∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ +
            ENNReal.ofReal (5 * J2) * ∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ) :=
          add_le_add (add_le_add hTerm1 hTerm2) (add_le_add hTerm3 hTerm4)
      _ = ENNReal.ofReal (2 * Mχ * J1 + Mχ * J2) * eLpNorm f ep μ +
          ENNReal.ofReal (6 * J1 + 5 * J2) * ∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ := by
          rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hGradTotal :
      eLpNorm (fderiv ℝ (extFun f)) ep volume ≤
        ENNReal.ofReal K *
          (eLpNorm f ep μ + ∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ) := by
    have hK1 : ENNReal.ofReal (2 * Mχ * J1 + Mχ * J2) ≤ ENNReal.ofReal K :=
      ENNReal.ofReal_le_ofReal (le_max_right _ _)
    have hK2 : ENNReal.ofReal (1 + 6 * J1 + 5 * J2) ≤ ENNReal.ofReal K :=
      ENNReal.ofReal_le_ofReal (le_max_left _ _)
    calc
      eLpNorm (fderiv ℝ (extFun f)) ep volume
          ≤ (∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ) +
            (ENNReal.ofReal (2 * Mχ * J1 + Mχ * J2) * eLpNorm f ep μ +
             ENNReal.ofReal (6 * J1 + 5 * J2) * ∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ) :=
            hSplitNorm.trans (add_le_add hOnB hOnA)
      _ = ENNReal.ofReal (2 * Mχ * J1 + Mχ * J2) * eLpNorm f ep μ +
          ENNReal.ofReal (1 + 6 * J1 + 5 * J2) *
            ∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ := by
            have h1add : ENNReal.ofReal (1 + 6 * J1 + 5 * J2) =
                1 + ENNReal.ofReal (6 * J1 + 5 * J2) := by
              rw [add_assoc, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
            rw [h1add, add_mul, one_mul]
            ac_rfl
      _ ≤ ENNReal.ofReal K * eLpNorm f ep μ +
          ENNReal.ofReal K * ∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ :=
            add_le_add (mul_le_mul_of_nonneg_right hK1 bot_le)
              (mul_le_mul_of_nonneg_right hK2 bot_le)
      _ = ENNReal.ofReal K *
            (eLpNorm f ep μ + ∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ) :=
            (mul_add _ _ _).symm
  have hCsob_nn : 0 ≤ Csob := NNReal.coe_nonneg _
  calc
    eLpNorm f eq μ ≤ eLpNorm (extFun f) eq volume := hRes
    _ ≤ ENNReal.ofReal Csob * eLpNorm (fderiv ℝ (extFun f)) ep volume := hSob
    _ ≤ ENNReal.ofReal Csob *
          (ENNReal.ofReal K *
            (eLpNorm f ep μ + ∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ)) :=
          mul_le_mul_of_nonneg_left hGradTotal bot_le
    _ = ENNReal.ofReal (Csob * K) *
          (eLpNorm f ep μ + ∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCsob_nn]
    _ ≤ ENNReal.ofReal C *
          (eLpNorm f ep μ + ∑ i : Fin 4, eLpNorm (fun x => dir f i x) ep μ) :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) bot_le

/-! ### Part 2: Inward dilation, mollification, Young's inequality, and smooth density -/

private lemma eLpNorm_comp_smul_volume {D : Type*} [NormedAddCommGroup D]
    {p : ℝ} (hp : 1 ≤ p) {r : ℝ} (hr : 0 < r)
    {h : E4 → D} (hh : AEStronglyMeasurable h volume) :
    eLpNorm (fun x => h (r • x)) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (((r ^ 4)⁻¹) ^ (1 / p)) * eLpNorm h (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hep0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hepTop : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hMap : Measure.map (fun x : E4 => r • x) volume =
      ENNReal.ofReal (r ^ 4)⁻¹ • (volume : Measure E4) := by
    have h := Measure.map_addHaar_smul (volume : Measure E4) hr.ne'
    rw [finrank_E4, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le 4))] at h
    exact h
  have hMeas : AEStronglyMeasurable (fun x => h (r • x)) volume :=
    hh.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume hr.ne')
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hep0 hepTop hMeas,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hep0 hepTop hh, htoReal]
  have hAEM : AEMeasurable (fun y => ‖h y‖ₑ ^ p) (Measure.map (fun x : E4 => r • x) volume) := by
    rw [hMap]
    exact (hh.enorm.pow_const p).smul_measure _
  have hLint :
      ∫⁻ x, ‖h (r • x)‖ₑ ^ p ∂volume =
        ENNReal.ofReal (r ^ 4)⁻¹ * ∫⁻ y, ‖h y‖ₑ ^ p ∂volume := by
    calc
      ∫⁻ x, ‖h (r • x)‖ₑ ^ p ∂volume
          = ∫⁻ y, ‖h y‖ₑ ^ p ∂(Measure.map (fun x : E4 => r • x) volume) :=
            (lintegral_map' hAEM (continuous_const_smul r).measurable.aemeasurable).symm
      _ = ENNReal.ofReal (r ^ 4)⁻¹ * ∫⁻ y, ‖h y‖ₑ ^ p ∂volume := by
            rw [hMap, lintegral_smul_measure, smul_eq_mul]
  rw [hLint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]

private lemma eLpNorm_mollify_le {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {p : ℝ} (hp : 1 < p) (φ : ContDiffBump (0 : E4))
    {h : E4 → D} (hh : MemLp h (ENNReal.ofReal p) volume) :
    eLpNorm (h ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ.normed volume))
      (ENNReal.ofReal p) volume ≤ eLpNorm h (ENNReal.ofReal p) volume := by
  let ρ : E4 → ℝ := φ.normed volume
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hep0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hepTop : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hρ_meas : AEStronglyMeasurable ρ volume := φ.continuous_normed.aestronglyMeasurable
  have hConvMeas : AEStronglyMeasurable
      (h ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) volume :=
    hh.aestronglyMeasurable.convolution _ hρ_meas
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hep0 hepTop hConvMeas,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hep0 hepTop hh.aestronglyMeasurable, htoReal]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hq_conj : Real.HolderConjugate p (Real.conjExponent p) := .conjExponent hp
  have hρ_int : ∫⁻ z, ENNReal.ofReal (ρ z) ∂volume = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
      (Eventually.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]
  have hPt : ∀ x : E4,
      ‖(h ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x‖ₑ ^ p ≤
        ∫⁻ z, ENNReal.ofReal (ρ z) * ‖h (x - z)‖ₑ ^ p ∂volume := by
    intro x
    have hSwap : (h ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x =
        ∫ z, ρ z • h (x - z) ∂volume := by
      rw [convolution_eq_swap]
      rfl
    rw [hSwap]
    have h1 : ‖∫ z, ρ z • h (x - z) ∂volume‖ₑ ≤
        ∫⁻ z, ENNReal.ofReal (ρ z) * ‖h (x - z)‖ₑ ∂volume := by
      calc
        ‖∫ z, ρ z • h (x - z) ∂volume‖ₑ ≤ ∫⁻ z, ‖ρ z • h (x - z)‖ₑ ∂volume :=
          enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ z, ENNReal.ofReal (ρ z) * ‖h (x - z)‖ₑ ∂volume := by
          refine lintegral_congr fun z => ?_
          rw [enorm_smul, Real.enorm_eq_ofReal (φ.nonneg_normed z)]
    have hSubMeas : AEMeasurable (fun z => ‖h (x - z)‖ₑ) volume :=
      (hh.aestronglyMeasurable.comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)).enorm
    have hRhoAEM : AEMeasurable (fun z => ENNReal.ofReal (ρ z)) volume :=
      (φ.continuous_normed.measurable.ennreal_ofReal).aemeasurable
    have hHold :
        ∫⁻ z, ENNReal.ofReal (ρ z) * ‖h (x - z)‖ₑ ∂volume ≤
          (∫⁻ z, ENNReal.ofReal (ρ z) ∂volume) ^ (1 / Real.conjExponent p) *
          (∫⁻ z, ENNReal.ofReal (ρ z) * ‖h (x - z)‖ₑ ^ p ∂volume) ^ (1 / p) := by
      have hSplit : ∀ z,
          ENNReal.ofReal (ρ z) * ‖h (x - z)‖ₑ =
            (ENNReal.ofReal (ρ z) ^ (1 / Real.conjExponent p)) *
            (ENNReal.ofReal (ρ z) ^ (1 / p) * ‖h (x - z)‖ₑ) := by
        intro z
        rw [← mul_assoc]
        congr 1
        have hsum : 1 / Real.conjExponent p + 1 / p = 1 := by
          simp only [Real.conjExponent]
          field_simp [hp_pos.ne', (sub_pos.mpr hp).ne']
          ring
        rw [← ENNReal.rpow_add_of_nonneg (1 / Real.conjExponent p) (1 / p)
          (div_nonneg zero_le_one hq_conj.symm.pos.le) (div_nonneg zero_le_one hp_pos.le),
          hsum, ENNReal.rpow_one]
      simp_rw [hSplit]
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hq_conj.symm
        (hRhoAEM.pow_const (1 / Real.conjExponent p))
        ((hRhoAEM.pow_const (1 / p)).mul hSubMeas)
      refine hH.trans_eq ?_
      congr 1
      · congr 1
        refine lintegral_congr fun z => ?_
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_conj.symm.pos.ne', ENNReal.rpow_one]
      · congr 1
        refine lintegral_congr fun z => ?_
        rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    rw [hρ_int, ENNReal.one_rpow, one_mul] at hHold
    calc
      ‖∫ z, ρ z • h (x - z) ∂volume‖ₑ ^ p
          ≤ ((∫⁻ z, ENNReal.ofReal (ρ z) * ‖h (x - z)‖ₑ ^ p ∂volume) ^ (1 / p)) ^ p :=
            ENNReal.rpow_le_rpow (h1.trans hHold) hp_pos.le
      _ = ∫⁻ z, ENNReal.ofReal (ρ z) * ‖h (x - z)‖ₑ ^ p ∂volume := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  have hProdAEM : AEMeasurable
      (Function.uncurry fun x z => ENNReal.ofReal (ρ z) * ‖h (x - z)‖ₑ ^ p)
      ((volume : Measure E4).prod (volume : Measure E4)) := by
    have h1 : AEMeasurable (fun q : E4 × E4 => ENNReal.ofReal (ρ q.2)) (volume.prod volume) :=
      (φ.continuous_normed.comp continuous_snd).measurable.ennreal_ofReal.aemeasurable
    have h2 : AEMeasurable (fun q : E4 × E4 => ‖h (q.1 - q.2)‖ₑ ^ p) (volume.prod volume) :=
      ((hh.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)).enorm).pow_const p
    exact h1.mul h2
  calc
    ∫⁻ x, ‖(h ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x‖ₑ ^ p ∂volume
        ≤ ∫⁻ x, ∫⁻ z, ENNReal.ofReal (ρ z) * ‖h (x - z)‖ₑ ^ p ∂volume ∂volume :=
          lintegral_mono hPt
    _ = ∫⁻ z, ∫⁻ x, ENNReal.ofReal (ρ z) * ‖h (x - z)‖ₑ ^ p ∂volume ∂volume :=
          lintegral_lintegral_swap hProdAEM
    _ = ∫⁻ z, ENNReal.ofReal (ρ z) * ∫⁻ x, ‖h (x - z)‖ₑ ^ p ∂volume ∂volume := by
          refine lintegral_congr fun z => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ∫⁻ z, ENNReal.ofReal (ρ z) * ∫⁻ x, ‖h x‖ₑ ^ p ∂volume ∂volume := by
          refine lintegral_congr fun z => ?_
          congr 1
          exact lintegral_sub_right_eq_self (fun y => ‖h y‖ₑ ^ p) z
    _ = (∫⁻ z, ENNReal.ofReal (ρ z) ∂volume) * ∫⁻ x, ‖h x‖ₑ ^ p ∂volume :=
          lintegral_mul_const' _ _
            (by
              have hlt := hh.eLpNorm_lt_top
              rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hep0 hepTop hh.aestronglyMeasurable,
                htoReal] at hlt
              exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mp hlt |>.ne)
    _ = ∫⁻ x, ‖h x‖ₑ ^ p ∂volume := by rw [hρ_int, one_mul]

private def dilRadius (n : ℕ) : ℝ := 1 - 1 / (2 * (n : ℝ) + 4)

private def mollEps (n : ℕ) : ℝ := (1 - dilRadius n) / 4

private lemma dilRadius_bounds (n : ℕ) :
    3 / 4 ≤ dilRadius n ∧ dilRadius n < 1 ∧ 0 < mollEps n ∧ mollEps n ≤ 1 / 16 := by
  have hd : (4 : ℝ) ≤ 2 * (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd_pos : 0 < 2 * (n : ℝ) + 4 := by linarith
  have hinv_le : 1 / (2 * (n : ℝ) + 4) ≤ 1 / 4 := by
    rw [one_div_le_one_div hd_pos (by norm_num)]
    exact hd
  have hinv_pos : 0 < 1 / (2 * (n : ℝ) + 4) := by positivity
  unfold mollEps dilRadius
  constructor; · linarith
  constructor; · linarith
  constructor; · linarith
  · linarith

private lemma tendsto_dilRadius : Tendsto dilRadius atTop (𝓝 1) := by
  unfold dilRadius
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ) + 4)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
  simpa using tendsto_const_nhds.sub h1

private lemma tendsto_mollEps : Tendsto mollEps atTop (𝓝 0) := by
  unfold mollEps
  simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub tendsto_dilRadius).div_const 4

private def mollBump (n : ℕ) : ContDiffBump (0 : E4) where
  rIn := mollEps n / 2
  rOut := mollEps n
  rIn_pos := half_pos (dilRadius_bounds n).2.2.1
  rIn_lt_rOut := half_lt_self (dilRadius_bounds n).2.2.1

private lemma tendsto_mollify_dilate_eLpNorm
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    {p : ℝ} (hp : 1 < p)
    {h : E4 → D} (hh : MemLp h (ENNReal.ofReal p) volume) :
    Tendsto (fun n => eLpNorm
      (fun x => ((fun y => h (dilRadius n • y)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
        ((mollBump n).normed volume)) x - h x)
      (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  let ep := ENNReal.ofReal p
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hp1 : 1 ≤ p := hp.le
  have hep1 : 1 ≤ ep := by simpa [ep] using ENNReal.ofReal_le_ofReal hp1
  have : Fact (1 ≤ ep) := ⟨hep1⟩
  have hep0 : ep ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hepTop : ep ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have htoReal : ep.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  let δ : ℝ≥0∞ := min (ε / 8) 1
  have hδ_pos : 0 < δ := lt_min (ENNReal.div_pos hε.ne' (by simp)) zero_lt_one
  have hδ_ne_top : δ ≠ (∞ : ℝ≥0∞) := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
  obtain ⟨k, hk_supp, hk_close, hk_cont, hk_memLp⟩ :=
    hh.exists_hasCompactSupport_eLpNorm_sub_le hepTop hδ_pos.ne'
  obtain ⟨R₀, hR₀⟩ := hk_supp.isCompact.isBounded.subset_closedBall (0 : E4)
  let R : ℝ := max 1 R₀
  have hR_ge : 1 ≤ R := le_max_left _ _
  have hk_zero_out : ∀ y : E4, R < ‖y‖ → k y = 0 := by
    intro y hy
    by_contra hne
    have hmem : y ∈ tsupport k := subset_tsupport k hne
    have hcb := hR₀ hmem
    simp only [Metric.mem_closedBall, dist_zero_right] at hcb
    linarith [le_max_right (1 : ℝ) R₀]
  let S : Set E4 := Metric.closedBall (0 : E4) (2 * R + 1)
  have hS_meas : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hS_fin : (volume : Measure E4) S < (∞ : ℝ≥0∞) := measure_closedBall_lt_top
  have hS_pow_ne_top : ((volume : Measure E4) S) ^ (1 / p) ≠ (∞ : ℝ≥0∞) :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hS_fin.ne).ne
  have hk_uc : UniformContinuous k := hk_supp.uniformContinuous_of_continuous hk_cont
  let Mvol : ℝ := (((volume : Measure E4) S) ^ (1 / p)).toReal + 1
  have hMvol_pos : 0 < Mvol := by positivity
  let η : ℝ := (δ.toReal / 2) / Mvol
  have hδ_toReal_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ_pos.ne' hδ_ne_top
  have hη_pos : 0 < η := div_pos (half_pos hδ_toReal_pos) hMvol_pos
  obtain ⟨τ, hτ_pos, hτ⟩ := Metric.uniformContinuous_iff.mp hk_uc η hη_pos
  have hEv : ∀ᶠ n : ℕ in atTop,
      (1 - dilRadius n) * (2 * R + 1) + mollEps n < τ := by
    have hLim : Tendsto (fun n : ℕ => (1 - dilRadius n) * (2 * R + 1) + mollEps n)
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ)).sub tendsto_dilRadius).mul_const (2 * R + 1)).add
        tendsto_mollEps
    exact hLim.eventually (gt_mem_nhds hτ_pos)
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N, hN⟩ := hEv
  refine ⟨N, fun n hn => ?_⟩
  let r := dilRadius n
  have hr_bounds := dilRadius_bounds n
  have hr_pos : 0 < r := by linarith [hr_bounds.1]
  let ρ := (mollBump n).normed (volume : Measure E4)
  let hr_fun : E4 → D := fun y => h (r • y)
  let kr_fun : E4 → D := fun y => k (r • y)
  have hDiff_memLp : MemLp (fun y => hr_fun y - kr_fun y) ep volume := by
    have h1 : MemLp (fun y => (h - k) (r • y)) ep volume := by
      rw [memLp_iff, eLpNorm_comp_smul_volume hp1 hr_pos (hh.sub hk_memLp).aestronglyMeasurable]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hh.sub hk_memLp).eLpNorm_lt_top
    simpa [hr_fun, kr_fun] using h1
  have hkr_memLp : MemLp kr_fun ep volume := by
    rw [memLp_iff, eLpNorm_comp_smul_volume hp1 hr_pos hk_memLp.aestronglyMeasurable]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk_memLp.eLpNorm_lt_top
  have hhr_memLp : MemLp hr_fun ep volume := by
    rw [memLp_iff, eLpNorm_comp_smul_volume hp1 hr_pos hh.aestronglyMeasurable]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh.eLpNorm_lt_top
  have hScale : ((r ^ 4)⁻¹) ^ (1 / p) ≤ 4 := by
    have h34 : (3 / 4 : ℝ) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hr_bounds.1 4
    have hinv : (r ^ 4)⁻¹ ≤ 4 :=
      (inv_anti₀ (by positivity) h34).trans (by norm_num : ((3 / 4 : ℝ) ^ 4)⁻¹ ≤ 4)
    have hle4 : ((r ^ 4)⁻¹) ^ (1 / p) ≤ (4 : ℝ) ^ (1 / p) :=
      Real.rpow_le_rpow (by positivity) hinv (by positivity)
    have h4le : (4 : ℝ) ^ (1 / p) ≤ (4 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hp_pos]; exact hp1)
    simpa using hle4.trans h4le
  have hTerm1 :
      eLpNorm ((fun y => hr_fun y - kr_fun y) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ)
        ep volume ≤ 4 * δ := by
    calc
      eLpNorm ((fun y => hr_fun y - kr_fun y) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ)
          ep volume
          ≤ eLpNorm (fun y => hr_fun y - kr_fun y) ep volume :=
            eLpNorm_mollify_le hp (mollBump n) hDiff_memLp
      _ = ENNReal.ofReal (((r ^ 4)⁻¹) ^ (1 / p)) * eLpNorm (h - k) ep volume :=
            eLpNorm_comp_smul_volume hp1 hr_pos (hh.sub hk_memLp).aestronglyMeasurable
      _ ≤ ENNReal.ofReal 4 * δ :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hScale) hk_close
      _ = 4 * δ := by simp
  have hM2_pre : AEStronglyMeasurable
      (fun x => (kr_fun ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x - k x) volume :=
    (hkr_memLp.aestronglyMeasurable.convolution _
      (mollBump n).continuous_normed.aestronglyMeasurable).sub hk_memLp.aestronglyMeasurable
  have hTerm2 :
      eLpNorm (fun x => (kr_fun ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x - k x)
        ep volume ≤ δ := by
    have hPt : ∀ x : E4,
        ‖(kr_fun ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x - k x‖ ≤
          ‖S.indicator (fun _ => η) x‖ := by
      intro x
      have hSwap : (kr_fun ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x =
          ∫ z, ρ z • k (r • (x - z)) ∂volume := by
        rw [convolution_eq_swap]
        rfl
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS, Real.norm_of_nonneg hη_pos.le, hSwap]
        have hx_norm : ‖x‖ ≤ 2 * R + 1 := by simpa [S, Metric.mem_closedBall] using hxS
        have hkx : k x = ∫ z, ρ z • k x ∂volume := by
          rw [integral_smul_const, (mollBump n).integral_normed, one_smul]
        have hInt1 : Integrable (fun z => ρ z • k (r • (x - z))) volume := by
          have hContZ : Continuous (fun z => ρ z • k (r • (x - z))) :=
            (mollBump n).continuous_normed.smul
              (hk_cont.comp ((continuous_const.sub continuous_id).const_smul r))
          exact hContZ.integrable_of_hasCompactSupport
            ((mollBump n).hasCompactSupport_normed.smul_right)
        have hInt2 : Integrable (fun z => ρ z • k x) volume :=
          (mollBump n).integrable_normed.smul_const (k x)
        conv_lhs => rw [hkx]
        rw [← integral_sub hInt1 hInt2]
        have hBound : ∀ z : E4, ‖ρ z • k (r • (x - z)) - ρ z • k x‖ ≤ ρ z * η := by
          intro z
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg ((mollBump n).nonneg_normed z)]
          by_cases hz : z ∈ Function.support ρ
          · rw [(mollBump n).support_normed_eq] at hz
            have hz_norm : ‖z‖ < mollEps n := by simpa [mollBump] using hz
            have hdist : dist (r • (x - z)) x < τ := by
              rw [dist_eq_norm]
              have hEq : r • (x - z) - x = -(1 - r) • x - r • z := by module
              rw [hEq]
              calc
                ‖-(1 - r) • x - r • z‖
                    ≤ ‖-(1 - r) • x‖ + ‖r • z‖ := norm_sub_le _ _
                _ = (1 - r) * ‖x‖ + r * ‖z‖ := by
                    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by linarith [hr_bounds.2.1]),
                      norm_smul, Real.norm_of_nonneg hr_pos.le]
                _ ≤ (1 - r) * (2 * R + 1) + 1 * mollEps n := by
                    refine add_le_add
                      (mul_le_mul_of_nonneg_left hx_norm (by linarith [hr_bounds.2.1]))
                      (mul_le_mul hr_bounds.2.1.le hz_norm.le (norm_nonneg _) zero_le_one)
                _ < τ := by rw [one_mul]; exact hN n hn
            have hkd : ‖k (r • (x - z)) - k x‖ < η := by
              rw [← dist_eq_norm]
              exact hτ hdist
            exact mul_le_mul_of_nonneg_left hkd.le ((mollBump n).nonneg_normed z)
          · have hz0 : (mollBump n).normed volume z = 0 := Function.notMem_support.mp hz
            dsimp only [ρ]
            rw [hz0, zero_mul, zero_mul]
        calc
          ‖∫ z, (ρ z • k (r • (x - z)) - ρ z • k x) ∂volume‖
              ≤ ∫ z, ‖ρ z • k (r • (x - z)) - ρ z • k x‖ ∂volume := norm_integral_le_integral_norm _
          _ ≤ ∫ z, ρ z * η ∂volume :=
                integral_mono (hInt1.sub hInt2).norm ((mollBump n).integrable_normed.mul_const η)
                  hBound
          _ = η := by rw [integral_mul_const, (mollBump n).integral_normed, one_mul]
      · rw [Set.indicator_of_notMem hxS, norm_zero, hSwap]
        have hx_gt : 2 * R + 1 < ‖x‖ := by
          simp only [S, Metric.mem_closedBall, dist_zero_right, not_le] at hxS
          exact hxS
        have hkx0 : k x = 0 := hk_zero_out x (by linarith)
        have hInt0 : (∫ z, ρ z • k (r • (x - z)) ∂volume) = 0 := by
          refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
          change ρ z • k (r • (x - z)) = 0
          by_cases hz : z ∈ Function.support ρ
          · rw [(mollBump n).support_normed_eq] at hz
            have hz_norm : ‖z‖ < mollEps n := by simpa [mollBump] using hz
            have hxz : 2 * R < ‖x - z‖ := by
              have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by simpa using norm_le_norm_sub_add x z
              linarith [hr_bounds.2.2.2]
            have hrxz : R < ‖r • (x - z)‖ := by
              rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
              nlinarith [hr_bounds.1, hR_ge]
            rw [hk_zero_out _ hrxz, smul_zero]
          · rw [Function.notMem_support.mp hz, zero_smul]
        rw [hInt0, hkx0, sub_zero, norm_zero]
    calc
      eLpNorm (fun x => (kr_fun ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x - k x)
          ep volume
          ≤ eLpNorm (S.indicator (fun _ : E4 => η)) ep volume :=
            eLpNorm_mono_ae hM2_pre (Eventually.of_forall hPt)
      _ = ENNReal.ofReal η * (volume S) ^ (1 / p) := by
            rw [eLpNorm_indicator_const hS_meas.nullMeasurableSet hep0 hepTop, htoReal,
              Real.enorm_eq_ofReal hη_pos.le, mul_comm]
      _ ≤ δ := by
            have h1 : ENNReal.ofReal η * (volume S) ^ (1 / p) =
                ENNReal.ofReal (η * ((volume S) ^ (1 / p)).toReal) := by
              rw [ENNReal.ofReal_mul hη_pos.le, ENNReal.ofReal_toReal hS_pow_ne_top]
            rw [h1, ← ENNReal.ofReal_toReal hδ_ne_top]
            refine ENNReal.ofReal_le_ofReal ?_
            have hle : ((volume S) ^ (1 / p)).toReal ≤ Mvol := by dsimp [Mvol]; linarith
            calc
              η * ((volume S) ^ (1 / p)).toReal
                  ≤ η * Mvol := mul_le_mul_of_nonneg_left hle hη_pos.le
              _ = δ.toReal / 2 := div_mul_cancel₀ _ hMvol_pos.ne'
              _ ≤ δ.toReal := half_le_self hδ_toReal_pos.le
  -- Convolution linearity: (h_r ⋆ ρ) x - (k_r ⋆ ρ) x = ((h_r - k_r) ⋆ ρ) x
  have hConvSub : ∀ x : E4,
      (hr_fun ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x -
        (kr_fun ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x =
      ((fun y => hr_fun y - kr_fun y) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x := by
    intro x
    have hExH : ConvolutionExistsAt hr_fun ρ x (ContinuousLinearMap.lsmul ℝ ℝ).flip volume :=
      (mollBump n).hasCompactSupport_normed.convolutionExists_right _
        (hhr_memLp.locallyIntegrable hep1) (mollBump n).continuous_normed x
    have hExK : ConvolutionExistsAt kr_fun ρ x (ContinuousLinearMap.lsmul ℝ ℝ).flip volume :=
      (mollBump n).hasCompactSupport_normed.convolutionExists_right _
        (hkr_memLp.locallyIntegrable hep1) (mollBump n).continuous_normed x
    rw [convolution_def, convolution_def, convolution_def, ← integral_sub hExH hExK]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [smul_sub]
  have hDecomp :
      (fun x => (hr_fun ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x - h x) =
      (fun x =>
        ((fun y => hr_fun y - kr_fun y) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x +
        ((kr_fun ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x - k x) +
        (k x - h x)) := by
    funext x
    rw [← hConvSub x]
    abel
  have hM1 : AEStronglyMeasurable
      ((fun y => hr_fun y - kr_fun y) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) volume :=
    hDiff_memLp.aestronglyMeasurable.convolution _ (mollBump n).continuous_normed.aestronglyMeasurable
  have hM2 : AEStronglyMeasurable
      (fun x => (kr_fun ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x - k x) volume :=
    (hkr_memLp.aestronglyMeasurable.convolution _
      (mollBump n).continuous_normed.aestronglyMeasurable).sub hk_memLp.aestronglyMeasurable
  have hM3 : AEStronglyMeasurable (fun x => k x - h x) volume :=
    hk_memLp.aestronglyMeasurable.sub hh.aestronglyMeasurable
  have hTerm3 : eLpNorm (fun x => k x - h x) ep volume ≤ δ := by
    have hEq : (fun x => k x - h x) = -(h - k) := by funext x; simp
    rw [hEq, eLpNorm_neg]
    exact hk_close
  rw [hDecomp]
  calc
    eLpNorm (fun x =>
        ((fun y => hr_fun y - kr_fun y) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x +
        ((kr_fun ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x - k x) +
        (k x - h x)) ep volume
        ≤ eLpNorm (fun x =>
            ((fun y => hr_fun y - kr_fun y) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x +
            ((kr_fun ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x - k x)) ep volume +
          eLpNorm (fun x => k x - h x) ep volume :=
            eLpNorm_add_le_real hep1 (hM1.add hM2) hM3
    _ ≤ (eLpNorm ((fun y => hr_fun y - kr_fun y) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ)
            ep volume +
          eLpNorm (fun x => (kr_fun ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x - k x)
            ep volume) +
          eLpNorm (fun x => k x - h x) ep volume :=
          add_le_add (eLpNorm_add_le_real hep1 hM1 hM2) le_rfl
    _ ≤ (4 * δ + δ) + δ := add_le_add (add_le_add hTerm1 hTerm2) hTerm3
    _ = 6 * δ := by ring
    _ ≤ 6 * (ε / 8) := mul_le_mul_of_nonneg_left (min_le_left _ _) bot_le
    _ ≤ ε := by
          have h1 : (6 : ℝ≥0∞) * (ε / 8) ≤ 8 * (ε / 8) :=
            mul_le_mul_of_nonneg_right (by norm_num) bot_le
          exact h1.trans (ENNReal.mul_div_le)

private lemma weak_ball_mollifier_deriv
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    {p : ℝ} (hp : 1 ≤ p)
    (u : Lp D (ENNReal.ofReal p) μ) (g : Fin 4 → Lp D (ENNReal.ofReal p) μ)
    (hWeak : ∀ ψ : E4 → ℝ, Test ψ → ∀ i : Fin 4,
      (∫ x : E4, ψ x • g i x ∂μ) = -(∫ x : E4, dir ψ i x • u x ∂μ))
    (n : ℕ) :
    let r := dilRadius n
    let ρ := (mollBump n).normed (volume : Measure E4)
    let u₀ : E4 → D := B.indicator u
    let g₀ : Fin 4 → E4 → D := fun i => B.indicator (g i)
    let f : E4 → D :=
      (fun y => u₀ (r • y)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    ∀ x ∈ B, ∀ i : Fin 4,
      dir f i x =
        ((fun y => r • g₀ i (r • y)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x := by
  intro r ρ u₀ g₀ f
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hep1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hr_bounds := dilRadius_bounds n
  have hr_pos : 0 < r := by linarith [hr_bounds.1]
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hu_int : Integrable (fun x => u x) μ := (Lp.memLp u).integrable hep1
  have hu₀_int : Integrable u₀ volume :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hu_int
  have hur_int : Integrable (fun y => u₀ (r • y)) volume :=
    hu₀_int.comp_smul hr_pos.ne'
  have hur_supp : HasCompactSupport (fun y => u₀ (r • y)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) 2) ?_
    intro y hy
    simp only [Function.mem_support, Metric.mem_closedBall, dist_zero_right] at hy ⊢
    have hmem : r • y ∈ B := by
      by_contra hnot
      exact hy (Set.indicator_of_notMem hnot _)
    have hlt : r * ‖y‖ < 1 := by
      rw [← norm_smul_of_nonneg hr_pos.le]
      simpa [B] using hmem
    nlinarith [hr_bounds.1]
  have hf_cd : ContDiff ℝ ∞ f :=
    (mollBump n).hasCompactSupport_normed.contDiff_convolution_right _
      hur_int.locallyIntegrable (mollBump n).contDiff_normed
  have hf_supp : HasCompactSupport f :=
    hur_supp.convolution _ (mollBump n).hasCompactSupport_normed
  refine ⟨hf_cd, hf_supp, fun x hx i => ?_⟩
  have hFD := ((mollBump n).hasCompactSupport_normed (μ := volume)).hasFDerivAt_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ).flip hur_int.locallyIntegrable
    ((mollBump n).contDiff_normed (μ := volume) (n := (1 : ℕ∞))) x
  have hDirEq : dir f i x = ∫ y : E4, (fderiv ℝ ρ (x - y) (b i)) • u₀ (r • y) ∂volume := by
    change fderiv ℝ f x (b i) = _
    rw [hFD.fderiv, convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ).flip
      hur_int.locallyIntegrable (((mollBump n).hasCompactSupport_normed (μ := volume)).fderiv ℝ)
      (((mollBump n).contDiff_normed (μ := volume) (n := (1 : ℕ∞))).continuous_fderiv one_ne_zero)
      x (b i)]
    rfl
  rw [hDirEq]
  -- Define test function ψ(w) = ρ(x - r⁻¹ • w)
  let ψ : E4 → ℝ := fun w => ρ (x - r⁻¹ • w)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    (mollBump n).contDiff_normed.comp (contDiff_const.sub (contDiff_id.const_smul r⁻¹))
  have hψ_supp_sub : Function.support ψ ⊆ Metric.closedBall (r • x) (r * mollEps n) := by
    intro w hw
    have hmem : x - r⁻¹ • w ∈ Function.support ρ := hw
    rw [(mollBump n).support_normed_eq] at hmem
    have hlt : ‖x - r⁻¹ • w‖ < mollEps n := by simpa [mollBump] using hmem
    simp only [Metric.mem_closedBall, dist_eq_norm]
    have heq : w - r • x = -r • (x - r⁻¹ • w) := by
      rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hr_pos.ne']; module
    rw [heq, norm_smul, norm_neg, Real.norm_of_nonneg hr_pos.le]
    exact mul_le_mul_of_nonneg_left hlt.le hr_pos.le
  have hψ_tsupp_sub_cb : tsupport ψ ⊆ Metric.closedBall (r • x) (r * mollEps n) :=
    closure_minimal hψ_supp_sub Metric.isClosed_closedBall
  have hψ_compact : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hψ_supp_sub
  have hψ_tsupp_B : tsupport ψ ⊆ B := by
    intro w hw
    have hcb := hψ_tsupp_sub_cb hw
    simp only [Metric.mem_closedBall, dist_eq_norm] at hcb
    simp only [B, Metric.mem_ball, dist_zero_right]
    have hx1 : ‖x‖ < 1 := by simpa [B] using hx
    have htri : ‖w‖ ≤ ‖w - r • x‖ + ‖r • x‖ := by simpa using norm_le_norm_sub_add w (r • x)
    have hrx : ‖r • x‖ = r * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
    have hrad : r * mollEps n + r * ‖x‖ < 1 := by
      have hm : mollEps n = (1 - r) / 4 := rfl
      rw [hm]
      nlinarith [hr_bounds.1, hr_bounds.2.1]
    linarith
  have hψ_test : Test ψ := ⟨hψ_cd, hψ_compact, hψ_tsupp_B⟩
  have hdψ : ∀ w : E4, dir ψ i w = -(r⁻¹) * (fderiv ℝ ρ (x - r⁻¹ • w) (b i)) := by
    intro w
    have hlin : HasFDerivAt (fun z : E4 => x - r⁻¹ • z)
        (-(r⁻¹ • ContinuousLinearMap.id ℝ E4)) w := by
      have h1 : HasFDerivAt (fun z : E4 => x - r⁻¹ • z)
          ((0 : E4 →L[ℝ] E4) - r⁻¹ • ContinuousLinearMap.id ℝ E4) w :=
        (hasFDerivAt_const x w).sub ((hasFDerivAt_id w).const_smul r⁻¹)
      rwa [zero_sub] at h1
    have hcomp : HasFDerivAt ψ
        ((fderiv ℝ ρ (x - r⁻¹ • w)).comp (-(r⁻¹ • ContinuousLinearMap.id ℝ E4))) w :=
      (((mollBump n).contDiff_normed (μ := volume) (n := (1 : ℕ∞))).differentiable one_ne_zero _).hasFDerivAt.comp w hlin
    change fderiv ℝ ψ w (b i) = _
    rw [hcomp.fderiv]
    simp [smul_eq_mul]
  have hSubst1 :
      (∫ y : E4, (fderiv ℝ ρ (x - y) (b i)) • u₀ (r • y) ∂volume) =
        (r ^ 4)⁻¹ • ∫ w : E4, (fderiv ℝ ρ (x - r⁻¹ • w) (b i)) • u₀ w ∂volume := by
    have hComp := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E4))
      (fun w : E4 => (fderiv ℝ ρ (x - r⁻¹ • w) (b i)) • u₀ w) r (hR := hr_pos.le)
    rw [finrank_E4] at hComp
    rw [← hComp]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [inv_smul_smul₀ hr_pos.ne']
  have hSubst2 :
      ((fun y => r • g₀ i (r • y)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x =
        (r ^ 4)⁻¹ • (r • ∫ w : E4, ψ w • g i w ∂μ) := by
    change (∫ y : E4, ρ (x - y) • (r • g₀ i (r • y)) ∂volume) = _
    have hComp := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E4))
      (fun w : E4 => r • (ψ w • g₀ i w)) r (hR := hr_pos.le)
    have hEqInt : (∫ y : E4, ρ (x - y) • (r • g₀ i (r • y)) ∂volume) =
        ∫ y : E4, (fun w : E4 => r • (ψ w • g₀ i w)) (r • y) ∂volume := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only [ψ]
      rw [inv_smul_smul₀ hr_pos.ne', smul_comm]
    rw [hEqInt, hComp, finrank_E4, integral_smul]
    congr 2
    have hInd : (fun w : E4 => ψ w • g₀ i w) = B.indicator (fun w => ψ w • g i w) := by
      funext w
      by_cases hw : w ∈ B <;> simp [g₀, hw]
    rw [hInd, integral_indicator Metric.isOpen_ball.measurableSet]
  rw [hSubst1, hSubst2, hWeak ψ hψ_test i]
  congr 1
  have hIndU : (fun w : E4 => (fderiv ℝ ρ (x - r⁻¹ • w) (b i)) • u₀ w) =
      B.indicator (fun w => -(r • (dir ψ i w • u w))) := by
    funext w
    by_cases hw : w ∈ B
    · simp only [u₀, Set.indicator_of_mem hw, hdψ w]
      rw [smul_smul, ← neg_smul]
      congr 1
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hr_pos.ne', neg_one_mul, neg_neg]
    · simp [u₀, hw]
  rw [hIndU, integral_indicator Metric.isOpen_ball.measurableSet, integral_neg, integral_smul,
    smul_neg]

/-! ### Part 3: Main public theorems -/

theorem original_unit_ball_weak_adjoint_first_jets_have_smooth_density_and_critical_bound :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let μ := (volume : Measure E4).restrict B;
  let b := S4StereographicMetric.basis;
  let C₀ := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel;
  let d := fun (ψ : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ ψ x (b i);
  ∀ (p : ℝ) (hp₂ : 2 ≤ p), p < 4 →
    let ep := ENNReal.ofReal p;
    let eq := ENNReal.ofReal (4 * p / (4 - p));
    letI : Fact (1 ≤ ep) := ⟨by
      have h : (1 : ℝ) ≤ p := by linarith
      simpa [ep] using ENNReal.ofReal_le_ofReal h⟩;
    let U := Lp C₀ ep μ;
    ∃ C > (0 : ℝ), ∀ (u : U) (g : Fin 4 → U),
      (∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
        ∀ i : Fin 4, (∫ x : E4, ψ x • g i x ∂μ) = -(∫ x : E4, d ψ i x • u x ∂μ)) →
      MemLp (fun x : E4 => u x) eq μ ∧
      (eLpNorm (fun x : E4 => u x) eq μ).toReal ≤ C * (‖u‖ + ∑ i : Fin 4, ‖g i‖) ∧
      ∃ f : ℕ → E4 → C₀,
        (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n)) ∧
        Tendsto (fun n => eLpNorm (fun x : E4 => f n x - u x) ep μ) atTop (𝓝 0) ∧
        ∀ i : Fin 4,
          Tendsto (fun n => eLpNorm (fun x : E4 => fderiv ℝ (f n) x (b i) - g i x) ep μ)
            atTop (𝓝 0) := by
  intro E4' B' μ' b' C₀' d' p hp₂ hp₄ ep eq U
  have hp1 : 1 ≤ p := by linarith
  have hp_gt1 : 1 < p := by linarith
  have hp_pos : 0 < p := by linarith
  have h4p : 0 < 4 - p := by linarith
  have hq_pos : 0 < 4 * p / (4 - p) := by positivity
  have hep1 : 1 ≤ ep := by simpa [ep] using ENNReal.ofReal_le_ofReal hp1
  have : Fact (1 ≤ ep) := ⟨hep1⟩
  have hep0 : ep ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hepTop : ep ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have heq0 : eq ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have heqTop : eq ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hq_toReal : eq.toReal = 4 * p / (4 - p) := ENNReal.toReal_ofReal hq_pos.le
  obtain ⟨C, hC_pos, hSmoothSob⟩ := smooth_unit_ball_sobolev_bound C₀ p hp₂ hp₄
  refine ⟨C, hC_pos, fun u g hWeak => ?_⟩
  let u₀ : E4 → C₀ := B.indicator u
  let g₀ : Fin 4 → E4 → C₀ := fun i => B.indicator (g i)
  have hu₀_mem : MemLp u₀ ep volume :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr (Lp.memLp u)
  have hg₀_mem : ∀ i : Fin 4, MemLp (g₀ i) ep volume := fun i =>
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr (Lp.memLp (g i))
  let f : ℕ → E4 → C₀ := fun n =>
    (fun y => u₀ (dilRadius n • y)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume]
      ((mollBump n).normed volume)
  have hMol := fun n => weak_ball_mollifier_deriv hp1 u g (fun ψ hψ i => hWeak ψ hψ.1 hψ.2.1 hψ.2.2 i) n
  have hf_smooth : ∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n) :=
    fun n => ⟨(hMol n).1, (hMol n).2.1⟩
  have hf_tendsto : Tendsto (fun n => eLpNorm (fun x => f n x - u x) ep μ) atTop (𝓝 0) := by
    have hGlobal := tendsto_mollify_dilate_eLpNorm hp_gt1 hu₀_mem
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGlobal (fun _ => bot_le)
      fun n => ?_
    calc
      eLpNorm (fun x => f n x - u x) ep μ
          = eLpNorm (fun x => f n x - u₀ x) ep μ := by
            refine eLpNorm_congr_ae ?_
            filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
            simp [u₀, hx]
      _ ≤ eLpNorm (fun x => f n x - u₀ x) ep volume :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
  have hdf_tendsto : ∀ i : Fin 4,
      Tendsto (fun n => eLpNorm (fun x => dir (f n) i x - g i x) ep μ) atTop (𝓝 0) := by
    intro i
    have hGlobal := tendsto_mollify_dilate_eLpNorm hp_gt1 (hg₀_mem i)
    have hScaleLim : Tendsto
        (fun n =>
          eLpNorm (fun x => ((fun y => g₀ i (dilRadius n • y))
            ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((mollBump n).normed volume)) x -
            g₀ i x) ep volume +
          ENNReal.ofReal (1 - dilRadius n) * eLpNorm (g₀ i) ep volume)
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => ENNReal.ofReal (1 - dilRadius n) * eLpNorm (g₀ i) ep volume)
          atTop (𝓝 0) := by
        have hSub0 : Tendsto (fun n => ENNReal.ofReal (1 - dilRadius n)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n => 1 - dilRadius n) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_dilRadius
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp h1
        simpa using ENNReal.Tendsto.mul_const hSub0 (Or.inr (hg₀_mem i).eLpNorm_lt_top.ne)
      simpa using hGlobal.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hScaleLim (fun _ => bot_le)
      fun n => ?_
    let r := dilRadius n
    have hr_bounds := dilRadius_bounds n
    have hr_pos : 0 < r := by linarith [hr_bounds.1]
    let ρ := (mollBump n).normed (volume : Measure E4)
    let conv_g := (fun y => g₀ i (r • y)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ
    have hConvSmul : ∀ x : E4,
        ((fun y => r • g₀ i (r • y)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ) x =
          r • conv_g x := by
      intro x
      change (∫ y, ρ (x - y) • (r • g₀ i (r • y)) ∂volume) = r • ∫ y, ρ (x - y) • g₀ i (r • y) ∂volume
      simp_rw [smul_comm (ρ _) r]
      exact integral_smul r _
    have hEqB : (fun x => dir (f n) i x - g i x) =ᵐ[μ]
        (fun x => r • (conv_g x - g₀ i x) + (r - 1) • g₀ i x) := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      rw [(hMol n).2.2 x hx i, hConvSmul x]
      dsimp only [g₀]
      rw [Set.indicator_of_mem hx]; module
    have hConvMeas : AEStronglyMeasurable conv_g volume :=
      ((hg₀_mem i).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul volume hr_pos.ne')).convolution _
        (mollBump n).continuous_normed.aestronglyMeasurable
    calc
      eLpNorm (fun x => dir (f n) i x - g i x) ep μ
          = eLpNorm (fun x => r • (conv_g x - g₀ i x) + (r - 1) • g₀ i x) ep μ :=
            eLpNorm_congr_ae hEqB
      _ ≤ eLpNorm (fun x => r • (conv_g x - g₀ i x) + (r - 1) • g₀ i x) ep volume :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ eLpNorm (fun x => r • (conv_g x - g₀ i x)) ep volume +
            eLpNorm (fun x => (r - 1) • g₀ i x) ep volume :=
            eLpNorm_add_le_real hep1
              ((hConvMeas.sub (hg₀_mem i).aestronglyMeasurable).const_smul r)
              ((hg₀_mem i).aestronglyMeasurable.const_smul (r - 1))
      _ = ENNReal.ofReal r * eLpNorm (fun x => conv_g x - g₀ i x) ep volume +
            ENNReal.ofReal (1 - r) * eLpNorm (g₀ i) ep volume := by
            have h1 := eLpNorm_const_smul r (fun x => conv_g x - g₀ i x) ep volume
            have h2 := eLpNorm_const_smul (r - 1) (g₀ i) ep volume
            change eLpNorm (r • fun x => conv_g x - g₀ i x) ep volume +
                eLpNorm ((r - 1) • g₀ i) ep volume = _
            rw [h1, h2, Real.enorm_eq_ofReal hr_pos.le,
              show ‖r - 1‖ₑ = ENNReal.ofReal (1 - r) by
                rw [Real.enorm_eq_ofReal_abs, abs_of_nonpos (by linarith [hr_bounds.2.1]), neg_sub]]
      _ ≤ 1 * eLpNorm (fun x => conv_g x - g₀ i x) ep volume +
            ENNReal.ofReal (1 - r) * eLpNorm (g₀ i) ep volume := by
            have hr1 : ENNReal.ofReal r ≤ 1 := by
              simpa using ENNReal.ofReal_le_ofReal hr_bounds.2.1.le
            exact add_le_add (mul_le_mul_of_nonneg_right hr1 bot_le) le_rfl
      _ = eLpNorm (fun x => conv_g x - g₀ i x) ep volume +
            ENNReal.ofReal (1 - r) * eLpNorm (g₀ i) ep volume := by rw [one_mul]
  -- Fatou step: pass to a.e.-convergent subsequence
  have hInMeas : TendstoInMeasure μ f atTop (fun x => u x) :=
    tendstoInMeasure_of_tendsto_eLpNorm hep0 hf_tendsto
  obtain ⟨ns, hns_mono, hAeConv⟩ := hInMeas.exists_seq_tendsto_ae
  have hRHS_lim :
      Tendsto (fun k =>
        ENNReal.ofReal C *
          ((eLpNorm (fun x => u x) ep μ + eLpNorm (fun x => f (ns k) x - u x) ep μ) +
            ∑ i : Fin 4,
              (eLpNorm (fun x => g i x) ep μ + eLpNorm (fun x => dir (f (ns k)) i x - g i x) ep μ)))
        atTop
        (𝓝 (ENNReal.ofReal C *
          (eLpNorm (fun x => u x) ep μ + ∑ i : Fin 4, eLpNorm (fun x => g i x) ep μ))) := by
    have h1 : Tendsto (fun k => eLpNorm (fun x => u x) ep μ +
        eLpNorm (fun x => f (ns k) x - u x) ep μ) atTop (𝓝 (eLpNorm (fun x => u x) ep μ)) := by
      simpa using tendsto_const_nhds.add (hf_tendsto.comp hns_mono.tendsto_atTop)
    have h2 : Tendsto (fun k => ∑ i : Fin 4,
        (eLpNorm (fun x => g i x) ep μ + eLpNorm (fun x => dir (f (ns k)) i x - g i x) ep μ))
        atTop (𝓝 (∑ i : Fin 4, eLpNorm (fun x => g i x) ep μ)) := by
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      simpa using tendsto_const_nhds.add ((hdf_tendsto i).comp hns_mono.tendsto_atTop)
    exact ENNReal.Tendsto.const_mul (h1.add h2) (Or.inr ENNReal.ofReal_ne_top)
  let Bnd : ℝ≥0∞ := ENNReal.ofReal C *
    (eLpNorm (fun x => u x) ep μ + ∑ i : Fin 4, eLpNorm (fun x => g i x) ep μ)
  have hBnd_ne_top : Bnd ≠ (∞ : ℝ≥0∞) := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    refine ENNReal.add_ne_top.mpr ⟨(Lp.memLp u).eLpNorm_lt_top.ne, ?_⟩
    exact (ENNReal.sum_lt_top.mpr fun i _ => (Lp.memLp (g i)).eLpNorm_lt_top).ne
  have hSeqBound : ∀ k : ℕ,
      eLpNorm (f (ns k)) eq μ ≤
        ENNReal.ofReal C *
          ((eLpNorm (fun x => u x) ep μ + eLpNorm (fun x => f (ns k) x - u x) ep μ) +
            ∑ i : Fin 4,
              (eLpNorm (fun x => g i x) ep μ +
                eLpNorm (fun x => dir (f (ns k)) i x - g i x) ep μ)) := by
    intro k
    refine (hSmoothSob (f (ns k)) (hf_smooth (ns k)).1).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) bot_le
    · have heq : f (ns k) = (fun x => u x + (f (ns k) x - u x)) := by funext x; abel
      conv_lhs => rw [heq]
      exact eLpNorm_add_le_real hep1 (Lp.aestronglyMeasurable u)
        (((hf_smooth (ns k)).1.continuous.aestronglyMeasurable).sub (Lp.aestronglyMeasurable u))
    · refine Finset.sum_le_sum fun i _ => ?_
      have heq : (fun x => dir (f (ns k)) i x) =
          (fun x => g i x + (dir (f (ns k)) i x - g i x)) := by funext x; abel
      rw [heq]
      have hdm : AEStronglyMeasurable (fun x => dir (f (ns k)) i x) μ :=
        (((hf_smooth (ns k)).1.continuous_fderiv (by simp)).clm_apply
          continuous_const).aestronglyMeasurable
      exact eLpNorm_add_le_real hep1 (Lp.aestronglyMeasurable (g i))
        (hdm.sub (Lp.aestronglyMeasurable (g i)))
  have hFatou : eLpNorm (fun x => u x) eq μ ≤ Bnd := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal heq0 heqTop (Lp.aestronglyMeasurable u), hq_toReal]
    have hAeLiminf : ∀ᵐ x ∂μ,
        ‖u x‖ₑ ^ (4 * p / (4 - p)) = liminf (fun k => ‖f (ns k) x‖ₑ ^ (4 * p / (4 - p))) atTop := by
      filter_upwards [hAeConv] with x hx
      have hCont : Continuous (fun z : C₀ => ‖z‖ₑ ^ (4 * p / (4 - p))) :=
        ENNReal.continuous_rpow_const.comp continuous_enorm
      exact ((hCont.tendsto (u x)).comp hx).liminf_eq.symm
    have hLintLe :
        ∫⁻ x, ‖u x‖ₑ ^ (4 * p / (4 - p)) ∂μ ≤ Bnd ^ (4 * p / (4 - p)) := by
      calc
        ∫⁻ x, ‖u x‖ₑ ^ (4 * p / (4 - p)) ∂μ
            = ∫⁻ x, liminf (fun k => ‖f (ns k) x‖ₑ ^ (4 * p / (4 - p))) atTop ∂μ :=
              lintegral_congr_ae hAeLiminf
        _ ≤ liminf (fun k => ∫⁻ x, ‖f (ns k) x‖ₑ ^ (4 * p / (4 - p)) ∂μ) atTop :=
              lintegral_liminf_le' fun k =>
                ((hf_smooth (ns k)).1.continuous.aestronglyMeasurable.enorm).pow_const _
        _ ≤ liminf (fun k =>
              (ENNReal.ofReal C *
                ((eLpNorm (fun x => u x) ep μ + eLpNorm (fun x => f (ns k) x - u x) ep μ) +
                  ∑ i : Fin 4,
                    (eLpNorm (fun x => g i x) ep μ +
                      eLpNorm (fun x => dir (f (ns k)) i x - g i x) ep μ))) ^
                (4 * p / (4 - p))) atTop := by
              refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
                (by isBoundedDefault) (by isBoundedDefault)
              have hEqK :
                  ∫⁻ x, ‖f (ns k) x‖ₑ ^ (4 * p / (4 - p)) ∂μ =
                    (eLpNorm (f (ns k)) eq μ) ^ (4 * p / (4 - p)) := by
                rw [eLpNorm_eq_lintegral_rpow_enorm_toReal heq0 heqTop
                  (hf_smooth (ns k)).1.continuous.aestronglyMeasurable, hq_toReal,
                  ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
              rw [hEqK]
              exact ENNReal.rpow_le_rpow (hSeqBound k) hq_pos.le
        _ = Bnd ^ (4 * p / (4 - p)) :=
              ((ENNReal.continuous_rpow_const.tendsto Bnd).comp hRHS_lim).liminf_eq
    calc
      (∫⁻ x, ‖u x‖ₑ ^ (4 * p / (4 - p)) ∂μ) ^ (1 / (4 * p / (4 - p)))
          ≤ (Bnd ^ (4 * p / (4 - p))) ^ (1 / (4 * p / (4 - p))) :=
            ENNReal.rpow_le_rpow hLintLe (by positivity)
      _ = Bnd := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
  have hMemEq : MemLp (fun x => u x) eq μ := lt_of_le_of_lt hFatou hBnd_ne_top.lt_top
  have hToRealBound : (eLpNorm (fun x => u x) eq μ).toReal ≤ C * (‖u‖ + ∑ i : Fin 4, ‖g i‖) := by
    have h1 := ENNReal.toReal_mono hBnd_ne_top hFatou
    have hBndEq : Bnd.toReal = C * (‖u‖ + ∑ i : Fin 4, ‖g i‖) := by
      dsimp only [Bnd]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le,
        ENNReal.toReal_add (Lp.memLp u).eLpNorm_lt_top.ne
          (ENNReal.sum_lt_top.mpr fun i _ => (Lp.memLp (g i)).eLpNorm_lt_top).ne,
        ENNReal.toReal_sum fun i _ => (Lp.memLp (g i)).eLpNorm_lt_top.ne]
      congr 1
    rwa [hBndEq] at h1
  exact ⟨hMemEq, hToRealBound, f, hf_smooth, hf_tendsto, hdf_tendsto⟩

private lemma coulomb_bracket_term_bound
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {p : ℝ} (hp₂ : 2 < p) (hp₄ : p < 4)
    {Bfun : D → D → D} (hB_cont : Continuous (fun q : D × D => Bfun q.1 q.2))
    {M : ℝ} (hM_nn : 0 ≤ M) (hB_bound : ∀ x y : D, ‖Bfun x y‖ ≤ M * ‖x‖ * ‖y‖)
    {a v : E4 → D} (ha : MemLp a 4 μ)
    (hv : MemLp v (ENNReal.ofReal (4 * p / (4 - p))) μ) :
    MemLp (fun x => Bfun (a x) (v x)) (ENNReal.ofReal p) μ ∧
      eLpNorm (fun x => Bfun (a x) (v x)) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal M * eLpNorm a 4 μ * eLpNorm v (ENNReal.ofReal (4 * p / (4 - p))) μ := by
  let ep := ENNReal.ofReal p
  let eq := ENNReal.ofReal (4 * p / (4 - p))
  have hp_pos : 0 < p := by linarith
  have h4p : 0 < 4 - p := by linarith
  have hq_pos : 0 < 4 * p / (4 - p) := by positivity
  have hep0 : ep ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hepTop : ep ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have heq0 : eq ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have heqTop : eq ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have h40 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have h4Top : (4 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := by norm_num
  have hp_toReal : ep.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hq_toReal : eq.toReal = 4 * p / (4 - p) := ENNReal.toReal_ofReal hq_pos.le
  have h4_toReal : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  have hMeas : AEStronglyMeasurable (fun x => Bfun (a x) (v x)) μ :=
    hB_cont.comp_aestronglyMeasurable (ha.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)
  have hConj : Real.HolderConjugate (4 / p) (4 / (4 - p)) :=
    ⟨by rw [inv_one]; field_simp [hp_pos.ne', h4p.ne']; ring, by positivity, by positivity⟩
  have hPt : ∀ x : E4, ‖Bfun (a x) (v x)‖ₑ ^ p ≤
      ENNReal.ofReal M ^ p * (‖a x‖ₑ ^ p * ‖v x‖ₑ ^ p) := by
    intro x
    have hle : ‖Bfun (a x) (v x)‖ₑ ≤ ENNReal.ofReal M * (‖a x‖ₑ * ‖v x‖ₑ) := by
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hM_nn, ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (hB_bound (a x) (v x))
    calc
      ‖Bfun (a x) (v x)‖ₑ ^ p
          ≤ (ENNReal.ofReal M * (‖a x‖ₑ * ‖v x‖ₑ)) ^ p :=
            ENNReal.rpow_le_rpow hle hp_pos.le
      _ = ENNReal.ofReal M ^ p * (‖a x‖ₑ * ‖v x‖ₑ) ^ p :=
            ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
      _ = ENNReal.ofReal M ^ p * (‖a x‖ₑ ^ p * ‖v x‖ₑ ^ p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
  have hLint :
      ∫⁻ x, ‖Bfun (a x) (v x)‖ₑ ^ p ∂μ ≤
        ENNReal.ofReal M ^ p *
          ((∫⁻ x, ‖a x‖ₑ ^ (4 : ℝ) ∂μ) ^ (1 / (4 / p)) *
            (∫⁻ x, ‖v x‖ₑ ^ (4 * p / (4 - p)) ∂μ) ^ (1 / (4 / (4 - p)))) := by
    have hHold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hConj
      (ha.aestronglyMeasurable.enorm.pow_const p)
      (hv.aestronglyMeasurable.enorm.pow_const p)
    have hEq1 : (∫⁻ x, (‖a x‖ₑ ^ p) ^ (4 / p) ∂μ) = ∫⁻ x, ‖a x‖ₑ ^ (4 : ℝ) ∂μ := by
      refine lintegral_congr fun x => ?_
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp_pos.ne']
    have hEq2 : (∫⁻ x, (‖v x‖ₑ ^ p) ^ (4 / (4 - p)) ∂μ) =
        ∫⁻ x, ‖v x‖ₑ ^ (4 * p / (4 - p)) ∂μ := by
      refine lintegral_congr fun x => ?_
      rw [← ENNReal.rpow_mul]
      congr 1
      ring
    rw [hEq1, hEq2] at hHold
    calc
      ∫⁻ x, ‖Bfun (a x) (v x)‖ₑ ^ p ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal M ^ p * (‖a x‖ₑ ^ p * ‖v x‖ₑ ^ p) ∂μ :=
            lintegral_mono hPt
      _ = ENNReal.ofReal M ^ p * ∫⁻ x, ‖a x‖ₑ ^ p * ‖v x‖ₑ ^ p ∂μ :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)
      _ ≤ _ := mul_le_mul_of_nonneg_left hHold bot_le
  have hBound : eLpNorm (fun x => Bfun (a x) (v x)) ep μ ≤
      ENNReal.ofReal M * eLpNorm a 4 μ * eLpNorm v eq μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hep0 hepTop hMeas, hp_toReal,
      eLpNorm_eq_lintegral_rpow_enorm_toReal h40 h4Top ha.aestronglyMeasurable, h4_toReal,
      eLpNorm_eq_lintegral_rpow_enorm_toReal heq0 heqTop hv.aestronglyMeasurable, hq_toReal]
    calc
      (∫⁻ x, ‖Bfun (a x) (v x)‖ₑ ^ p ∂μ) ^ (1 / p)
          ≤ (ENNReal.ofReal M ^ p *
              ((∫⁻ x, ‖a x‖ₑ ^ (4 : ℝ) ∂μ) ^ (1 / (4 / p)) *
                (∫⁻ x, ‖v x‖ₑ ^ (4 * p / (4 - p)) ∂μ) ^ (1 / (4 / (4 - p))))) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hLint (by positivity)
      _ = (ENNReal.ofReal M ^ p) ^ (1 / p) *
            (((∫⁻ x, ‖a x‖ₑ ^ (4 : ℝ) ∂μ) ^ (1 / (4 / p))) ^ (1 / p) *
              ((∫⁻ x, ‖v x‖ₑ ^ (4 * p / (4 - p)) ∂μ) ^ (1 / (4 / (4 - p)))) ^ (1 / p)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      _ = ENNReal.ofReal M *
            (∫⁻ x, ‖a x‖ₑ ^ (4 : ℝ) ∂μ) ^ (1 / (4 : ℝ)) *
            (∫⁻ x, ‖v x‖ₑ ^ (4 * p / (4 - p)) ∂μ) ^ (1 / (4 * p / (4 - p))) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_assoc]
            congr 2
            · congr 1; field_simp [hp_pos.ne']
            · congr 1; field_simp [hp_pos.ne', h4p.ne']
  have hMem : MemLp (fun x => Bfun (a x) (v x)) ep μ :=
    lt_of_le_of_lt hBound
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha.eLpNorm_lt_top)
        hv.eLpNorm_lt_top)
  exact ⟨hMem, hBound⟩

private lemma coulomb_bracket_estimate_of_sobolev
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (p : ℝ) (hp₂ : 2 < p) (hp₄ : p < 4)
    (ep : ℝ≥0∞) (hep : ep = ENNReal.ofReal p) [Fact (1 ≤ ep)]
    (W : Submodule ℝ (Lp D ep μ × ((Fin 4 → Lp D ep μ) × (Fin 4 → Fin 4 → Lp D ep μ))))
    (hWset : (W : Set (Lp D ep μ × ((Fin 4 → Lp D ep μ) × (Fin 4 → Fin 4 → Lp D ep μ)))) = {a |
      (∀ i : Fin 4, ∀ ψ : E4 → ℝ, Test ψ →
        (∫ x : E4, ψ x • a.2.1 i x ∂μ) = -(∫ x : E4, dir ψ i x • a.1 x ∂μ)) ∧
      (∀ i j : Fin 4, ∀ ψ : E4 → ℝ, Test ψ →
        (∫ x : E4, ψ x • a.2.2 i j x ∂μ) = -(∫ x : E4, dir ψ j x • a.2.1 i x ∂μ))})
    (hWnorm : ∀ w : W,
      ‖w.val.1‖ + (∑ i : Fin 4, ‖w.val.2.1 i‖) +
        (∑ i : Fin 4, ∑ j : Fin 4, ‖w.val.2.2 i j‖) ≤ 21 * ‖w‖)
    {C₁ : ℝ} (hC₁_pos : 0 < C₁)
    (hSob : ∀ (u : Lp D ep μ) (g : Fin 4 → Lp D ep μ),
      (∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
        ∀ i : Fin 4, (∫ x : E4, ψ x • g i x ∂μ) = -(∫ x : E4, dir ψ i x • u x ∂μ)) →
      MemLp (fun x : E4 => u x) (ENNReal.ofReal (4 * p / (4 - p))) μ ∧
      (eLpNorm (fun x : E4 => u x) (ENNReal.ofReal (4 * p / (4 - p))) μ).toReal ≤
        C₁ * (‖u‖ + ∑ i : Fin 4, ‖g i‖))
    (Bfun : D → D → D) (hB_cont : Continuous (fun q : D × D => Bfun q.1 q.2))
    (M : ℝ) (hM_nn : 0 ≤ M) (hB_bound : ∀ x y : D, ‖Bfun x y‖ ≤ M * ‖x‖ * ‖y‖) :
    let eq := ENNReal.ofReal (4 * p / (4 - p))
    let R := fun (a : Fin 4 → Lp D 4 μ) (w : W) (x : E4) =>
      ∑ i : Fin 4, Bfun (a i x) (w.val.2.1 i x)
    ∃ C > (0 : ℝ), ∀ w : W,
      MemLp (fun x : E4 => w.val.1 x) eq μ ∧
      (∀ i : Fin 4, MemLp (fun x : E4 => w.val.2.1 i x) eq μ) ∧
      ((eLpNorm (fun x : E4 => w.val.1 x) eq μ).toReal +
        ∑ i : Fin 4, (eLpNorm (fun x : E4 => w.val.2.1 i x) eq μ).toReal) ≤ C * ‖w‖ ∧
      ∀ a : Fin 4 → Lp D 4 μ,
        MemLp (R a w) ep μ ∧
        (eLpNorm (R a w) ep μ).toReal ≤ C * (∑ i : Fin 4, ‖a i‖) * ‖w‖ := by
  subst hep
  intro eq R
  have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hep1 : 1 ≤ ENNReal.ofReal p := Fact.out
  let C : ℝ := max (42 * C₁) (21 * C₁ * M + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < 42 * C₁) (le_max_left _ _)
  refine ⟨C, hC_pos, fun w => ?_⟩
  have hwMem :
      (∀ i : Fin 4, ∀ ψ : E4 → ℝ, Test ψ →
        (∫ x : E4, ψ x • w.val.2.1 i x ∂μ) = -(∫ x : E4, dir ψ i x • w.val.1 x ∂μ)) ∧
      (∀ i j : Fin 4, ∀ ψ : E4 → ℝ, Test ψ →
        (∫ x : E4, ψ x • w.val.2.2 i j x ∂μ) = -(∫ x : E4, dir ψ j x • w.val.2.1 i x ∂μ)) := by
    have h : w.val ∈ (W : Set _) := w.property
    rwa [hWset] at h
  have h0 := hSob w.val.1 w.val.2.1 (fun ψ h1 h2 h3 i => hwMem.1 i ψ ⟨h1, h2, h3⟩)
  have h1 : ∀ i : Fin 4,
      MemLp (fun x : E4 => w.val.2.1 i x) eq μ ∧
      (eLpNorm (fun x : E4 => w.val.2.1 i x) eq μ).toReal ≤
        C₁ * (‖w.val.2.1 i‖ + ∑ j : Fin 4, ‖w.val.2.2 i j‖) := fun i =>
    hSob (w.val.2.1 i) (w.val.2.2 i) (fun ψ h1 h2 h3 j => hwMem.2 i j ψ ⟨h1, h2, h3⟩)
  have hNle := hWnorm w
  have hSumEq :
      (eLpNorm (fun x : E4 => w.val.1 x) eq μ).toReal +
        ∑ i : Fin 4, (eLpNorm (fun x : E4 => w.val.2.1 i x) eq μ).toReal ≤ C * ‖w‖ := by
    have hS1 :
        ∑ i : Fin 4, (eLpNorm (fun x : E4 => w.val.2.1 i x) eq μ).toReal ≤
          C₁ * (∑ i : Fin 4, ‖w.val.2.1 i‖ + ∑ i : Fin 4, ∑ j : Fin 4, ‖w.val.2.2 i j‖) := by
      calc
        ∑ i : Fin 4, (eLpNorm (fun x : E4 => w.val.2.1 i x) eq μ).toReal
            ≤ ∑ i : Fin 4, C₁ * (‖w.val.2.1 i‖ + ∑ j : Fin 4, ‖w.val.2.2 i j‖) :=
              Finset.sum_le_sum fun i _ => (h1 i).2
        _ = C₁ * ∑ i : Fin 4, (‖w.val.2.1 i‖ + ∑ j : Fin 4, ‖w.val.2.2 i j‖) :=
              (Finset.mul_sum _ _ _).symm
        _ = C₁ * (∑ i : Fin 4, ‖w.val.2.1 i‖ + ∑ i : Fin 4, ∑ j : Fin 4, ‖w.val.2.2 i j‖) := by
              rw [Finset.sum_add_distrib]
    have hnn0 : 0 ≤ ‖w.val.1‖ := norm_nonneg _
    have hnn1 : 0 ≤ ∑ i : Fin 4, ‖w.val.2.1 i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    have hnn2 : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, ‖w.val.2.2 i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    have hComb :
        (‖w.val.1‖ + ∑ i : Fin 4, ‖w.val.2.1 i‖) +
          (∑ i : Fin 4, ‖w.val.2.1 i‖ + ∑ i : Fin 4, ∑ j : Fin 4, ‖w.val.2.2 i j‖) ≤
          2 * (‖w.val.1‖ + (∑ i : Fin 4, ‖w.val.2.1 i‖) +
            (∑ i : Fin 4, ∑ j : Fin 4, ‖w.val.2.2 i j‖)) := by
      linarith
    calc
      (eLpNorm (fun x : E4 => w.val.1 x) eq μ).toReal +
          ∑ i : Fin 4, (eLpNorm (fun x : E4 => w.val.2.1 i x) eq μ).toReal
          ≤ C₁ * (‖w.val.1‖ + ∑ i : Fin 4, ‖w.val.2.1 i‖) +
            C₁ * (∑ i : Fin 4, ‖w.val.2.1 i‖ + ∑ i : Fin 4, ∑ j : Fin 4, ‖w.val.2.2 i j‖) :=
            add_le_add h0.2 hS1
      _ = C₁ * ((‖w.val.1‖ + ∑ i : Fin 4, ‖w.val.2.1 i‖) +
            (∑ i : Fin 4, ‖w.val.2.1 i‖ + ∑ i : Fin 4, ∑ j : Fin 4, ‖w.val.2.2 i j‖)) := by ring
      _ ≤ C₁ * (2 * (‖w.val.1‖ + (∑ i : Fin 4, ‖w.val.2.1 i‖) +
            (∑ i : Fin 4, ∑ j : Fin 4, ‖w.val.2.2 i j‖))) :=
            mul_le_mul_of_nonneg_left hComb hC₁_pos.le
      _ ≤ C₁ * (2 * (21 * ‖w‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNle (by norm_num)) hC₁_pos.le
      _ = (42 * C₁) * ‖w‖ := by ring
      _ ≤ C * ‖w‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  refine ⟨h0.1, fun i => (h1 i).1, hSumEq, fun a => ?_⟩
  have hTerm : ∀ i : Fin 4,
      MemLp (fun x : E4 => Bfun (a i x) (w.val.2.1 i x)) (ENNReal.ofReal p) μ ∧
      eLpNorm (fun x : E4 => Bfun (a i x) (w.val.2.1 i x)) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal M * eLpNorm (a i) 4 μ * eLpNorm (fun x => w.val.2.1 i x) eq μ := fun i =>
    coulomb_bracket_term_bound hp₂ hp₄ hB_cont hM_nn hB_bound (Lp.memLp (a i)) (h1 i).1
  have hRMem : MemLp (R a w) (ENNReal.ofReal p) μ := by
    change MemLp (fun x : E4 => ∑ i : Fin 4, Bfun (a i x) (w.val.2.1 i x)) (ENNReal.ofReal p) μ
    exact memLp_finsetSum Finset.univ fun i _ => (hTerm i).1
  refine ⟨hRMem, ?_⟩
  have hTermBound : ∀ i : Fin 4,
      (eLpNorm (fun x : E4 => Bfun (a i x) (w.val.2.1 i x)) (ENNReal.ofReal p) μ).toReal ≤
        (21 * C₁ * M) * ‖a i‖ * ‖w‖ := by
    intro i
    have hFin : ENNReal.ofReal M * eLpNorm (a i) 4 μ * eLpNorm (fun x => w.val.2.1 i x) eq μ ≠
        (∞ : ℝ≥0∞) :=
      ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp (a i)).eLpNorm_lt_top.ne)
        (h1 i).1.eLpNorm_lt_top.ne
    have hR1 := ENNReal.toReal_mono hFin (hTerm i).2
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nn] at hR1
    have hwi : (eLpNorm (fun x : E4 => w.val.2.1 i x) eq μ).toReal ≤ (21 * C₁) * ‖w‖ := by
      have hpart : ‖w.val.2.1 i‖ + ∑ j : Fin 4, ‖w.val.2.2 i j‖ ≤
          ‖w.val.1‖ + (∑ k : Fin 4, ‖w.val.2.1 k‖) +
            (∑ k : Fin 4, ∑ j : Fin 4, ‖w.val.2.2 k j‖) := by
        have hs1 : ‖w.val.2.1 i‖ ≤ ∑ k : Fin 4, ‖w.val.2.1 k‖ :=
          Finset.single_le_sum (fun k _ => norm_nonneg _) (Finset.mem_univ i)
        have hs2 : ∑ j : Fin 4, ‖w.val.2.2 i j‖ ≤ ∑ k : Fin 4, ∑ j : Fin 4, ‖w.val.2.2 k j‖ :=
          Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j _ => norm_nonneg _)
            (Finset.mem_univ i)
        linarith [norm_nonneg w.val.1]
      calc
        (eLpNorm (fun x : E4 => w.val.2.1 i x) eq μ).toReal
            ≤ C₁ * (‖w.val.2.1 i‖ + ∑ j : Fin 4, ‖w.val.2.2 i j‖) := (h1 i).2
        _ ≤ C₁ * (‖w.val.1‖ + (∑ k : Fin 4, ‖w.val.2.1 k‖) +
              (∑ k : Fin 4, ∑ j : Fin 4, ‖w.val.2.2 k j‖)) :=
            mul_le_mul_of_nonneg_left hpart hC₁_pos.le
        _ ≤ C₁ * (21 * ‖w‖) := mul_le_mul_of_nonneg_left hNle hC₁_pos.le
        _ = (21 * C₁) * ‖w‖ := by ring
    calc
      (eLpNorm (fun x : E4 => Bfun (a i x) (w.val.2.1 i x)) (ENNReal.ofReal p) μ).toReal
          ≤ M * (eLpNorm (a i) 4 μ).toReal *
            (eLpNorm (fun x : E4 => w.val.2.1 i x) eq μ).toReal := hR1
      _ = M * ‖a i‖ * (eLpNorm (fun x : E4 => w.val.2.1 i x) eq μ).toReal := by
            simp [Lp.norm_def]
      _ ≤ M * ‖a i‖ * ((21 * C₁) * ‖w‖) :=
            mul_le_mul_of_nonneg_left hwi (mul_nonneg hM_nn (norm_nonneg _))
      _ = (21 * C₁ * M) * ‖a i‖ * ‖w‖ := by ring
  have hSumFin : (∑ i : Fin 4, eLpNorm (fun x : E4 => Bfun (a i x) (w.val.2.1 i x)) (ENNReal.ofReal p) μ) ≠
      (∞ : ℝ≥0∞) :=
    (ENNReal.sum_lt_top.mpr fun i _ => (hTerm i).1.eLpNorm_lt_top).ne
  have hSumE :
      eLpNorm (R a w) (ENNReal.ofReal p) μ ≤
        ∑ i : Fin 4, eLpNorm (fun x : E4 => Bfun (a i x) (w.val.2.1 i x)) (ENNReal.ofReal p) μ :=
    eLpNorm_finset_sum_le_real hep1 Finset.univ (fun i _ => (hTerm i).1.aestronglyMeasurable)
  calc
    (eLpNorm (R a w) (ENNReal.ofReal p) μ).toReal
        ≤ (∑ i : Fin 4, eLpNorm (fun x : E4 => Bfun (a i x) (w.val.2.1 i x)) (ENNReal.ofReal p) μ).toReal :=
          ENNReal.toReal_mono hSumFin hSumE
    _ = ∑ i : Fin 4, (eLpNorm (fun x : E4 => Bfun (a i x) (w.val.2.1 i x)) (ENNReal.ofReal p) μ).toReal :=
          ENNReal.toReal_sum fun i _ => (hTerm i).1.eLpNorm_lt_top.ne
    _ ≤ ∑ i : Fin 4, (21 * C₁ * M) * ‖a i‖ * ‖w‖ :=
          Finset.sum_le_sum fun i _ => hTermBound i
    _ = (21 * C₁ * M) * (∑ i : Fin 4, ‖a i‖) * ‖w‖ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ C * (∑ i : Fin 4, ‖a i‖) * ‖w‖ := by
          have hC2 : 21 * C₁ * M ≤ C :=
            (show 21 * C₁ * M ≤ 21 * C₁ * M + 1 by linarith).trans (le_max_right _ _)
          have hsum_nn : 0 ≤ ∑ i : Fin 4, ‖a i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC2 hsum_nn) (norm_nonneg _)

set_option backward.isDefEq.respectTransparency false in
private lemma originalModelCommutatorBilinear_cont_and_bound :
    let bracket := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear
    Continuous (fun q : C₀ × C₀ => bracket q.1 q.2) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : C₀, ‖bracket x y‖ ≤ M * ‖x‖ * ‖y‖ := by
  intro bracket
  obtain ⟨M, hM_pos, hM⟩ := bracket.isBoundedBilinearMap.bound
  exact ⟨bracket.isBoundedBilinearMap.continuous, M, hM_pos.le, hM⟩

set_option maxHeartbeats 4000000 in
theorem same_original_adjoint_W2p_domain_supplies_actual_Coulomb_bracket_estimate :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let μ := (volume : Measure E4).restrict B;
  let b := S4StereographicMetric.basis;
  let C₀ := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel;
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let V := (μ Set.univ).toReal;
  ∀ (p : ℝ) (hp₂ : 2 < p),
    let ep := ENNReal.ofReal p;
    letI : Fact (1 ≤ ep) := ⟨by
      have h : (1 : ℝ) ≤ p := by linarith
      simpa [ep] using ENNReal.ofReal_le_ofReal h⟩;
    let U := Lp C₀ ep μ;
    let A := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U));
    let Test := fun ψ : E4 → ℝ => ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ B;
    let Weak := fun (f g : U) (i : Fin 4) => ∀ ψ, Test ψ →
      (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, d ψ i x • f x ∂μ);
    let N := fun a : A => ‖a.1‖ + (∑ i : Fin 4, ‖a.2.1 i‖) +
      ∑ i : Fin 4, ∑ j : Fin 4, ‖a.2.2 i j‖;
    0 < V ∧
    ∃ W : Submodule ℝ A,
      (W : Set A) = {a | (∀ i : Fin 4, Weak a.1 (a.2.1 i) i) ∧
        (∀ i j : Fin 4, Weak (a.2.1 i) (a.2.2 i j) j)} ∧
      IsClosed (W : Set A) ∧ CompleteSpace W ∧
      Function.Injective (fun a : W => a.val.1) ∧
      (∀ a : W, ‖a‖ ≤ N a.val ∧ N a.val ≤ 21 * ‖a‖) ∧
      (∀ f : E4 → C₀, ContDiff ℝ ∞ f →
        ∃ a : W,
          (fun x : E4 => a.val.1 x) =ᵐ[μ] f ∧
          (∀ i : Fin 4, (fun x : E4 => a.val.2.1 i x) =ᵐ[μ]
            (fun x => fderiv ℝ f x (b i))) ∧
          (∀ i j : Fin 4, (fun x : E4 => a.val.2.2 i j x) =ᵐ[μ]
            (fun x => fderiv ℝ (fun q => fderiv ℝ f q (b i)) x (b j)))) ∧
      ∃ (avg : W →L[ℝ] C₀) (lap : W →L[ℝ] U),
        (∀ a : W, avg a = V⁻¹ • (∫ x : E4, a.val.1 x ∂μ)) ∧
        (∀ a : W, lap a = ∑ i : Fin 4, a.val.2.2 i i) ∧
        let W₀ := LinearMap.ker avg.toLinearMap;
        IsClosed (W₀ : Set W) ∧ CompleteSpace W₀ ∧
        (∀ a : W, a ∈ W₀ ↔ (∫ x : E4, a.val.1 x ∂μ) = 0) ∧
        (p < 4 →
          let eq := ENNReal.ofReal (4 * p / (4 - p));
          let bracket := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear;
          let R := fun (a : Fin 4 → Lp C₀ 4 μ) (w : W) (x : E4) =>
            ∑ i : Fin 4, bracket (a i x) (w.val.2.1 i x);
          ∃ C > (0 : ℝ), ∀ w : W,
            MemLp (fun x : E4 => w.val.1 x) eq μ ∧
            (∀ i : Fin 4, MemLp (fun x : E4 => w.val.2.1 i x) eq μ) ∧
            ((eLpNorm (fun x : E4 => w.val.1 x) eq μ).toReal +
              ∑ i : Fin 4, (eLpNorm (fun x : E4 => w.val.2.1 i x) eq μ).toReal) ≤ C * ‖w‖ ∧
            ∀ a : Fin 4 → Lp C₀ 4 μ,
              MemLp (R a w) ep μ ∧
              (eLpNorm (R a w) ep μ).toReal ≤ C * (∑ i : Fin 4, ‖a i‖) * ‖w‖) := by
  intro E4' B' μ' b' C₀' d' V p hp₂
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    have h : (1 : ℝ) ≤ p := by linarith
    simpa using ENNReal.ofReal_le_ofReal h⟩
  intro ep U A Test' Weak N
  obtain ⟨hV, W, hWset, hWclosed, hWcomp, hWinj, hWnorm, hWsmooth, avg, lap, hAvg, hLap,
    hW0closed, hW0comp, hW0iff⟩ :=
    OriginalAdjointCoulombDomainIsItsActualCompleteWeakJetGraph.same_original_mean_zero_adjoint_W2p_is_the_complete_weak_jet_domain
      p hp₂
  refine ⟨hV, W, hWset, hWclosed, hWcomp, hWinj, hWnorm, hWsmooth, avg, lap, hAvg, hLap, ?_⟩
  intro W₀
  refine ⟨hW0closed, hW0comp, hW0iff, ?_⟩
  intro hp₄ eq bracket R
  obtain ⟨C₁, hC₁_pos, hSob⟩ :=
    original_unit_ball_weak_adjoint_first_jets_have_smooth_density_and_critical_bound
      p hp₂.le hp₄
  obtain ⟨hB_cont, M, hM_nn, hB_bound⟩ := originalModelCommutatorBilinear_cont_and_bound
  exact coulomb_bracket_estimate_of_sobolev p hp₂ hp₄ ep rfl W hWset
    (fun w => (hWnorm w).2) hC₁_pos
    (fun u g h => let r := hSob u g h; ⟨r.1, r.2.1⟩)
    (fun x y => bracket x y) hB_cont M hM_nn hB_bound

end KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct
