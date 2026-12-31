import KnotHolonomy.ProofExecution20261113.OriginalBallCapHasItsActualNormalizedMetricAtTheBoundary

noncomputable section

open Set Filter Function Matrix
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace Matrix

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapCarriesItsActualCovectorCurl

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E E3 flatBasis)
open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (E4 V boundaryCap extendedStrip)
open OriginalUnitBallHasItsActualInteriorAndCapPartition (Cap)
open OriginalBallCapHasItsActualNormalizedMetricAtTheBoundary
  (normalizeTangent normalizedCollar actualPullbackMetric actualPullbackVolume actualConormalMatrix)

def flatDir (i : Fin 4) : E := flatBasis i

def physicalDir (i : Fin 4) : E4 := S4StereographicMetric.basis i

def jacobian (F : E → E4) (q : E) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun k i => fderiv ℝ F q (flatDir i) k

def pullbackValue (F : E → E4) (a : Fin 4 → E4 → V) (i : Fin 4) (q : E) : V :=
  ∑ k : Fin 4, jacobian F q k i • a k (F q)

def physicalCurl (a : Fin 4 → E4 → V) (k l : Fin 4) (x : E4) : V :=
  fderiv ℝ (a l) x (physicalDir k) - fderiv ℝ (a k) x (physicalDir l)

def ExpectedNormalizedSmoothCovectorCurl : Prop :=
  ∀ (F : E → E4) (U : Set E) (a : Fin 4 → E4 → V), IsOpen U →
    ContDiffOn ℝ ∞ F U → (∀ k, ContDiff ℝ ∞ (a k)) →
    (∀ i, ContDiffOn ℝ ∞ (pullbackValue F a i) U) ∧
    ∀ q ∈ U, ∀ i j : Fin 4,
      fderiv ℝ (pullbackValue F a j) q (flatDir i) -
        fderiv ℝ (pullbackValue F a i) q (flatDir j) =
        ∑ k : Fin 4, ∑ l : Fin 4,
          (jacobian F q k i * jacobian F q l j) • physicalCurl a k l (F q)

def ExpectedSameNormalizedCapHasLiteralNormalZero : Prop :=
  ∀ (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3) (a : Fin 4 → E4 → V),
    (∀ x ∈ Metric.sphere (0 : E4) 1, (∑ k : Fin 4, x k • a k x) = 0) →
    let T := normalizeTangent z A
    let F := normalizedCollar cap z A
    ∀ q ∈ T ⁻¹' extendedStrip, q.1 = 0 →
      F q = boundaryCap cap.1 cap.2 (T q).2 ∧
      fderiv ℝ F q (flatDir 0) = -F q ∧
      F q ∈ Metric.sphere (0 : E4) 1 ∧ pullbackValue F a 0 q = 0

def ExpectedSameJacobianHasItsActualGramDensity : Prop :=
  ∀ (F : E → E4) (q : E),
    let D := jacobian F q
    actualPullbackMetric F q = D.transpose * D ∧
    actualPullbackVolume F q = |D.det| ∧
    ((actualPullbackMetric F q).PosDef → IsUnit D.det)

def ExpectedSameConormalReadIsItsActualPiolaRead : Prop :=
  ∀ (F : E → E4) (q : E) (a : Fin 4 → E4 → V),
    (actualPullbackMetric F q).PosDef →
    let D := jacobian F q
    let ρ := actualPullbackVolume F q
    ∀ i : Fin 4,
      (∑ j : Fin 4, (actualConormalMatrix F q) i j • pullbackValue F a j q) =
        ∑ k : Fin 4, (ρ * (D⁻¹) i k) • a k (F q)

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (atBoundary)
open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (flatCollar)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000

private theorem physical_basis_expansion (x : E4) :
    (∑ k : Fin 4, x k • physicalDir k) = x := by
  simpa only [physicalDir, S4StereographicMetric.basis, ← EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x

private theorem physical_linear_expansion (L : E4 →L[ℝ] V) (x : E4) :
    L x = ∑ k : Fin 4, x k • L (physicalDir k) := by
  calc
    L x = L (∑ k : Fin 4, x k • physicalDir k) := congrArg L (physical_basis_expansion x).symm
    _ = _ := by simp only [map_sum, map_smul]

private def jacobianRead (k i : Fin 4) : (E →L[ℝ] E4) →L[ℝ] ℝ :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) k).comp
    (ContinuousLinearMap.apply ℝ E4 (flatDir i))

private theorem jacobian_smooth {F : E → E4} {U : Set E}
    (hD : ContDiffOn ℝ ∞ (fderiv ℝ F) U) (k i : Fin 4) :
    ContDiffOn ℝ ∞ (fun q => jacobian F q k i) U :=
  (jacobianRead k i).contDiff.comp_contDiffOn hD

private theorem jacobian_second_read {F : E → E4} {q : E}
    (hD : DifferentiableAt ℝ (fderiv ℝ F) q) (k i j : Fin 4) :
    fderiv ℝ (fun x => jacobian F x k j) q (flatDir i) =
      (fderiv ℝ (fderiv ℝ F) q (flatDir i) (flatDir j)) k := by
  change fderiv ℝ (jacobianRead k j ∘ fderiv ℝ F) q (flatDir i) = _
  rw [((jacobianRead k j).hasFDerivAt.comp q hD.hasFDerivAt).fderiv]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pullback_derivative_column (F : E → E4) (a : Fin 4 → E4 → V) (q : E)
    (hF : DifferentiableAt ℝ F q) (ha : ∀ l, DifferentiableAt ℝ (a l) (F q))
    (hD : DifferentiableAt ℝ (fderiv ℝ F) q) (i j : Fin 4) :
    fderiv ℝ (pullbackValue F a j) q (flatDir i) =
      ∑ l : Fin 4, (fderiv ℝ (fun x => jacobian F x l j) q (flatDir i) • a l (F q) +
        jacobian F q l j • fderiv ℝ (a l) (F q) (fderiv ℝ F q (flatDir i))) := by
  let w (l : Fin 4) (x : E) := jacobian F x l j
  have hw (l : Fin 4) : DifferentiableAt ℝ (w l) q :=
    (jacobianRead l j).differentiableAt.comp q hD
  have hc (l : Fin 4) : DifferentiableAt ℝ (a l ∘ F) q := (ha l).comp q hF
  let _ : NormedSpace ℝ V := inferInstance
  have ht (l : Fin 4) : DifferentiableAt ℝ (fun x => w l x • a l (F x)) q :=
    DifferentiableAt.smul (𝕜' := ℝ) (hw l) (hc l)
  change fderiv ℝ (fun x => ∑ l : Fin 4, w l x • a l (F x)) q (flatDir i) = _
  rw [fderiv_fun_sum (fun l _ => ht l), _root_.sum_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  change fderiv ℝ (fun x => w l x • (a l ∘ F) x) q (flatDir i) = _
  rw [fderiv_fun_smul (𝕜' := ℝ) (c := w l) (f := a l ∘ F) (hw l) (hc l),
    fderiv_comp q (ha l) hF]
  exact add_comm _ _

private theorem pullback_first_reads (F : E → E4) (a : Fin 4 → E4 → V)
    (q : E) (i j : Fin 4) :
    (∑ l : Fin 4, jacobian F q l j • fderiv ℝ (a l) (F q) (fderiv ℝ F q (flatDir i))) =
      ∑ k : Fin 4, ∑ l : Fin 4,
        (jacobian F q k i * jacobian F q l j) • fderiv ℝ (a l) (F q) (physicalDir k) := by
  calc
    _ = ∑ l : Fin 4, ∑ k : Fin 4,
        (jacobian F q l j * jacobian F q k i) • fderiv ℝ (a l) (F q) (physicalDir k) := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [physical_linear_expansion (fderiv ℝ (a l) (F q))]
      simp only [Finset.smul_sum, smul_smul, jacobian]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      rw [mul_comm (jacobian F q l j)]

theorem the_same_smooth_covector_curl_transports_by_the_actual_differential :
    ExpectedNormalizedSmoothCovectorCurl := by
  intro F U a hU hF ha
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by simp)
  constructor
  · intro i
    unfold pullbackValue
    exact ContDiffOn.sum fun k _ => (jacobian_smooth hD k i).smul ((ha k).comp_contDiffOn hF)
  · intro q hq i j
    have hFAt := hF.contDiffAt (hU.mem_nhds hq)
    have hDAt := (hD.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
    have hSymm : IsSymmSndFDerivAt ℝ F q := hFAt.isSymmSndFDerivAt (by simp)
    have hMixed (l : Fin 4) :
        fderiv ℝ (fun x => jacobian F x l j) q (flatDir i) =
          fderiv ℝ (fun x => jacobian F x l i) q (flatDir j) := by
      rw [jacobian_second_read hDAt, jacobian_second_read hDAt]
      exact congrArg (fun v : E4 => v l) (hSymm (flatDir i) (flatDir j))
    let Q (s t : Fin 4) : V :=
      ∑ l : Fin 4, fderiv ℝ (fun x => jacobian F x l t) q (flatDir s) • a l (F q)
    let B (s t : Fin 4) : V := ∑ k : Fin 4, ∑ l : Fin 4,
      (jacobian F q k s * jacobian F q l t) • fderiv ℝ (a l) (F q) (physicalDir k)
    have hFormula (s t : Fin 4) : fderiv ℝ (pullbackValue F a t) q (flatDir s) = Q s t + B s t := by
      rw [pullback_derivative_column F a q (hFAt.differentiableAt (by simp))
        (fun l => (ha l).differentiable (by simp) (F q)) hDAt s t, Finset.sum_add_distrib,
        pullback_first_reads F a q s t]
    have hQ : Q i j = Q j i :=
      Finset.sum_congr rfl (fun l _ => congrArg (fun c : ℝ => c • a l (F q)) (hMixed l))
    have hSwap : B j i = ∑ k : Fin 4, ∑ l : Fin 4,
        (jacobian F q k i * jacobian F q l j) • fderiv ℝ (a k) (F q) (physicalDir l) := by
      unfold B
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      rw [mul_comm (jacobian F q l j)]
    calc
      _ = B i j - B j i := by
        rw [hFormula i j, hFormula j i, hQ]
        abel
      _ = _ := by
        rw [hSwap]
        simp only [B, physicalCurl, smul_sub, Finset.sum_sub_distrib]

open private normalized_derivative tangentEquiv tangentEquiv_apply collar_normal_column
  flatCollar_at_boundary boundary_norm from
  KnotHolonomy.ProofExecution20261113.OriginalBallCapHasItsActualNormalizedMetricAtTheBoundary

theorem the_same_normalized_cap_preserves_the_literal_zero_normal :
    ExpectedSameNormalizedCapHasLiteralNormalZero := by
  intro cap z A a ha
  dsimp only
  intro q hq hq₀
  let T := normalizeTangent z A
  let F := normalizedCollar cap z A
  have hT : T q = atBoundary (T q).2 := Prod.ext hq₀ rfl
  have hD : ‖(T q).2‖ ^ 2 < (15 / 16 : ℝ) := hq.2
  have hValue : F q = boundaryCap cap.1 cap.2 (T q).2 :=
    (congrArg (flatCollar cap.1 cap.2) hT).trans (flatCollar_at_boundary cap (T q).2)
  have hCol : tangentEquiv A (flatDir 0) = flatBasis 0 := by
    rw [flatDir, tangentEquiv_apply]
    change ((1 : ℝ), A 0) = (1, 0)
    rw [map_zero]
  have hNormal : fderiv ℝ F q (flatDir 0) = -F q := by
    calc
      _ = fderiv ℝ (flatCollar cap.1 cap.2) (T q) (flatBasis 0) := by
        unfold F
        rw [normalized_derivative cap z A hq, ContinuousLinearMap.comp_apply]
        exact congrArg (fderiv ℝ (flatCollar cap.1 cap.2) (T q)) hCol
      _ = fderiv ℝ (flatCollar cap.1 cap.2) (atBoundary (T q).2) (flatBasis 0) :=
        congrArg (fun y => fderiv ℝ (flatCollar cap.1 cap.2) y (flatBasis 0)) hT
      _ = -boundaryCap cap.1 cap.2 (T q).2 := collar_normal_column cap hD
      _ = -F q := congrArg Neg.neg hValue.symm
  have hSphere : F q ∈ Metric.sphere (0 : E4) 1 := by
    rw [hValue, Metric.mem_sphere, dist_zero_right]
    exact boundary_norm cap hD
  refine ⟨hValue, hNormal, hSphere, ?_⟩
  change (∑ k : Fin 4, fderiv ℝ F q (flatDir 0) k • a k (F q)) = 0
  simp only [hNormal, PiLp.neg_apply, neg_smul]
  rw [Finset.sum_neg_distrib, ha _ hSphere, neg_zero]

private theorem metric_gram (F : E → E4) (q : E) :
    actualPullbackMetric F q = (jacobian F q).transpose * jacobian F q := by
  ext i j
  simp only [actualPullbackMetric, Matrix.mul_apply, Matrix.transpose_apply, jacobian, flatDir,
    PiLp.inner_apply, RCLike.inner_apply', RCLike.conj_to_real]

private theorem metric_det (F : E → E4) (q : E) :
    (actualPullbackMetric F q).det = (jacobian F q).det ^ 2 := by
  rw [metric_gram, Matrix.det_mul, Matrix.det_transpose, pow_two]

theorem the_same_coordinate_jacobian_gives_the_actual_gram_and_density :
    ExpectedSameJacobianHasItsActualGramDensity := by
  intro F q
  dsimp only
  refine ⟨metric_gram F q, ?_, ?_⟩
  · unfold actualPullbackVolume
    rw [metric_det, Real.sqrt_sq_eq_abs]
  · intro hPos
    apply isUnit_iff_ne_zero.mpr
    intro hdet
    have h := hPos.det_pos
    rw [metric_det, hdet] at h
    norm_num at h

private theorem actual_piola_matrix (F : E → E4) (q : E)
    (hPos : (actualPullbackMetric F q).PosDef) :
    actualConormalMatrix F q * (jacobian F q).transpose =
      actualPullbackVolume F q • (jacobian F q)⁻¹ := by
  have hUnit := ((the_same_coordinate_jacobian_gives_the_actual_gram_and_density F q).2.2) hPos
  have hTransUnit : IsUnit (jacobian F q).transpose.det := by rwa [Matrix.det_transpose]
  unfold actualConormalMatrix
  rw [smul_mul_assoc, metric_gram, Matrix.mul_inv_rev, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hTransUnit, Matrix.mul_one]

theorem the_same_conormal_flux_is_the_actual_piola_read :
    ExpectedSameConormalReadIsItsActualPiolaRead := by
  intro F q a hPos
  dsimp only
  intro i
  let G := actualConormalMatrix F q
  let D := jacobian F q
  change (∑ j : Fin 4, G i j • pullbackValue F a j q) =
    ∑ k : Fin 4, (actualPullbackVolume F q * (D⁻¹) i k) • a k (F q)
  calc
    _ = ∑ j : Fin 4, ∑ k : Fin 4, (G i j * D k j) • a k (F q) := by
      simp only [pullbackValue, Finset.smul_sum, smul_smul, D]
    _ = ∑ k : Fin 4, (G * D.transpose) i k • a k (F q) := by
      rw [Finset.sum_comm]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_smul]
    _ = _ := by
      rw [show G * D.transpose = actualPullbackVolume F q • D⁻¹ from actual_piola_matrix F q hPos]
      simp only [Matrix.smul_apply, smul_eq_mul]

#print axioms the_same_smooth_covector_curl_transports_by_the_actual_differential
#print axioms the_same_normalized_cap_preserves_the_literal_zero_normal
#print axioms the_same_coordinate_jacobian_gives_the_actual_gram_and_density
#print axioms the_same_conormal_flux_is_the_actual_piola_read

end KnotHolonomy.ProofExecution20261113.OriginalNormalizedBallCapCarriesItsActualCovectorCurl
