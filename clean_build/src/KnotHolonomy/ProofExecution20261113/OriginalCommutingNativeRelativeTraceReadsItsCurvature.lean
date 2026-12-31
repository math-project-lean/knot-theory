import KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate

noncomputable section
open Set Filter Function Module
open scoped Topology ContDiff Matrix.Norms.Elementwise BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open OriginalNativeTwoFrameOverlapHasItsActualRelativeFaceTransfer

namespace KnotHolonomy.ProofExecution20261113.OriginalCommutingNativeRelativeTraceReadsItsCurvature

open private e4 actualRelativePolynomialForm actual_relative_polynomial_form_basis
  actualRankCurvaturePolynomial_compat genuine_alternating_relative_polynomial_reads_all_actual_vectors
  from KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate

private theorem readBasis (R S : Model 4 [⋀^Fin 3]→L[ℝ] ℂ)
    (h : ∀ i j k, R ![e4 i,e4 j,e4 k] = S ![e4 i,e4 j,e4 k]) : R = S := by
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => B)
  intro i
  have hv : (fun k : Fin 3 => B (i k)) = ![e4 (i 0),e4 (i 1),e4 (i 2)] := by
    funext k
    fin_cases k <;> exact EuclideanSpace.basisFun_apply (Fin 4) ℝ _
  change R (fun k => B (i k)) = S (fun k => B (i k))
  rw [hv]
  exact h _ _ _

private def linearRows {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (P : Fin 4 → W) :
    Model 4 →L[ℝ] W :=
  ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (P i)

private theorem linearRows_apply {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (P : Fin 4 → W) (v : Model 4) :
    linearRows P v = ∑ i : Fin 4, v i • P i := by
  simp only [linearRows, sum_apply, ContinuousLinearMap.smulRight_apply]
  rfl

private theorem linearRows_basis {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (P : Fin 4 → W) (i : Fin 4) : linearRows P (e4 i) = P i := by
  simp [linearRows_apply, e4]

private def bilinearRows (Q : Fin 4 → Fin 4 → RankMatrix) :
    Model 4 →L[ℝ] Model 4 →L[ℝ] RankMatrix :=
  linearRows (fun i => linearRows (Q i))

private theorem bilinearRows_apply (Q : Fin 4 → Fin 4 → RankMatrix) (u v : Model 4) :
    bilinearRows Q u v = ∑ i : Fin 4, ∑ j : Fin 4, (u i * v j) • Q i j := by
  simp only [bilinearRows, linearRows_apply, sum_apply, smul_apply, Finset.smul_sum, smul_smul]

private theorem bilinearRows_basis (Q : Fin 4 → Fin 4 → RankMatrix) (i j : Fin 4) :
    bilinearRows Q (e4 i) (e4 j) = Q i j := by
  rw [bilinearRows, linearRows_basis, linearRows_basis]

private theorem curvatureSkew (A : RankForm) (x u v : Model 4) :
    bilinearRows (fun i j => rank_curv A i j x) u v =
      -bilinearRows (fun i j => rank_curv A i j x) v u := by
  rw [bilinearRows_apply, bilinearRows_apply, Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have he : rank_curv A i j x = -rank_curv A j i x := by unfold rank_curv; abel
  rw [he, smul_neg, mul_comm]

private theorem abelianTrace (P : Fin 3 → RankMatrix) (F G : Fin 3 → Fin 3 → RankMatrix)
    (H : RankMatrix) (a : Fin 3 → ℝ) (f : Fin 3 → Fin 3 → ℝ)
    (hP : ∀ i, P i = a i • H)
    (hF : ∀ i j, i < j → F i j = f i j • H)
    (hG : ∀ i j, i < j → G i j = 0)
    (hF20 : F 2 0 = -F 0 2) (hG20 : G 2 0 = -G 0 2) :
    let Q := fun i j => F i j + G i j - (1 / 3 : ℂ) • (P i * P j - P j * P i)
    Matrix.trace (P 0 * Q 1 2 + P 1 * Q 2 0 + P 2 * Q 0 1) =
      (a 0 * f 1 2 - a 1 * f 0 2 + a 2 * f 0 1) • Matrix.trace (H * H) := by
  intro Q
  have hcomm (i j) : P i * P j - P j * P i = 0 := by
    rw [hP i,hP j,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_comm,sub_self]
  simp only [Q,hcomm,smul_zero,sub_zero,hF20,hG20,hF 1 2 (by decide),hF 0 2 (by decide),
    hF 0 1 (by decide),hG 1 2 (by decide),hG 0 2 (by decide),hG 0 1 (by decide),
    neg_zero,add_zero]
  simp only [hP,mul_neg,smul_mul_assoc,mul_smul_comm,Matrix.trace_add,Matrix.trace_neg,
    Matrix.trace_smul,smul_smul,add_smul,sub_eq_add_neg,neg_smul]
  rw [mul_comm (f 1 2),mul_comm (f 0 2),mul_comm (f 0 1)]

private theorem traceReal (z q : ℂ) (c : ℝ) (he : z = c • q) (hq : q.re = -2) :
    z.re = -2 * c := by
  rw [he,Complex.smul_re,smul_eq_mul,hq,mul_comm]

theorem the_commuting_native_relative_trace_reads_its_curvature :
∀ (A B : RankForm) (x : Model 4), (∀ i, DifferentiableAt ℝ (A i) x) →
    (∀ i, DifferentiableAt ℝ (B i) x) →
    let P := fun u : Model 4 => ∑ l : Fin 4, u l • (A l x - B l x)
    let F := fun (C : RankForm) (u v : Model 4) =>
      ∑ l : Fin 4, ∑ m : Fin 4, (u l * v m) • rank_curv C l m x
    ∀ (v : Fin 3 → Model 4) (H : RankMatrix) (a : Fin 3 → ℝ) (f : Fin 3 → Fin 3 → ℝ),
      (∀ i, P (v i) = a i • H) →
      (∀ i j, i < j → F A (v i) (v j) = f i j • H) →
      (∀ i j, i < j → F B (v i) (v j) = 0) →
      nativeTwoFrameRelativeForm A B x v =
        (a 0 * f 1 2 - a 1 * f 0 2 + a 2 * f 0 1) • Matrix.trace (H * H) ∧
      ((Matrix.trace (H * H)).re = -2 →
        (nativeTwoFrameRelativeForm A B x v).re =
          -2 * (a 0 * f 1 2 - a 1 * f 0 2 + a 2 * f 0 1)) := by
  intro A B x hA hB P F v H a f hp hf hg
  let L := linearRows (fun i => A i x - B i x)
  let Q := fun C : RankForm => bilinearRows (fun i j => rank_curv C i j x)
  have hL (i : Fin 4) : L (e4 i) = A i x - B i x := linearRows_basis _ _
  have hQ (C : RankForm) (i j : Fin 4) : Q C (e4 i) (e4 j) = rank_curv C i j x :=
    bilinearRows_basis _ _ _
  have hS (C : RankForm) (i j : Fin 4) : Q C (e4 i) (e4 j) = -Q C (e4 j) (e4 i) :=
    curvatureSkew C x _ _
  have hEq : nativeTwoFrameRelativeForm A B x =
      actualRelativePolynomialForm (fun i => L (e4 i)) (fun i j => Q A (e4 i) (e4 j))
        (fun i j => Q B (e4 i) (e4 j)) (hS A) (hS B) := by
    apply readBasis
    intro i j k
    rw [actual_relative_polynomial_form_basis,actualRankCurvaturePolynomial_compat _ _ _ hA hB]
    simp_rw [hL,hQ]
  have hP (i) : L (v i) = a i • H := (linearRows_apply _ _).trans (hp i)
  have hF (i j) (h : i < j) : Q A (v i) (v j) = f i j • H :=
    (bilinearRows_apply _ _ _).trans (hf i j h)
  have hG (i j) (h : i < j) : Q B (v i) (v j) = 0 :=
    (bilinearRows_apply _ _ _).trans (hg i j h)
  have he : nativeTwoFrameRelativeForm A B x v =
      (a 0 * f 1 2 - a 1 * f 0 2 + a 2 * f 0 1) • Matrix.trace (H * H) := by
    rw [hEq,genuine_alternating_relative_polynomial_reads_all_actual_vectors]
    exact abelianTrace (fun i => L (v i)) (fun i j => Q A (v i) (v j))
      (fun i j => Q B (v i) (v j)) H a f hP hF hG
      (curvatureSkew A x _ _) (curvatureSkew B x _ _)
  exact ⟨he,traceReal _ _ _ he⟩

private theorem checkedExpected :
  ∀ (A B : RankForm) (x : Model 4), (∀ i, DifferentiableAt ℝ (A i) x) →
    (∀ i, DifferentiableAt ℝ (B i) x) →
    let P := fun u : Model 4 => ∑ l : Fin 4, u l • (A l x - B l x)
    let F := fun (C : RankForm) (u v : Model 4) =>
      ∑ l : Fin 4, ∑ m : Fin 4, (u l * v m) • rank_curv C l m x
    ∀ (v : Fin 3 → Model 4) (H : RankMatrix) (a : Fin 3 → ℝ) (f : Fin 3 → Fin 3 → ℝ),
      (∀ i, P (v i) = a i • H) →
      (∀ i j, i < j → F A (v i) (v j) = f i j • H) →
      (∀ i j, i < j → F B (v i) (v j) = 0) →
      nativeTwoFrameRelativeForm A B x v =
        (a 0 * f 1 2 - a 1 * f 0 2 + a 2 * f 0 1) • Matrix.trace (H * H) ∧
      ((Matrix.trace (H * H)).re = -2 →
        (nativeTwoFrameRelativeForm A B x v).re =
          -2 * (a 0 * f 1 2 - a 1 * f 0 2 + a 2 * f 0 1)) := the_commuting_native_relative_trace_reads_its_curvature

end KnotHolonomy.ProofExecution20261113.OriginalCommutingNativeRelativeTraceReadsItsCurvature
