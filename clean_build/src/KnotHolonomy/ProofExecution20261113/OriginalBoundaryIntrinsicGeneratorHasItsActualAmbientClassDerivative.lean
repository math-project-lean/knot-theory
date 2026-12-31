import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualFiniteClassVariation
import KnotHolonomy.ProofExecution20261113.OriginalIntrinsicClassFunctionsHaveTheirActualAmbientRealization

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative

private theorem actual_su2_norm_le_one (u : SU2) : ‖(u : Matrix2)‖ ≤ 1 := by
  apply (Matrix.norm_le_iff zero_le_one).2
  intro i j
  let M : Matrix2 := u
  have hUnit : M * star M = 1 :=
    Matrix.mem_unitaryGroup_iff.mp ((Matrix.mem_specialUnitaryGroup_iff.mp u.property).1)
  have hDiagonal := congrArg (fun T : Matrix2 => (T i i).re) hUnit
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Fin.sum_univ_two,
    Complex.add_re, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.one_re] at hDiagonal
  have hRow : ‖M i 0‖ ^ 2 + ‖M i 1‖ ^ 2 = 1 := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [hDiagonal]
  change ‖M i j‖ ≤ 1
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  fin_cases j
  · change ‖M i (0 : Fin 2)‖ ^ 2 ≤ (1 : ℝ) ^ 2
    nlinarith only [hRow, sq_nonneg ‖M i 1‖]
  · change ‖M i (1 : Fin 2)‖ ^ 2 ≤ (1 : ℝ) ^ 2
    nlinarith only [hRow, sq_nonneg ‖M i 0‖]

private theorem actual_ambient_derivative_bound {r : ℕ} (F : AmbientClassFunction r) :
    ∃ L : ℝ, 0 < L ∧ ∀ U : Fin r → SU2,
      ‖fderiv ℝ F.scalar (fun i => (U i : Matrix2))‖ ≤ L := by
  have hContinuous : Continuous (fun M : Fin r → Matrix2 => ‖fderiv ℝ F.scalar M‖) :=
    (F.smooth.continuous_fderiv (by simp)).norm
  let C := Metric.closedBall (0 : Fin r → Matrix2) 1
  have hC : IsCompact C := isCompact_closedBall _ _
  have hNonempty : C.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨M, _, hMax⟩ := hC.exists_isMaxOn hNonempty hContinuous.continuousOn
  refine ⟨‖fderiv ℝ F.scalar M‖ + 1, by positivity, ?_⟩
  intro U
  have hU : (fun i => (U i : Matrix2)) ∈ C := by
    change dist (fun i => (U i : Matrix2)) 0 ≤ 1
    rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => actual_su2_norm_le_one (U i)
  exact (hMax hU).trans (le_add_of_nonneg_right zero_le_one)

theorem the_same_original_boundary_intrinsic_generator_has_its_actual_ambient_class_derivative :
∀ (K : Representative) (P : IntrinsicGenerator K),
  ∃ (F : AmbientClassFunction P.arity) (L : ℝ), 0 < L ∧
    (∀ U : Fin P.arity → SU2, F.scalar (fun i => (U i : Matrix2)) = P.class_function.scalar U) ∧
    (∀ U : Fin P.arity → SU2, ‖fderiv ℝ F.scalar (fun i => (U i : Matrix2))‖ ≤ L) ∧
    ∀ (m : ℕ)
        (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
        (z : ℂ) (hz : ‖z‖ ≤ 1),
      let U := fun c : Fin m → ℝ => intrinsicHolonomyTuple P (affineConnection A V c) z hz
      let value := fun c : Fin m → ℝ => P.class_function.scalar (U c)
      let row := fun c : Fin m → ℝ => intrinsicIntegrand P (affineConnection A V c) z
      let B := fun c (i : Fin P.arity) =>
        matrixMultiplicationPath (curveCoefficientPath (𝓡 3) (affineConnection A V c).1
          (affineConnection A V c).2.2 (P.tori.curve i z) (P.tori.curve_smooth i z hz))
      let E := fun (i : Fin P.arity) =>
        matrixMultiplicationPathCLM.comp
          (finitePathCombinationCLM (fun j : Fin m =>
            curveCoefficientPath (𝓡 3) (V j).1 (V j).2.2 (P.tori.curve i z)
              (P.tori.curve_smooth i z hz)))
      ContDiff ℝ ∞ (fun c => fun i : Fin P.arity => (U c i : Matrix2)) ∧
      ContDiff ℝ ∞ value ∧ ContDiff ℝ ∞ row ∧
      (∀ c, row c = P.disk_density.density z * value c) ∧
      (∀ c, HasFDerivAt row (P.disk_density.density z • fderiv ℝ value c) c) ∧
      ∀ c : Fin m → ℝ, ∃ (n : ℕ) (h : ℝ), 0 < h ∧ (n : ℝ) * h = 1 ∧
        (∀ i : Fin P.arity, |h| * ‖B c i‖ < 1) ∧
        ∃ D : (Fin m → ℝ) →L[ℝ] (Fin P.arity → Matrix2),
          HasFDerivAt (fun u => fun i : Fin P.arity => (U u i : Matrix2)) D c ∧
          (∀ v i, D v i = (subdivisionEndpointDerivative h (B c i) n) (E i v)) ∧
          D = fderiv ℝ (fun u => fun i : Fin P.arity => (U u i : Matrix2)) c ∧
          let DF := fderiv ℝ F.scalar (fun i => (U c i : Matrix2))
          HasFDerivAt value (DF.comp D) c ∧
          HasFDerivAt row (P.disk_density.density z • DF.comp D) c ∧
          fderiv ℝ value c = DF.comp D ∧
          fderiv ℝ row c = P.disk_density.density z • DF.comp D ∧
          ∀ v : Fin m → ℝ,
            |(fderiv ℝ row c) v| ≤ |P.disk_density.density z| * L * ‖D v‖ := by
  intro K P
  obtain ⟨F, hAgreement, _⟩ :=
    (OriginalIntrinsicClassFunctionsHaveTheirActualAmbientRealization.the_same_original_intrinsic_class_functions_have_their_actual_ambient_realization
      P.arity P.class_function.scalar).mp ⟨P.class_function.smooth, P.class_function.invariant⟩
  obtain ⟨L, hL, hBound⟩ := actual_ambient_derivative_bound F
  refine ⟨F, L, hL, hAgreement, hBound, ?_⟩
  intro m A V z hz
  dsimp only
  have hVariation :=
    OriginalBoundaryIntrinsicGeneratorHasItsActualFiniteClassVariation.the_same_original_boundary_intrinsic_generator_has_its_actual_finite_class_variation
      K P m A V z hz
  refine ⟨hVariation.1, hVariation.2.1, hVariation.2.2.1, hVariation.2.2.2.1,
    hVariation.2.2.2.2.1, ?_⟩
  intro c
  obtain ⟨n, h, hPositive, hSubdivision, hPath, D, hD, hDformula, hDexact⟩ :=
    hVariation.2.2.2.2.2 c
  let U := fun a : Fin m → ℝ => intrinsicHolonomyTuple P (affineConnection A V a) z hz
  let M := fun a : Fin m → ℝ => fun i => (U a i : Matrix2)
  let value := fun a : Fin m → ℝ => P.class_function.scalar (U a)
  let row := fun a : Fin m → ℝ => intrinsicIntegrand P (affineConnection A V a) z
  let DF := fderiv ℝ F.scalar (M c)
  let density := P.disk_density.density z
  have hValueEq : F.scalar ∘ M = value := funext fun a => hAgreement (U a)
  have hDF : HasFDerivAt F.scalar DF (M c) :=
    (F.smooth.differentiable (by simp) (M c)).hasFDerivAt
  have hValue : HasFDerivAt value (DF.comp D) c := by
    rw [← hValueEq]
    exact hDF.comp c hD
  have hRow := hVariation.2.2.2.2.1 c
  change HasFDerivAt row (density • fderiv ℝ value c) c at hRow
  rw [hValue.fderiv] at hRow
  refine ⟨n, h, hPositive, hSubdivision, hPath, D, hD, hDformula, hDexact,
    hValue, hRow, hValue.fderiv, hRow.fderiv, ?_⟩
  intro v
  change |(fderiv ℝ row c) v| ≤ |density| * L * ‖D v‖
  calc
    |(fderiv ℝ row c) v| = |density| * ‖DF (D v)‖ := by
      rw [hRow.fderiv, smul_apply, ContinuousLinearMap.comp_apply]
      simp only [smul_eq_mul, abs_mul, Real.norm_eq_abs]
    _ ≤ |density| * (‖DF‖ * ‖D v‖) :=
      mul_le_mul_of_nonneg_left (DF.le_opNorm (D v)) (abs_nonneg _)
    _ ≤ |density| * (L * ‖D v‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hBound (U c)) (norm_nonneg _))
        (abs_nonneg _)
    _ = |density| * L * ‖D v‖ := (mul_assoc _ _ _).symm

#print axioms the_same_original_boundary_intrinsic_generator_has_its_actual_ambient_class_derivative

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
