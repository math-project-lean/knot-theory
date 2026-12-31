import KnotHolonomy.FullContracts20261013.FloerPerturbations
import KnotHolonomy.Dots.Development.HolonomyPerturbation.AffineTraceObservables
import KnotHolonomy.Dots.Development.HolonomyPerturbation.SmoothVariation
noncomputable section
open Set Filter Function Bundle Manifold MeasureTheory KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.Dots.Development.FlatCorrespondence KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013.FloerPerturbations
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualFiniteClassVariation

private theorem uniform_subdivision {r : ℕ} (B : Fin r → MatrixCoefficientPath) :
    ∃ (n : ℕ) (h : ℝ), 0 < h ∧ (n : ℝ) * h = 1 ∧ ∀ i, |h| * ‖B i‖ < 1 := by
  let M : ℝ := Finset.sum Finset.univ (fun i : Fin r => ‖B i‖)
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i _ => norm_nonneg (B i))
  have hle (i : Fin r) : ‖B i‖ ≤ M :=
    Finset.single_le_sum (f := fun j : Fin r => ‖B j‖)
      (fun j _ => norm_nonneg (B j)) (Finset.mem_univ i)
  obtain ⟨n, hn⟩ := exists_nat_gt (M + 1)
  have hn_pos : (0 : ℝ) < n := by linarith
  have hh : 0 < (1 : ℝ) / n := one_div_pos.mpr hn_pos
  refine ⟨n, 1 / n, hh, ?_, ?_⟩
  · field_simp
  · intro i
    rw [abs_of_pos hh, one_div, ← div_eq_inv_mul]
    refine (div_lt_one hn_pos).2 ((hle i).trans_lt ?_)
    linarith

private theorem intrinsic_tuple_smooth (K : Representative) (P : IntrinsicGenerator K) {m : ℕ}
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ContDiff ℝ ∞ (fun c : Fin m → ℝ => fun i : Fin P.arity =>
      (intrinsicHolonomyTuple P (affineConnection A V c) z hz i : Matrix2)) := by
  apply contDiff_pi.2
  intro i
  let γ := P.tori.curve i z
  let hγ := P.tori.curve_smooth i z hz
  let coef : (Fin m → ℝ) → MatrixTimePath := fun c =>
    curveCoefficientPath (𝓡 3) (affineConnection A V c).1 (affineConnection A V c).2.2 γ hγ
  have hAffine : coef = fun c => curveCoefficientPath (𝓡 3) A.1 A.2.2 γ hγ +
      finitePathCombinationCLM (fun j : Fin m => curveCoefficientPath (𝓡 3) (V j).1
        (V j).2.2 γ hγ) c :=
    funext fun c => curveCoefficientPath_affine (𝓡 3) A.1 (fun j => (V j).1)
      A.2.2 (fun j => (V j).2.2) γ hγ c
  have hCoef : ContDiff ℝ ∞ coef := by
    rw [hAffine]
    exact contDiff_const.add (ContinuousLinearMap.contDiff _)
  apply contDiff_iff_contDiffAt.2
  intro c
  exact nonflatMatrixHolonomy_contDiffAt coef
    (fun u t => (affineConnection A V u).2.1 (γ t)
      (KnotHolonomy.Dots.Development.GaugeGeometry.realCurveTangent (𝓡 3) γ t)) hCoef.contDiffAt

theorem the_same_original_boundary_intrinsic_generator_has_its_actual_finite_class_variation :
  ∀ (K : Representative) (P : IntrinsicGenerator K) (m : ℕ)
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
        D = fderiv ℝ (fun u => fun i : Fin P.arity => (U u i : Matrix2)) c := by
  intro K P m A V z hz
  let U := fun c : Fin m → ℝ => intrinsicHolonomyTuple P (affineConnection A V c) z hz
  have hU : ContDiff ℝ ∞ (fun c => fun i : Fin P.arity => (U c i : Matrix2)) :=
    intrinsic_tuple_smooth K P A V z hz
  have hValue : ContDiff ℝ ∞ (fun c => P.class_function.scalar (U c)) :=
    P.class_function.smooth m U hU
  have hRow : (fun c : Fin m → ℝ => intrinsicIntegrand P (affineConnection A V c) z) =
      fun c => P.disk_density.density z * P.class_function.scalar (U c) :=
    funext fun c => dite_eq_left hz
  have hRowSmooth : ContDiff ℝ ∞
      (fun c : Fin m → ℝ => intrinsicIntegrand P (affineConnection A V c) z) := by
    rw [hRow]
    exact contDiff_const.mul hValue
  refine ⟨hU, hValue, hRowSmooth, congrFun hRow, ?_, ?_⟩
  · intro c
    rw [hRow]
    exact ((hValue.differentiable (by simp) c).hasFDerivAt.const_smul
      (P.disk_density.density z))
  · intro c
    let B (i : Fin P.arity) :=
      matrixMultiplicationPath (curveCoefficientPath (𝓡 3) (affineConnection A V c).1
        (affineConnection A V c).2.2 (P.tori.curve i z) (P.tori.curve_smooth i z hz))
    let E (i : Fin P.arity) := matrixMultiplicationPathCLM.comp
      (finitePathCombinationCLM (fun j : Fin m =>
        curveCoefficientPath (𝓡 3) (V j).1 (V j).2.2 (P.tori.curve i z)
          (P.tori.curve_smooth i z hz)))
    obtain ⟨n, h, hh, hend, hsmall⟩ := uniform_subdivision B
    refine ⟨n, h, hh, hend, hsmall, ?_⟩
    let d (i : Fin P.arity) := (subdivisionEndpointDerivative h (B i) n).comp (E i)
    have hd (i : Fin P.arity) :
        HasFDerivAt (fun u => (U u i : Matrix2)) (d i) c :=
      curveHolonomy_affine_hasFDerivAt (𝓡 3) A.1 (fun j => (V j).1) A.2.1
        (fun j => (V j).2.1) A.2.2 (fun j => (V j).2.2) (P.tori.curve i z)
        (P.tori.curve_smooth i z hz) c hh (hsmall i) n hend
    have hD : HasFDerivAt (fun u => fun i : Fin P.arity => (U u i : Matrix2))
        (ContinuousLinearMap.pi d) c := hasFDerivAt_pi.2 hd
    exact ⟨ContinuousLinearMap.pi d, hD, fun v i => rfl, hD.fderiv.symm⟩

#print axioms the_same_original_boundary_intrinsic_generator_has_its_actual_finite_class_variation

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualFiniteClassVariation
