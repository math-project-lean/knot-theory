import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature
import KnotHolonomy.Dots.Development.ManifoldConnections.Pullback

noncomputable section
open Set Matrix
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalInfinityPullbackKeepsItsActualClassicalCurvature

open RoundS4CyclicGeometry (E4)
open S4StereographicTransitionPositive (transition jacobian)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)

def ExpectedActualInfinityPullbackKeepsItsSameClassicalCurvature : Prop :=
  ∀ (U W : Set E4) (A : Fin 4 → E4 → Matrix2),
    let C := fun i x => ∑ a : Fin 4, jacobian x a i • A a (transition x)
    let F := nativeMatrixCurvature A (fun j i => derivativeRow (A i) j)
    let G := nativeMatrixCurvature C (fun j i => derivativeRow (C i) j)
    IsOpen U → IsOpen W → W ⊆ {x : E4 | x ≠ 0} → MapsTo transition W U →
    ContDiffOn ℝ ∞ transition {x : E4 | x ≠ 0} →
    (∀ a, ContDiffOn ℝ ∞ (A a) U) →
    (∀ i, ContDiffOn ℝ ∞ (C i) W) ∧
    ∀ x ∈ W, ∀ i j, G i j x =
      ∑ a : Fin 4, ∑ b : Fin 4, (jacobian x a i * jacobian x b j) • F a b (transition x)


open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry

private abbrev nativeSmoothOn (f : E4 → Matrix2) (W : Set E4) : Prop :=
  ContDiffOn ℝ ∞ f W

private abbrev nativeDerivativeRow := @derivativeRow Matrix2 _ _

-- The native derivatives use the matrix operator norm. The pullback API uses the
-- elementwise norm on the same matrix values, so compare both through their entries.
private def entriesOfOperator : Matrix2 →L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
  { toLinearMap := ⟨⟨fun M i j => M i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    cont := continuous_id }

private def operatorOfEntries : (Fin 2 → Fin 2 → ℂ) →L[ℝ] Matrix2 :=
  { toLinearMap := ⟨⟨Matrix.of, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    cont := continuous_id }


private theorem native_smooth_entries {f : E4 → Matrix2} {W : Set E4}
    (hf : nativeSmoothOn f W) : ContDiffOn ℝ ∞ (fun x i j => f x i j) W :=
  entriesOfOperator.contDiff.comp_contDiffOn hf

private theorem native_smooth_of_entries {f : E4 → Matrix2} {W : Set E4}
    (hf : ContDiffOn ℝ ∞ (fun x i j => f x i j) W) : nativeSmoothOn f W :=
  operatorOfEntries.contDiff.comp_contDiffOn hf

private theorem native_derivative_entries {f : E4 → Matrix2} {W : Set E4}
    (hW : IsOpen W) (hf : nativeSmoothOn f W) {x : E4} (hx : x ∈ W) (j : Fin 4) :
    fderiv ℝ (fun y a b => f y a b) x (S4StereographicMetric.basis j) =
      fun a b => nativeDerivativeRow f j x a b := by
  have h := ((hf.differentiableOn (by simp)) x hx).differentiableAt (hW.mem_nhds hx)
  have hentries := entriesOfOperator.hasFDerivAt.comp x h.hasFDerivAt
  exact congrArg (fun d : E4 →L[ℝ] (Fin 2 → Fin 2 → ℂ) =>
    d (S4StereographicMetric.basis j)) hentries.fderiv

section
open scoped Matrix.Norms.Elementwise
open Filter _root_.Topology
open KnotHolonomy.Dots.Development.BoundaryTransport

private def elementwiseOfEntries : (Fin 2 → Fin 2 → ℂ) →L[ℝ] Matrix2 :=
  { toLinearMap := ⟨⟨Matrix.of, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    cont := continuous_id }

private def entriesOfElementwise : Matrix2 →L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
  { toLinearMap := ⟨⟨fun M i j => M i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    cont := continuous_id }

private theorem smoothToElementwise {f : E4 → Matrix2} {W : Set E4}
    (hf : nativeSmoothOn f W) : ContDiffOn ℝ ∞ f W :=
  elementwiseOfEntries.contDiff.comp_contDiffOn (native_smooth_entries hf)

private theorem smoothToOperator {f : E4 → Matrix2} {W : Set E4}
    (hf : ContDiffOn ℝ ∞ f W) : nativeSmoothOn f W :=
  native_smooth_of_entries (entriesOfElementwise.contDiff.comp_contDiffOn hf)

private theorem elementwise_derivative_eq_native {f : E4 → Matrix2} {W : Set E4}
    (hW : IsOpen W) (hf : nativeSmoothOn f W) {x : E4} (hx : x ∈ W) (j : Fin 4) :
    fderiv ℝ f x (S4StereographicMetric.basis j) = nativeDerivativeRow f j x := by
  have h := (((smoothToElementwise hf).differentiableOn (by simp)) x hx).differentiableAt
    (hW.mem_nhds hx)
  have hentries := entriesOfElementwise.hasFDerivAt.comp x h.hasFDerivAt
  have hrows := congrArg (fun d : E4 →L[ℝ] (Fin 2 → Fin 2 → ℂ) =>
    d (S4StereographicMetric.basis j)) hentries.fderiv
  exact Matrix.ext fun a b =>
    congrFun (congrFun (hrows.symm.trans (native_derivative_entries hW hf hx j)) a) b

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

private def coordinateForm (A : Fin 4 → E4 → Matrix2) (x : E4) : E4 →L[ℝ] Matrix2 :=
  ∑ i : Fin 4, (EuclideanSpace.proj i).smulRight (A i x)

private theorem coordinateForm_apply (A : Fin 4 → E4 → Matrix2) (x v : E4) :
    coordinateForm A x v = ∑ i : Fin 4, v i • A i x := by
  simp only [coordinateForm, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
  rfl

private theorem coordinateForm_basis (A : Fin 4 → E4 → Matrix2) (x : E4) (i : Fin 4) :
    coordinateForm A x (S4StereographicMetric.basis i) = A i x := by
  rw [coordinateForm_apply]
  classical
  simp [S4StereographicMetric.basis]

private theorem coordinateForm_smooth {A : Fin 4 → E4 → Matrix2} {W : Set E4}
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) W) : ContDiffOn ℝ ∞ (coordinateForm A) W := by
  unfold coordinateForm
  exact ContDiffOn.sum fun i _ => contDiffOn_const.smulRight (hA i)

private theorem curvature_basis_eq_native {D : E4 → E4 →L[ℝ] Matrix2}
    {A : Fin 4 → E4 → Matrix2} {W : Set E4} (hW : IsOpen W)
    (hD : ContDiffOn ℝ ∞ D W) (hA : ∀ i, nativeSmoothOn (A i) W)
    (hread : ∀ i, EqOn (fun y => D y (S4StereographicMetric.basis i)) (A i) W)
    {x : E4} (hx : x ∈ W) (i j : Fin 4) :
    matrixFormCurvature D x (S4StereographicMetric.basis i) (S4StereographicMetric.basis j) =
      nativeMatrixCurvature A (fun j i => nativeDerivativeRow (A i) j) i j x := by
  have hdiff := ((hD.differentiableOn (by simp)) x hx).differentiableAt (hW.mem_nhds hx)
  have hderiv (k l : Fin 4) :
      (fderiv ℝ D x (S4StereographicMetric.basis k)) (S4StereographicMetric.basis l) =
        nativeDerivativeRow (A l) k x := by
    rw [← form_coefficient_fderiv_apply D hdiff]
    have heq : (fun y => D y (S4StereographicMetric.basis l)) =ᶠ[𝓝 x] A l :=
      mem_of_superset (hW.mem_nhds hx) (hread l)
    rw [heq.fderiv_eq]
    exact elementwise_derivative_eq_native hW (hA l) hx k
  simp only [matrixFormCurvature, nativeMatrixCurvature, hderiv, hread _ hx]

-- Read the existing curvature in both tangent directions using real bilinearity.
private def curvatureBilinear (D : E4 → E4 →L[ℝ] Matrix2) (x : E4) :
    E4 →ₗ[ℝ] E4 →ₗ[ℝ] Matrix2 :=
  LinearMap.mk₂ ℝ (matrixFormCurvature D x)
    (by
      intro u v w
      simp only [matrixFormCurvature, map_add, _root_.add_apply, add_mul, mul_add]
      abel)
    (by
      intro r u w
      simp only [matrixFormCurvature, map_smul, _root_.smul_apply, smul_mul_assoc,
        mul_smul_comm, smul_sub, smul_add])
    (by
      intro w u v
      simp only [matrixFormCurvature, map_add, _root_.add_apply, add_mul, mul_add]
      abel)
    (by
      intro r w u
      simp only [matrixFormCurvature, map_smul, _root_.smul_apply, smul_mul_assoc,
        mul_smul_comm, smul_sub, smul_add])

private theorem basis_expansion (v : E4) :
    ∑ i : Fin 4, v i • S4StereographicMetric.basis i = v := by
  simpa only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, S4StereographicMetric.basis] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr v

private theorem curvature_coordinates (D : E4 → E4 →L[ℝ] Matrix2) (x u w : E4) :
    matrixFormCurvature D x u w =
      ∑ a : Fin 4, ∑ b : Fin 4, (u a * w b) •
        matrixFormCurvature D x (S4StereographicMetric.basis a) (S4StereographicMetric.basis b) := by
  let B := curvatureBilinear D x
  change B u w = ∑ a : Fin 4, ∑ b : Fin 4, (u a * w b) •
    B (S4StereographicMetric.basis a) (S4StereographicMetric.basis b)
  conv_lhs =>
    rw [← basis_expansion u, ← basis_expansion w]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem the_actual_infinity_pullback_keeps_its_same_classical_curvature :
    ExpectedActualInfinityPullbackKeepsItsSameClassicalCurvature := by
  intro U W A C F G hU hW hNonzero hMap hTransition hA
  let D := coordinateForm A
  let P := pullbackForm transition D
  have hD : ContDiffOn ℝ ∞ D U := coordinateForm_smooth (fun a => smoothToElementwise (hA a))
  have hTransitionW := hTransition.mono hNonzero
  have hP : ContDiffOn ℝ ∞ P W :=
    (hD.comp hTransitionW hMap).clm_comp (hTransitionW.fderiv_of_isOpen hW (by simp))
  have hColumn (x : E4) (hx : x ∈ W) (a i : Fin 4) :
      (fderiv ℝ transition x) (S4StereographicMetric.basis i) a = jacobian x a i :=
    ((S4StereographicTransitionPositive.transition_derivative_positive x (hNonzero hx)).2.2.1 a i).symm
  have hReadP (i : Fin 4) : EqOn (fun x => P x (S4StereographicMetric.basis i)) (C i) W := by
    intro x hx
    change pullbackForm transition D x (S4StereographicMetric.basis i) = _
    simp only [pullbackForm_apply, D, coordinateForm_apply, hColumn x hx, C]
  have hC (i : Fin 4) : nativeSmoothOn (C i) W :=
    smoothToOperator ((hP.clm_apply contDiffOn_const).congr (fun x hx => (hReadP i hx).symm))
  have hReadD (i : Fin 4) : EqOn (fun x => D x (S4StereographicMetric.basis i)) (A i) U :=
    fun x _ => coordinateForm_basis A x i
  refine ⟨hC, ?_⟩
  intro x hx i j
  rw [show G i j x = matrixFormCurvature P x (S4StereographicMetric.basis i)
      (S4StereographicMetric.basis j) from (curvature_basis_eq_native hW hP hC hReadP hx i j).symm]
  rw [show matrixFormCurvature P x (S4StereographicMetric.basis i) (S4StereographicMetric.basis j) =
      matrixFormCurvature D (transition x) (fderiv ℝ transition x (S4StereographicMetric.basis i))
        (fderiv ℝ transition x (S4StereographicMetric.basis j)) from
    matrixFormCurvature_pullback_on_open transition D hW hU hMap (hD.differentiableOn (by simp))
      (hTransitionW.of_le (by norm_num)) hx (S4StereographicMetric.basis i)
      (S4StereographicMetric.basis j)]
  rw [curvature_coordinates]
  simp only [F, hColumn x hx,
    curvature_basis_eq_native hU hD hA hReadD (hMap hx)]

end

end KnotHolonomy.ProofExecution20261113.OriginalInfinityPullbackKeepsItsActualClassicalCurvature
