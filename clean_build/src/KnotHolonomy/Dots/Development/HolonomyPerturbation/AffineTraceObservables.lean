import KnotHolonomy.Dots.Development.HolonomyPerturbation.AffineCurveVariation

/-!
# Explicit actual affine holonomy/trace derivatives and class observables

Every coefficient derivative below is the already proved literal finite affine
map. Smooth scalar class functions may be composed with genuine trace values.
No density, transversality or actual critical-set assertion is made.
-/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter unitInterval Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] {m : ℕ}
  (A : TangentMatrixForm J (M := M)) (V : Fin m → TangentMatrixForm J (M := M))
  (hsu : ∀ p u, A p u ∈ su2) (hVsu : ∀ i p u, V i p u ∈ su2)
  (hA : ContMDiff J.tangent 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle J M => A z.proj z.2))
  (hV : ∀ i, ContMDiff J.tangent 𝓘(ℝ, Matrix2) ∞ (fun z : TangentBundle J M => V i z.proj z.2))
  (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ)

/-- Genuine derivative in the original multiplication-operator coefficient
Banach space, explicitly derived from actual affine tangent forms. -/
theorem curveOperatorCoefficient_affine_hasFDerivAt (c : Fin m → ℝ) :
    HasFDerivAt
      (fun d => matrixMultiplicationPath (curveCoefficientPath J (affineTangentForm J A V d)
        (affineTangentForm_contMDiff J A V hA hV d) γ hγ))
      (matrixMultiplicationPathCLM.comp
        (finitePathCombinationCLM (fun i => curveCoefficientPath J (V i) (hV i) γ hγ))) c := by
  have hl : HasFDerivAt (fun B : MatrixTimePath => matrixMultiplicationPathCLM B)
      matrixMultiplicationPathCLM
      (curveCoefficientPath J (affineTangentForm J A V c)
        (affineTangentForm_contMDiff J A V hA hV c) γ hγ) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := MatrixTimePath)
      (F := MatrixCoefficientPath) matrixMultiplicationPathCLM
  simpa only [Function.comp_def] using!
    (HasFDerivAt.comp (𝕜 := ℝ) (E := Fin m → ℝ) (F := MatrixTimePath)
      (G := MatrixCoefficientPath) c hl (curveCoefficientPath_affine_hasFDerivAt J A V hA hV γ hγ c))

/-- Explicit true first variation of actual affine holonomy. The only extra
conditions choose a common finite subdivision, not any analytic certificate. -/
theorem curveHolonomy_affine_hasFDerivAt (c : Fin m → ℝ) {h : ℝ} (hh : 0 < h)
    (hsmall : |h| * ‖matrixMultiplicationPath
      (curveCoefficientPath J (affineTangentForm J A V c)
        (affineTangentForm_contMDiff J A V hA hV c) γ hγ)‖ < 1)
    (n : ℕ) (hend : (n : ℝ) * h = 1) :
    HasFDerivAt (fun d => (curveHolonomy J (affineTangentForm J A V d)
      (affineTangentForm_mem_su2 J A V hsu hVsu d)
      (affineTangentForm_contMDiff J A V hA hV d) γ hγ : Matrix2))
      ((subdivisionEndpointDerivative h (matrixMultiplicationPath
          (curveCoefficientPath J (affineTangentForm J A V c)
            (affineTangentForm_contMDiff J A V hA hV c) γ hγ)) n).comp
        (matrixMultiplicationPathCLM.comp
          (finitePathCombinationCLM (fun i => curveCoefficientPath J (V i) (hV i) γ hγ)))) c :=
  nonflatMatrixHolonomy_hasFDerivAt _
    (fun d _t => affineTangentForm_mem_su2 J A V hsu hVsu d _ _)
    (curveCoefficientPath_affine_hasFDerivAt J A V hA hV γ hγ c) hh hsmall n hend

/-- True derivative of the actual affine real trace observable. -/
theorem curveTrace_affine_hasFDerivAt (c : Fin m → ℝ) {h : ℝ} (hh : 0 < h)
    (hsmall : |h| * ‖matrixMultiplicationPath
      (curveCoefficientPath J (affineTangentForm J A V c)
        (affineTangentForm_contMDiff J A V hA hV c) γ hγ)‖ < 1)
    (n : ℕ) (hend : (n : ℝ) * h = 1) :
    HasFDerivAt (fun d => curveTrace J (affineTangentForm J A V d)
      (affineTangentForm_mem_su2 J A V hsu hVsu d)
      (affineTangentForm_contMDiff J A V hA hV d) γ hγ)
      (realMatrixTraceCLM.comp
        ((subdivisionEndpointDerivative h (matrixMultiplicationPath
            (curveCoefficientPath J (affineTangentForm J A V c)
              (affineTangentForm_contMDiff J A V hA hV c) γ hγ)) n).comp
          (matrixMultiplicationPathCLM.comp
            (finitePathCombinationCLM (fun i => curveCoefficientPath J (V i) (hV i) γ hγ))))) c :=
  nonflatMatrixTrace_hasFDerivAt _
    (fun d _t => affineTangentForm_mem_su2 J A V hsu hVsu d _ _)
    (curveCoefficientPath_affine_hasFDerivAt J A V hA hV γ hγ c) hh hsmall n hend

/-- Actual affine trace observables are differentiable everywhere, with no
externally chosen subdivision or smallness assumption. -/
theorem curveTrace_affine_differentiable :
    Differentiable ℝ (fun d => curveTrace J (affineTangentForm J A V d)
      (affineTangentForm_mem_su2 J A V hsu hVsu d)
      (affineTangentForm_contMDiff J A V hA hV d) γ hγ) :=
  realMatrixTraceCLM.differentiable.comp (curveHolonomy_affine_differentiable J A V hsu hVsu hA hV γ hγ)

/-- A genuine differentiable scalar class function of trace is an actual
finite-parameter differentiable holonomy observable. -/
theorem curveTrace_classFunction_affine_differentiable (φ : ℝ → ℝ)
    (hφ : Differentiable ℝ φ) :
    Differentiable ℝ (fun d => φ (curveTrace J (affineTangentForm J A V d)
      (affineTangentForm_mem_su2 J A V hsu hVsu d)
      (affineTangentForm_contMDiff J A V hA hV d) γ hγ)) :=
  hφ.comp (curveTrace_affine_differentiable J A V hsu hVsu hA hV γ hγ)

/-- Vanishing of a scalar cutoff near one actual trace value yields actual
vanishing on an open parameter neighborhood. It does not imply regularity
or identify the genuine critical set of a singular gauge problem. -/
theorem curveTrace_classFunction_affine_eventually_zero (φ : ℝ → ℝ) (c : Fin m → ℝ)
    (hzero : ∀ᶠ r in 𝓝 (curveTrace J (affineTangentForm J A V c)
      (affineTangentForm_mem_su2 J A V hsu hVsu c)
      (affineTangentForm_contMDiff J A V hA hV c) γ hγ), φ r = 0) :
    ∀ᶠ d in 𝓝 c, φ (curveTrace J (affineTangentForm J A V d)
      (affineTangentForm_mem_su2 J A V hsu hVsu d)
      (affineTangentForm_contMDiff J A V hA hV d) γ hγ) = 0 :=
  ((curveTrace_affine_differentiable J A V hsu hVsu hA hV γ hγ c).continuousAt).eventually hzero

/-- The locally vanishing actual cutoff observable has zero genuine first
variation. This is only a support consequence, not a regularity theorem. -/
theorem curveTrace_classFunction_affine_hasFDerivAt_zero (φ : ℝ → ℝ) (c : Fin m → ℝ)
    (hzero : ∀ᶠ r in 𝓝 (curveTrace J (affineTangentForm J A V c)
      (affineTangentForm_mem_su2 J A V hsu hVsu c)
      (affineTangentForm_contMDiff J A V hA hV c) γ hγ), φ r = 0) :
    HasFDerivAt (fun d => φ (curveTrace J (affineTangentForm J A V d)
      (affineTangentForm_mem_su2 J A V hsu hVsu d)
      (affineTangentForm_contMDiff J A V hA hV d) γ hγ)) (0 : (Fin m → ℝ) →L[ℝ] ℝ) c :=
  (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) c).congr_of_eventuallyEq
    (curveTrace_classFunction_affine_eventually_zero J A V hsu hVsu hA hV γ hγ φ c hzero)

end KnotHolonomy.Dots.Development.HolonomyPerturbation
