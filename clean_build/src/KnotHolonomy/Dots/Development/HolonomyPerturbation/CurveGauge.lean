import KnotHolonomy.Dots.Development.HolonomyPerturbation.GaugeTransport

/-! Actual smooth manifold gauges act on constructed curve holonomy by the
endpoint values. Closed real curves therefore supply gauge-invariant traces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology unitInterval Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Genuine manifold chain rule along the canonical unit real tangent. -/
theorem matrixAlongCurve_hasDerivAt (F : M → Matrix2) (γ : ℝ → M) {t : ℝ}
    (hF : MDifferentiableAt J 𝓘(ℝ, Matrix2) F (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) J γ t) :
    HasDerivAt (fun s => F (γ s)) (mvfderiv J F (γ t) (realCurveTangent J γ t)) t := by
  have hd := (hF.comp t hγ).differentiableAt.hasDerivAt
  apply hd.congr_deriv
  have hc := congrArg
    (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] Matrix2 =>
      L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) (mvfderiv_comp t hF hγ)
  rw [mvfderiv_eq_fderiv] at hc
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    fderiv_apply_one_eq_deriv, realCurveTangent] using hc

variable [J.Boundaryless] [IsManifold J ∞ M]

/-- Endpoint covariance for the original actual form and actual smooth gauge,
proved from the constructed nonflat transport and the genuine chain rule. -/
theorem curveHolonomy_manifoldGauge
    (A : TangentMatrixForm J (M := M)) (hsu : ∀ p u, A p u ∈ su2)
    (hA : ContMDiff J.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle J M => A z.proj z.2))
    (g : M → SU2) (hg : ContMDiff J 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2)))
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) :
    curveHolonomy J (manifoldGaugeTransform J A g)
      (fun p u => manifoldGaugeTransform_mem_su2 J A g p u (hsu p u)
        (hg.mdifferentiable (by simp) p))
      (manifoldGaugeTransform_contMDiff J A g hA hg) γ hγ =
      g (γ 1) * curveHolonomy J A hsu hA γ hγ * (g (γ 0))⁻¹ := by
  apply nonflatMatrixHolonomy_gauge
    (curveCoefficientPath J A hA γ hγ)
    (curveCoefficientPath J (manifoldGaugeTransform J A g)
      (manifoldGaugeTransform_contMDiff J A g hA hg) γ hγ)
    (fun t => hsu _ _) _ (fun t => g (γ t))
    (fun t => mvfderiv J (fun p => (g p : Matrix2)) (γ t) (realCurveTangent J γ t))
  · intro t _
    exact (matrixAlongCurve_hasDerivAt J (fun p => (g p : Matrix2)) γ
      (hg.mdifferentiable (by simp) (γ t)) (hγ.mdifferentiable (by simp) t)).hasDerivWithinAt
  · intro t ht
    simp only [matrixTimeExtend, ContinuousMap.coe_mk, projIcc_of_mem zero_le_one ht]
    exact manifoldGaugeTransform_apply J A g (γ t) (realCurveTangent J γ t)

/-- A genuine closed curve yields an actual gauge-invariant real trace
observable without imposing flatness or factoring through a homotopy class. -/
theorem curveTrace_manifoldGauge
    (A : TangentMatrixForm J (M := M)) (hsu : ∀ p u, A p u ∈ su2)
    (hA : ContMDiff J.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle J M => A z.proj z.2))
    (g : M → SU2) (hg : ContMDiff J 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2)))
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) (hclosed : γ 1 = γ 0) :
    curveTrace J (manifoldGaugeTransform J A g)
      (fun p u => manifoldGaugeTransform_mem_su2 J A g p u (hsu p u)
        (hg.mdifferentiable (by simp) p))
      (manifoldGaugeTransform_contMDiff J A g hA hg) γ hγ =
      curveTrace J A hsu hA γ hγ := by
  unfold curveTrace
  rw [curveHolonomy_manifoldGauge J A hsu hA g hg γ hγ, hclosed]
  exact congrArg Complex.re (matrix_trace_conjugation (g (γ 0)) (curveHolonomy J A hsu hA γ hγ))

end KnotHolonomy.Dots.Development.HolonomyPerturbation
