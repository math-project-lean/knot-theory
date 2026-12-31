import KnotHolonomy.Dots.Development.GaugeGeometry.NativeFundamentalFrame

/-!
# Actual SU2 gauge intertwining of the original faithful native connection

All derivatives are the original manifold derivatives on the unchanged defining
fiber. Pointwise covariance requires actual differentiability of the supplied
section. It does not assert extensional equality of native totalized connection
objects on arbitrary sections.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Function
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.FlatCorrespondence
namespace KnotHolonomy.Dots.Development.GaugeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Genuine pointwise differentiability of a variable matrix acting on the
existing faithful fiber, in its original norm. -/
theorem matrixMulVec_mdifferentiableAt {G : M → Matrix2} {ψ : M → FundamentalFiber}
    {p : M} (hG : MDifferentiableAt I 𝓘(ℝ, Matrix2) G p)
    (hψ : MDifferentiableAt I 𝓘(ℝ, FundamentalFiber) ψ p) :
    MDifferentiableAt I 𝓘(ℝ, FundamentalFiber) (fun q => G q *ᵥ ψ q) p :=
  (matrixFundamentalAction.differentiable.comp_mdifferentiableAt hG).clm_apply hψ

/-- Smoothness of the actual full defining action retains any supplied finite
or infinite differentiability order. -/
theorem matrixMulVec_contMDiff {n : WithTop ℕ∞} {G : M → Matrix2}
    {ψ : M → FundamentalFiber} (hG : ContMDiff I 𝓘(ℝ, Matrix2) n G)
    (hψ : ContMDiff I 𝓘(ℝ, FundamentalFiber) n ψ) :
    ContMDiff I 𝓘(ℝ, FundamentalFiber) n (fun q => G q *ᵥ ψ q) :=
  (matrixFundamentalAction.contDiff.comp_contMDiff hG).clm_apply hψ

variable [I.Boundaryless]

/-- The actual variable-column product rule is derived from the bounded
bilinear matrix action in the preferred chart. -/
theorem matrixMulVec_mvfderiv_apply {G : M → Matrix2} {ψ : M → FundamentalFiber}
    {p : M} (u : TangentSpace I p) (hG : MDifferentiableAt I 𝓘(ℝ, Matrix2) G p)
    (hψ : MDifferentiableAt I 𝓘(ℝ, FundamentalFiber) ψ p) :
    mvfderiv I (fun q => G q *ᵥ ψ q) p u =
      mvfderiv I G p u *ᵥ ψ p + G p *ᵥ mvfderiv I ψ p u := by
  rw [mvfderiv_eq_chart_fderiv I (matrixMulVec_mdifferentiableAt I hG hψ),
    mvfderiv_eq_chart_fderiv I hG, mvfderiv_eq_chart_fderiv I hψ]
  have hc := matrixFundamentalAction.fderiv_of_bilinear
    (differentiableAt_chart_of_mdifferentiableAt I hG)
    (differentiableAt_chart_of_mdifferentiableAt I hψ)
  have he := congrArg (fun L : E →L[ℝ] FundamentalFiber => L u) hc
  simp only [add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, matrixFundamentalAction_apply,
    extChartAt_to_inv, add_comm] at he
  convert he using 1

/-- Actual full-SU2 intertwining on a genuinely differentiable defining
section. No su2 adjoint quotient or central information is discarded. -/
theorem nativeFundamentalConnection_manifoldGauge_covariance
    (A : TangentMatrixForm I (M := M)) (g : M → SU2)
    (ψ : M → FundamentalFiber) (p : M) (u : TangentSpace I p)
    (hg : MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun q => (g q : Matrix2)) p)
    (hψ : MDifferentiableAt I 𝓘(ℝ, FundamentalFiber) ψ p) :
    nativeFundamentalConnection I (manifoldGaugeTransform I A g)
        (fun q => fundamentalAction (g q) (ψ q)) p u =
      fundamentalAction (g p) (nativeFundamentalConnection I A ψ p u) := by
  have hinv : (((g p)⁻¹ : SU2) : Matrix2) * (g p : Matrix2) = 1 := by
    change (((g p)⁻¹ * g p : SU2) : Matrix2) = 1
    simp
  simp only [nativeFundamentalConnection_apply, fundamentalAction_apply,
    manifoldGaugeTransform_apply]
  rw [matrixMulVec_mvfderiv_apply I u hg hψ]
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, sub_mul,
    mul_assoc, hinv, mul_one, Matrix.sub_mulVec]
  abel

omit [I.Boundaryless] in
/-- The transformed original faithful connection has the genuine native
smoothness predicate from the actual canonical transformed form. -/
theorem nativeFundamentalConnection_manifoldGauge_contMDiff [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] (A : TangentMatrixForm I (M := M)) (g : M → SU2)
    (hA : ContMDiff I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M => A z.proj z.2))
    (hg : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun q => (g q : Matrix2))) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (nativeFundamentalConnection I (manifoldGaugeTransform I A g)) ∞ :=
  nativeFundamentalConnection_contMDiff I _ (manifoldGaugeTransform_contMDiff I A g hA hg)

end KnotHolonomy.Dots.Development.GaugeGeometry
