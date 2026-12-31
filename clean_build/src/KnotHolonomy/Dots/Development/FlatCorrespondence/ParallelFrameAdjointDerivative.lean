import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldNativeGauge

/-!
# Native adjoint differentiation in a genuine full SU2 parallel frame

Only actual pointwise frame/section differentiability is used. The frame PDE
is the literal native matrix equation and the conclusion is the actual original
adjoint covariant derivative. No globally smooth extension of a local frame or
ordinary derivative certificate is presumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Bundle Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless]

/-- Conjugation by a genuine parallel full SU2 frame intertwines the actual
ordinary derivative and the original native adjoint connection, pointwise. -/
theorem parallelFrame_adjoint_nativeDerivative
    (A : TangentMatrixForm I (M := M)) (hA : ∀ p u, A p u ∈ su2)
    (G : M → SU2) (σ : M → su2) {p : M}
    (hG : MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun q => (G q : Matrix2)) p)
    (hσ : MDifferentiableAt I 𝓘(ℝ, su2) σ p)
    (hPDE : ∀ u : TangentSpace I p,
      mvfderiv I (fun q => (G q : Matrix2)) p u = -(A p u * (G p : Matrix2)))
    (u : TangentSpace I p) :
    nativeAdjointConnection I A hA (fun q => adjointLinear (G q) (σ q)) p u =
      adjointLinear (G p) (mvfderiv I σ p u) := by
  have hs : MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun q => (σ q : Matrix2)) p :=
    SU2Coordinates.inclusion.differentiable.comp_mdifferentiableAt hσ
  have hi := su2Inverse_mdifferentiableAt I G hG
  have hd : mvfderiv I (fun q => (G q : Matrix2) * σ q * ((G q)⁻¹ : SU2)) p u =
      (mvfderiv I (fun q => (G q : Matrix2)) p u * σ p +
        (G p : Matrix2) * mvfderiv I (fun q => (σ q : Matrix2)) p u) * ((G p)⁻¹ : SU2) +
      ((G p : Matrix2) * σ p) *
        (-(((G p)⁻¹ : SU2) * mvfderiv I (fun q => (G q : Matrix2)) p u * ((G p)⁻¹ : SU2))) := by
    rw [matrix_mvfderiv_mul_apply I u (matrix_mdifferentiableAt_mul I hG hs) hi,
      matrix_mvfderiv_mul_apply I u hG hs, su2Inverse_mvfderiv_apply I G u hG]
  have hQG : (((G p)⁻¹ : SU2) : Matrix2) * (G p : Matrix2) = 1 := by
    change (((G p)⁻¹ * G p : SU2) : Matrix2) = 1
    simp
  have hGQ : (G p : Matrix2) * (((G p)⁻¹ : SU2) : Matrix2) = 1 := by
    change ((G p * (G p)⁻¹ : SU2) : Matrix2) = 1
    simp
  have hcoeff : (G p : Matrix2) * (0 : Matrix2) * ((G p)⁻¹ : SU2) -
      mvfderiv I (fun q => (G q : Matrix2)) p u * ((G p)⁻¹ : SU2) = A p u := by
    rw [hPDE u]
    simp only [mul_zero, zero_mul, neg_mul, zero_sub, neg_neg, mul_assoc, hGQ, mul_one]
  have halg := adjoint_covariance_algebra (G p : Matrix2) (((G p)⁻¹ : SU2) : Matrix2)
    (mvfderiv I (fun q => (G q : Matrix2)) p u) 0 (σ p : Matrix2)
    (mvfderiv I (fun q => (σ q : Matrix2)) p u) hQG
  rw [hcoeff] at halg
  simp only [zero_mul, mul_zero, sub_self, add_zero] at halg
  have hincl := congrArg (fun L : TangentSpace I p →L[ℝ] Matrix2 => L u) (inclusion_mvfderiv I hσ)
  change mvfderiv I (fun q => (σ q : Matrix2)) p u =
    SU2Coordinates.inclusion (mvfderiv I σ p u) at hincl
  apply Subtype.ext
  rw [nativeAdjointConnection_matrix_apply I A hA _ p u
    (adjointLinear_mdifferentiableAt I G σ hG hσ)]
  simp only [adjointLinear_apply]
  rw [hd]
  change _ = (G p : Matrix2) * SU2Coordinates.inclusion (mvfderiv I σ p u) * ((G p)⁻¹ : SU2)
  rw [← hincl]
  exact halg

omit [I.Boundaryless] in
/-- The true adjoint action is C∞ at the point when the actual frame and section
are C∞ there. Only the existing bounded matrix inclusion is used. -/
theorem adjointFrame_contMDiffAt (G : M → SU2) (σ : M → su2) {p : M}
    (hG : ContMDiffAt I 𝓘(ℝ, Matrix2) ∞ (fun q => (G q : Matrix2)) p)
    (hσ : ContMDiffAt I 𝓘(ℝ, su2) ∞ σ p) :
    ContMDiffAt I 𝓘(ℝ, su2) ∞ (fun q => adjointLinear (G q) (σ q)) p := by
  have hs := SU2Coordinates.inclusion.contDiff.contDiffAt.comp_contMDiffAt hσ
  have hi : ContMDiffAt I 𝓘(ℝ, Matrix2) ∞ (fun q => (((G q)⁻¹ : SU2) : Matrix2)) p :=
    matrix_conjTranspose_contDiff.contDiffAt.comp_contMDiffAt hG
  have hm₁ : ContMDiffAt I 𝓘(ℝ, Matrix2) ∞ (fun q => (G q : Matrix2) * (σ q : Matrix2)) p :=
    (matrix_contDiff_mul_coordinates contDiff_fst contDiff_snd).contDiffAt.comp_contMDiffAt
      (hG.prodMk_space hs)
  have hm : ContMDiffAt I 𝓘(ℝ, Matrix2) ∞
      (fun q => (G q : Matrix2) * (σ q : Matrix2) * (((G q)⁻¹ : SU2) : Matrix2)) p :=
    (matrix_contDiff_mul_coordinates contDiff_fst contDiff_snd).contDiffAt.comp_contMDiffAt
      (hm₁.prodMk_space hi)
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    SU2Coordinates.inclusion_injective
  have h := P.contDiff.contDiffAt.comp_contMDiffAt hm
  convert h using 1
  funext q
  exact (hP (adjointLinear (G q) (σ q))).symm

end KnotHolonomy.Dots.Development.FlatCorrespondence
