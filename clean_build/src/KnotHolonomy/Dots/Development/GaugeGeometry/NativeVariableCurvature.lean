import KnotHolonomy.Dots.Development.GaugeGeometry.NativeCoordinateCurvature
import Mathlib.Analysis.Calculus.VectorField

/-!
# Native curvature with the genuine vector-field Lie-bracket correction

The fields here are actual vector fields in real normed coordinates. The
native derivative is unchanged. Differentiating the varying direction gives
the actual DY(X) correction, and antisymmetrization subtracts Mathlib's actual
VectorField.lieBracket. No second curvature object is introduced.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Topology
open Manifold Function
open KnotHolonomy.Analysis.SU2AngularConnection
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact actual-su2 formula for the previously defined native coordinate evaluation. -/
theorem coordinateNativeDerivative_apply (A : E → E →L[ℝ] Matrix2)
    (hA : ∀ p u, A p u ∈ su2) (σ : E → su2) (p u : E) :
    coordinateNativeDerivative A hA σ p u =
      fderiv ℝ σ p u + ⁅(⟨A p u, hA p u⟩ : su2), σ p⁆ := by
  unfold coordinateNativeDerivative
  rw [nativeAdjointConnection_apply, mvfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- The actual native section derivative as a coordinate CLM, obtained by
composing its existing tangent map with the canonical tangent conversion. -/
def coordinateNativeDerivativeForm (A : E → E →L[ℝ] Matrix2)
    (hA : ∀ p u, A p u ∈ su2) (σ : E → su2) (p : E) : E →L[ℝ] su2 :=
  (nativeAdjointConnection 𝓘(ℝ, E)
    (fun q => (A q).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).toContinuousLinearMap)
    (fun q v => hA q ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q) v)) σ p).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.toContinuousLinearMap

@[simp] theorem coordinateNativeDerivativeForm_apply (A : E → E →L[ℝ] Matrix2)
    (hA : ∀ p u, A p u ∈ su2) (σ : E → su2) (p u : E) :
    coordinateNativeDerivativeForm A hA σ p u = coordinateNativeDerivative A hA σ p u := rfl

variable [FiniteDimensional ℝ E]

/-- Genuine local smoothness of the entire actual native derivative field. -/
theorem coordinateNativeDerivativeForm_contDiffAt_one (A : E → E →L[ℝ] Matrix2)
    (hA : ∀ p u, A p u ∈ su2) (σ : E → su2) {p : E}
    (hreg : ContDiffAt ℝ 1 A p) (hσ : ContDiffAt ℝ 2 σ p) :
    ContDiffAt ℝ 1 (coordinateNativeDerivativeForm A hA σ) p := by
  rw [← contMDiffAt_iff_contDiffAt]
  apply contMDiffAt_clm_apply_iff.mpr
  intro u
  simpa only [contMDiffAt_iff_contDiffAt, coordinateNativeDerivativeForm_apply] using
    coordinateNativeDerivative_contDiffAt_one A hA σ hreg hσ u

/-- A varying direction contributes exactly DY(u); this is actual Frechet
differentiation of the native derivative CLM, not a formal symbol rule. -/
theorem coordinateNativeDerivative_variable_direction (A : E → E →L[ℝ] Matrix2)
    (hA : ∀ p u, A p u ∈ su2) (σ : E → su2) (Y : E → E) (p u : E)
    (hreg : ContDiffAt ℝ 1 A p) (hσ : ContDiffAt ℝ 2 σ p)
    (hY : DifferentiableAt ℝ Y p) :
    coordinateNativeDerivative A hA (fun q => coordinateNativeDerivative A hA σ q (Y q)) p u =
      coordinateNativeDerivative A hA (fun q => coordinateNativeDerivative A hA σ q (Y p)) p u +
        coordinateNativeDerivative A hA σ p (fderiv ℝ Y p u) := by
  let F := coordinateNativeDerivativeForm A hA σ
  have hF : DifferentiableAt ℝ F p :=
    (coordinateNativeDerivativeForm_contDiffAt_one A hA σ hreg hσ).differentiableAt (by norm_num)
  have hvar := congrArg (fun L : E →L[ℝ] su2 => L u)
    (hF.hasFDerivAt.clm_apply hY.hasFDerivAt).fderiv
  have hconst := congrArg (fun L : E →L[ℝ] su2 => L u)
    (hF.hasFDerivAt.clm_apply (hasFDerivAt_const (Y p) p)).fderiv
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply] at hvar
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add] at hconst
  change coordinateNativeDerivative A hA (fun q => F q (Y q)) p u =
    coordinateNativeDerivative A hA (fun q => F q (Y p)) p u + F p (fderiv ℝ Y p u)
  conv_lhs => rw [coordinateNativeDerivative_apply]
  conv_rhs => arg 1; rw [coordinateNativeDerivative_apply]
  rw [hvar, hconst]
  abel

/-- The native curvature identity for actual varying coordinate vector
fields includes precisely the existing Mathlib Lie bracket correction. -/
theorem coordinateNativeDerivative_vectorField_curvature (A : E → E →L[ℝ] Matrix2)
    (hA : ∀ p u, A p u ∈ su2) (σ : E → su2) (X Y : E → E) (p : E)
    (hreg : ContDiffAt ℝ 1 A p) (hσ : ContDiffAt ℝ 2 σ p)
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) :
    (coordinateNativeDerivative A hA (fun q => coordinateNativeDerivative A hA σ q (Y q)) p (X p) : Matrix2) -
      (coordinateNativeDerivative A hA (fun q => coordinateNativeDerivative A hA σ q (X q)) p (Y p) : Matrix2) -
      (coordinateNativeDerivative A hA σ p (VectorField.lieBracket ℝ X Y p) : Matrix2) =
      matrixFormCurvature A p (X p) (Y p) * (σ p : Matrix2) -
        (σ p : Matrix2) * matrixFormCurvature A p (X p) (Y p) := by
  rw [coordinateNativeDerivative_variable_direction A hA σ Y p (X p) hreg hσ hY,
    coordinateNativeDerivative_variable_direction A hA σ X p (Y p) hreg hσ hX]
  have hb : coordinateNativeDerivative A hA σ p (VectorField.lieBracket ℝ X Y p) =
      coordinateNativeDerivative A hA σ p (fderiv ℝ Y p (X p)) -
        coordinateNativeDerivative A hA σ p (fderiv ℝ X p (Y p)) :=
    (coordinateNativeDerivativeForm A hA σ p).map_sub _ _
  rw [hb]
  have hc := coordinateNativeDerivative_curvature_commutator A hA σ p (X p) (Y p) hreg hσ
  change ((coordinateNativeDerivative A hA (fun q => coordinateNativeDerivative A hA σ q (Y p)) p (X p) : Matrix2) +
      coordinateNativeDerivative A hA σ p (fderiv ℝ Y p (X p))) -
    ((coordinateNativeDerivative A hA (fun q => coordinateNativeDerivative A hA σ q (X p)) p (Y p) : Matrix2) +
      coordinateNativeDerivative A hA σ p (fderiv ℝ X p (Y p))) -
    ((coordinateNativeDerivative A hA σ p (fderiv ℝ Y p (X p)) : Matrix2) -
      coordinateNativeDerivative A hA σ p (fderiv ℝ X p (Y p))) = _
  convert hc using 1
  abel

end KnotHolonomy.Dots.Development.GaugeGeometry
