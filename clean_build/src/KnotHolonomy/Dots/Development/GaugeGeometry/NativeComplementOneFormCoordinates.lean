import KnotHolonomy.Dots.Development.GaugeGeometry.NativeOneFormCoordinates
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeComplementCurvature

/-!
# Actual complement chart coefficients of native smooth one-forms

The existing bounded su2 inclusion provides the canonical matrix form. Its
regularity is derived from the native smooth Hom-section carrier. At the actual
chart center, genuine inverse-chart tangents recover the original tangent values.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold NormedSpace
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- The canonical literal inclusion of a native smooth su2 one-form has
genuine smooth matrix tangent evaluation in the original elementwise norm. -/
theorem nativeSmoothOneForm_su2FormToMatrix_contMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (α : ContMDiffSection I (E →L[ℝ] su2) ∞ (fun p : M => TangentSpace I p →L[ℝ] su2)) :
    ContMDiff I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M => su2FormToMatrix I α z.proj z.2) :=
  SU2Coordinates.inclusion.contDiff.comp_contMDiff (nativeSmoothSU2OneForm_evaluation_contMDiff I α)

/-- Actual coordinate pullback recovers the original form on its original
tangent vector at the genuine centered chart. -/
theorem complementChartForm_center_apply (K : Representative)
    (B : TangentMatrixForm (𝓡 3) (M := Complement K)) (p : Complement K)
    (u : TangentSpace (𝓡 3) p) :
    complementChartForm K B p (extChartAt (𝓡 3) p p) (chartVelocity K p p u) = B p u := by
  have hi := mfderivWithin_range_extChartAt_symm (I := 𝓡 3) (x := p)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
  simp only [complementChartForm, coordinatePullback, ContinuousLinearMap.comp_apply,
    hi, chartVelocity, mvfderiv, mfderiv_extChartAt_self,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearMap.id_apply]
  exact congrArg (fun q : Complement K => B q (show TangentSpace (𝓡 3) q from u))
    (extChartAt_to_inv (I := 𝓡 3) p)

/-- Native D1 agrees with the actual coordinate covariant exterior derivative
in the original centered complement chart, with coefficient regularity discharged. -/
theorem nativeSmoothD1_complementChart_matrix (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (α : ContMDiffSection (𝓡 3) (ComplementCoordinates →L[ℝ] su2) ∞
      (fun p : Complement K => TangentSpace (𝓡 3) p →L[ℝ] su2))
    (p : Complement K) (u w : TangentSpace (𝓡 3) p) :
    (nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA) α p u w : Matrix2) =
      adjointExteriorDerivativeOne (complementChartForm K A p)
        (complementChartForm K (su2FormToMatrix (𝓡 3) α) p)
        (extChartAt (𝓡 3) p p) (chartVelocity K p p u) (chartVelocity K p p w) := by
  have hB := nativeSmoothOneForm_su2FormToMatrix_contMDiff (𝓡 3) α
  have hC := (complementChartForm_contDiffAt K (su2FormToMatrix (𝓡 3) α) hB p
    (mem_extChartAt_target p)).differentiableAt (by simp)
  have hc := nativeSmoothD1_coordinatePullback_matrix (𝓡 3) A hA α p
    (mem_extChartAt_target p) hC (chartVelocity K p p u) (chartVelocity K p p w)
  have hi := mfderivWithin_range_extChartAt_symm (I := 𝓡 3) (x := p)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
  simp only [hi, chartVelocity, mvfderiv, mfderiv_extChartAt_self,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.id_apply] at hc ⊢
  have hb := congrArg (fun q : Complement K =>
    (nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA) α q
      (show TangentSpace (𝓡 3) q from u) (show TangentSpace (𝓡 3) q from w) : Matrix2))
    (extChartAt_to_inv (I := 𝓡 3) p)
  exact hb.symm.trans hc

end KnotHolonomy.Dots.Development.GaugeGeometry
