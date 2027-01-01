import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21MatrixForwardODE
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ModelDerivative
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open GG21AdjointForward GG21MatrixForwardODE

def modelMatrixLinear : AdjointModel →ₗ[ℝ] Matrix2 where
  toFun := modelMatrix
  map_add' A B := congrArg Subtype.val (nativeToActual.map_add A B)
  map_smul' r A := congrArg Subtype.val (nativeToActual.map_smul r A)

def modelMatrixCLM : AdjointModel →L[ℝ] Matrix2 := modelMatrixLinear.toContinuousLinearMap

theorem modelMatrixCLM_injective : Function.Injective modelMatrixCLM := by
  intro A B h
  apply nativeToActual_injective
  apply Subtype.ext
  exact h

/-- Finite-dimensional reconstruction is a proved internal linear left
inverse. It neither replaces the original adjoint norm nor assumes its curve
regularity. -/
theorem differentiableAt_of_modelMatrix {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : P → AdjointModel) (x : P)
    (hf : DifferentiableAt ℝ (fun y=>modelMatrix (f y)) x) :
    DifferentiableAt ℝ f x := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective modelMatrixCLM.toLinearMap
    (LinearMap.ker_eq_bot.mpr modelMatrixCLM_injective)
  have h := g.toContinuousLinearMap.differentiableAt.comp x hf
  have he : (fun y=>g.toContinuousLinearMap (modelMatrix (f y))) = f := by
    funext y
    exact congrArg (fun L : AdjointModel →ₗ[ℝ] AdjointModel=>L (f y)) hg
  change DifferentiableAt ℝ (fun y=>g.toContinuousLinearMap (modelMatrix (f y))) x at h
  rw [he] at h
  exact h

theorem givenAdjointCurve_differentiableAt (α : ℝ→ℝ) (hα : Continuous α)
    (t0 : ℝ) (A : AdjointModel) (t : ℝ) :
    DifferentiableAt ℝ (givenAdjointCurve α t0 A) t :=
  differentiableAt_of_modelMatrix _ _ (givenAdjointCurve_matrix_deriv α hα t0 A t).differentiableAt

theorem givenRealEnd_differentiableAt (α : ℝ→ℝ) (hα : Continuous α)
    (t0 : ℝ) (A : AdjointModel) (t : ℝ) :
    DifferentiableAt ℝ (fun s=>AdjointFiber.realEndInclusion SU2Model (givenAdjointCurve α t0 A s)) t :=
  (AdjointFiber.realEndInclusion SU2Model).differentiableAt.comp t
    (givenAdjointCurve_differentiableAt α hα t0 A t)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ModelDerivative
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ModelDerivative.differentiableAt_of_modelMatrix
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ModelDerivative.givenRealEnd_differentiableAt
