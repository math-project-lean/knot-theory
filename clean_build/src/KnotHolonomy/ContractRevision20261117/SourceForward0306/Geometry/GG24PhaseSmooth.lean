import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24LocalPhaseIncrement
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ModelDerivative
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection
open GG21ModelDerivative GG21DiagonalAdjoint

theorem contDiff_of_actualModelMatrix {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : P → AdjointModel) (hf : ContDiff ℝ ∞ (fun y=>modelMatrix (f y))) :
    ContDiff ℝ ∞ f := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective modelMatrixCLM.toLinearMap
    (LinearMap.ker_eq_bot.mpr modelMatrixCLM_injective)
  have h := g.toContinuousLinearMap.contDiff.comp hf
  have he : (fun y=>g.toContinuousLinearMap (modelMatrix (f y)))=f := by
    funext y
    exact congrArg (fun L : AdjointModel →ₗ[ℝ] AdjointModel=>L (f y)) hg
  change ContDiff ℝ ∞ (fun y=>g.toContinuousLinearMap (modelMatrix (f y))) at h
  rw [he] at h
  exact h

theorem actualCartan_exp_smooth (A : AdjointModel) :
    ContDiff ℝ ∞ (fun t : ℝ=>cartanAdjoint (Circle.exp t) A) := by
  apply contDiff_of_actualModelMatrix
  have he : ContDiff ℝ ∞ (fun t : ℝ=>Complex.exp ((t:ℂ)*Complex.I)) :=
    Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · change ContDiff ℝ ∞ (fun t : ℝ=>modelMatrix (cartanAdjoint (Circle.exp t) A) 0 0)
    simp only [cartanAdjoint_diagonal]
    exact contDiff_const
  · change ContDiff ℝ ∞ (fun t : ℝ=>modelMatrix (cartanAdjoint (Circle.exp t) A) 0 1)
    simp only [cartanAdjoint_upper,Circle.coe_exp]
    have hi := he.inv (fun t=>Complex.exp_ne_zero _)
    simpa only [Pi.inv_apply] using (hi.pow 2).mul
      (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ=>modelMatrix A 0 1))
  · change ContDiff ℝ ∞ (fun t : ℝ=>modelMatrix (cartanAdjoint (Circle.exp t) A) 1 0)
    simp only [cartanAdjoint_lower,Circle.coe_exp]
    exact (he.pow 2).mul (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ=>modelMatrix A 1 0))
  · change ContDiff ℝ ∞ (fun t : ℝ=>modelMatrix (cartanAdjoint (Circle.exp t) A) 1 1)
    simp only [cartanAdjoint_diagonal]
    exact contDiff_const
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualCartan_exp_smooth
