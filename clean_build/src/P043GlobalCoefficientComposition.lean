import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Composition of two actual coefficient transports. The intermediate
connection cancels exactly, leaving the coefficient equation needed for
all covariant tensor slots in the physical cylinder. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCoefficientComposition
universe u v w a
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Z : Type a} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem coefficient (F : E→V→L[ℝ]W) (G : E→W→L[ℝ]Z)
    (A : E→E→L[ℝ]V→L[ℝ]V) (B : E→E→L[ℝ]W→L[ℝ]W)
    (z : E) (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z)
    (hFcoef : ∀v a,fderiv ℝ F z v a+B z v (F z a)=F z (A z v a))
    (hGcoef : ∀v b,fderiv ℝ G z v b=G z (B z v b)) (v : E) (a : V) :
    fderiv ℝ (fun y=>(G y).comp (F y)) z v a=(G z).comp (F z) (A z v a) := by
  rw [fderiv_clm_comp hG hF]
  change G z (fderiv ℝ F z v a)+fderiv ℝ G z v (F z a)=G z (F z (A z v a))
  rw [hGcoef,←map_add,hFcoef]

#print axioms coefficient
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCoefficientComposition
