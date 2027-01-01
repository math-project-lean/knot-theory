import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Abstract scalar multiplication of a differentiable frame map.
No geometric data or new regularity premise is introduced. Keeping the spaces
abstract prevents repeated native-atlas instance searches at the application. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07AbstractScalarFrameRegularity

universe u v w

theorem scalar_map_differentiableAt
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (σ : E → ℝ) (R : E → F) (x : E)
    (hs : DifferentiableAt ℝ σ x) (hR : DifferentiableAt ℝ R x) :
    DifferentiableAt ℝ (fun y => σ y • R y) x := by
  exact hs.smul hR

theorem scalar_clm_differentiableAt
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (σ : E → ℝ) (R : E → F →L[ℝ] G) (x : E)
    (hs : DifferentiableAt ℝ σ x) (hR : DifferentiableAt ℝ R x) :
    DifferentiableAt ℝ (fun y => σ y • R y) x :=
  scalar_map_differentiableAt σ R x hs hR

theorem scalar_clm_point_differentiableAt
    {d : ℕ}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    (R : EuclideanSpace ℝ (Fin d) → F →L[ℝ] G)
    (x : EuclideanSpace ℝ (Fin d))
    (hs : DifferentiableAt ℝ σ x) (hR : DifferentiableAt ℝ R x) :
    DifferentiableAt ℝ (fun y => σ y • R y) x :=
  scalar_clm_differentiableAt σ R x hs hR

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07AbstractScalarFrameRegularity

open KnotHolonomy.ContractRevision20261117.SourceForward0306.I07AbstractScalarFrameRegularity
#print axioms scalar_map_differentiableAt
#print axioms scalar_clm_differentiableAt
#print axioms scalar_clm_point_differentiableAt
