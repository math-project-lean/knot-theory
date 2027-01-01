import GP031047OpenTangentsV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ,V)
theorem openPiece_mfderiv_bijective {N X : Type*} [TopologicalSpace N] [TopologicalSpace X]
    [ChartedSpace V N] [ChartedSpace V X] {f : N → X} (hf : IsOpenEmbedding f)
    (D : Diffeomorph I4 I4 N (pieceImage hf) ∞) (hD : ∀ p, (D p).val = f p) (p : N) :
    Bijective (mfderiv I4 I4 f p) := by
  have hcomp : f = (Subtype.val : pieceImage hf → X) ∘ D := funext (fun q => (hD q).symm)
  rw [hcomp,mfderiv_comp p ((contMDiff_subtype_val (n := ∞) (D p)).mdifferentiableAt (by simp))
    ((D.contMDiff p).mdifferentiableAt (by simp)),openModelInclusion_mfderiv_eq_id]
  change Bijective (mfderiv I4 I4 D p)
  exact (D.mfderivToContinuousLinearEquiv (by simp) p).bijective

#print axioms openPiece_mfderiv_bijective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
