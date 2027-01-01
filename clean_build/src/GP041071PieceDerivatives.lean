import GP041071OpenTangentV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041071
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ,V)

section
variable {N P X : Type*} [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace X]
    [ChartedSpace V N] [ChartedSpace V P] [ChartedSpace V X]
    {f : N → X} {g : P → X}
    (hf : ContMDiff I4 I4 ∞ f) (hg : ContMDiff I4 I4 ∞ g)
    {U : TopologicalSpace.Opens N} {W : TopologicalSpace.Opens P}
    (D : Diffeomorph I4 I4 U W ∞)

include hf hg in
theorem physicalPieceDerivatives_agree (e : ∀ u : U, f u.val = g (D u).val) (q : U) :
    mfderiv I4 I4 f q.val = (mfderiv I4 I4 g (D q).val).comp (mfderiv I4 I4 D q) := by
  let u : U → N := Subtype.val
  let v : W → P := Subtype.val
  have hl : mfderiv I4 I4 (f ∘ u) q = mfderiv I4 I4 f q.val := by
    rw [mfderiv_comp q ((hf _).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) q).mdifferentiableAt (by simp)),openInclusion_mfderiv_eq_id]
    rfl
  have hr : mfderiv I4 I4 ((g ∘ v) ∘ D) q =
      (mfderiv I4 I4 g (D q).val).comp (mfderiv I4 I4 D q) := by
    have hv : ContMDiff I4 I4 ∞ (g ∘ v) := hg.comp contMDiff_subtype_val
    rw [mfderiv_comp q ((hv _).mdifferentiableAt (by simp)) ((D.contMDiff q).mdifferentiableAt (by simp)),
      mfderiv_comp (D q) ((hg _).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞) (D q)).mdifferentiableAt (by simp)),
      openInclusion_mfderiv_eq_id]
    rfl
  rw [←hl,←hr]
  congr 1
  exact funext e

end

/-- A genuine smooth inclusion onto an open set has an invertible tangent map,
viewed in the canonical open-submanifold tangent identification. -/
theorem openPiece_mfderiv_bijective {N X : Type*} [TopologicalSpace N] [TopologicalSpace X]
    [ChartedSpace V N] [ChartedSpace V X] {f : N → X} (hf : IsOpenEmbedding f)
    (D : Diffeomorph I4 I4 N (pieceImage hf) ∞) (hD : ∀ p, (D p).val = f p) (p : N) :
    Bijective (mfderiv I4 I4 f p) := by
  have hcomp : f = (Subtype.val : pieceImage hf → X) ∘ D := funext (fun q => (hD q).symm)
  rw [hcomp,mfderiv_comp p ((contMDiff_subtype_val (n := ∞) (D p)).mdifferentiableAt (by simp))
    ((D.contMDiff p).mdifferentiableAt (by simp)),openInclusion_mfderiv_eq_id]
  change Bijective (mfderiv I4 I4 D p)
  exact (D.mfderivToContinuousLinearEquiv (by simp) p).bijective

#print axioms physicalPieceDerivatives_agree
#print axioms openPiece_mfderiv_bijective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041071
