import Source981Density
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Reentry981
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001 SourceOpenCollarGluing
open GG01 GG25Canonical GP01 GG13 GG17 GG13CoverNative
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry


open Manifold
open scoped Manifold
variable (n : ℕ)
theorem source910_original_normal_det (t : axisPlane × E2) (hz : t.2 ≠ 0) :
    (fderiv ℝ (normalUniformizingCoordinates n) (originalSplitE4 t)).det = (n:ℝ) := by
  let J := originalSplitE4
  let T := fun q : axisPlane × E2 => (q.1,coverMap n q.2)
  have eqn : normalUniformizingCoordinates n = J ∘ T ∘ J.symm := by
    funext z; obtain ⟨a,rfl⟩ := J.surjective z
    simp only [comp_apply,J.symm_apply_apply]; exact join_cov a
  have hT : DifferentiableAt ℝ T t :=
    (contDiffAt_fst.prodMk ((coverMap_contDiffAt n hz).comp (f:=Prod.snd) t contDiffAt_snd)).differentiableAt (by simp)
  have h0 : HasFDerivAt (T ∘ J.symm) ((fderiv ℝ T t).comp J.symm.toContinuousLinearMap) (J t) := by
    have h1 := hT.hasFDerivAt
    rw [←J.symm_apply_apply t] at h1
    simpa only [J.symm_apply_apply] using h1.comp (J t) J.symm.hasFDerivAt
  rw [eqn,(J.hasFDerivAt.comp (J t) h0).fderiv]
  exact (LinearMap.det_conj _ J.toLinearEquiv).trans (GC01.originalProductCover_det n t.1 t.2 hz)


theorem source910_original_normal_det_positive (hn:0<n) (t:axisPlane × E2) (hz:t.2≠0) :
  0<(fderiv ℝ (normalUniformizingCoordinates n) (originalSplitE4 t)).det := by
 rw [source910_original_normal_det n t hz]
 exact_mod_cast hn
#print axioms source910_original_normal_det
#print axioms source910_original_normal_det_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Reentry981
