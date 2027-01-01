import HistoricalOriginalNormalInverse

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06OriginalSNormalUniformizerOpen
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001 SourceOpenCollarGluing
open GG01 GG25Canonical GP01 GG13 GG17 GG13CoverNative
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option allowUnsafeReducibility true in
attribute [local reducible] axisPlane
theorem retainedNormal_regular_inverse (n : ℕ) (hn : 0<n) (t : axisPlane × E2) (hz : t.2≠0) :
    ∃ f : Model 4 → Model 4, ContDiffAt ℝ ∞ f (normalUniformizingCoordinates n (originalSplitE4 t)) ∧
      ∀ᶠ y in 𝓝 t, f (normalUniformizingCoordinates n (originalSplitE4 y))=originalSplitE4 y := by
  let e := originalSplitE4
  obtain ⟨H,hH,src,sm⟩ := originalNormalCover_localInverse n hn t.1 t.2 hz
  have eq (y : axisPlane × E2) : e (H y)=normalUniformizingCoordinates n (e y) := by
    rw [show H y=(y.1,coverMap n y.2) from congrFun hH y]
    exact (join_cov y).symm
  refine ⟨fun z => e (H.symm (e.symm z)),?_,?_⟩
  · change ContDiffAt ℝ ∞ _ (normalUniformizingCoordinates n (e t))
    rw [←eq t]
    exact e.contDiff.contDiffAt.comp _ ((show ContDiffAt ℝ ∞ H.symm (e.symm (e (H t))) by simpa using sm).comp _ e.symm.contDiff.contDiffAt)
  · filter_upwards [H.open_source.mem_nhds src] with y hy
    have he : e.symm (normalUniformizingCoordinates n (originalSplitE4 y)) = H y := (congrArg e.symm (eq y).symm).trans (e.symm_apply_apply _)
    exact congrArg e ((congrArg H.symm he).trans (H.left_inv hy))
#print axioms retainedNormal_regular_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
