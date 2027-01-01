import HistoricalRetainedNormalInverse

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06IncomingLinearE4Model
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06TrueIncomingUniformizingParameters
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
open GG01 GG25Canonical GP01 GG13 GG17 GG13CoverNative GP02
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
attribute [local instance] quotientTopology

theorem incomingParameter_regular_inverse (n : ℕ) (hn : 0<n) (t : unknotPlane × E2) (hz : t.2≠0) :
    ∃ f : E4 → unknotPlane × E2, ContDiffAt ℝ ∞ f (incomingParameterPoint n t) ∧
      ∀ᶠ y in 𝓝 t, f (incomingParameterPoint n y)=y := by
  let e := incomingNativeLinearCoordinates
  obtain ⟨H,hH,src,sm⟩ := originalNormalCover_localInverse n hn t.1 t.2 hz
  have eq (y : unknotPlane × E2) : e (H y)=incomingParameterPoint n y := by
    rw [show H y=(y.1,coverMap n y.2) from congrFun hH y]; rfl
  refine ⟨fun z => H.symm (e.symm z),?_,?_⟩
  · rw [←eq t]
    exact (show ContDiffAt ℝ ∞ H.symm (e.symm (e (H t))) by simpa using sm).comp _ e.symm.contDiff.contDiffAt
  · filter_upwards [H.open_source.mem_nhds src] with y hy
    rw [←eq y,e.symm_apply_apply]; exact H.left_inv hy

#print axioms incomingParameter_regular_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
