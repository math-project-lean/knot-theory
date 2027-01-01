import JetOutput
import NativePiece

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 8192

namespace Knot036.NativeGraph
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P036OriginalTargetDensity NativeFiniteJets NativePositiveWeights
open P053N12OriginalChannelDifferential I13OriginalNormalizedConjugation

universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})
  (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)

def plain : D.SourceCore →ₗ[ℝ] D.TargetCore :=
  normalizedCore D.atlasLaws B D.connection D.metric D.reference_smooth D.lc_smooth
    D.actual_first_covariant (D.ordered 0) (D.ordered 1) (D.ordered 2) D.alternating2 D.hodge D.hodgeLaws

theorem plain_read (s : D.SourceCore) (i : D.atlas.Chart) (z : D.atlas.Model)
    (hz : z ∈ D.atlas.domain i) :
    ((plain D B s).1.val i z Fin.elim0, (plain D B s).2.val.val i z) =
      Knot036.Cutoff.project D.metric D.hodge i z
        (orderedCovariantTensor D.connection i (s.val i) z) := by
  apply Prod.ext
  · exact normalizedCore_scalar D.atlasLaws B D.connection D.metric D.reference_smooth D.lc_smooth
      D.actual_first_covariant (D.ordered 0) (D.ordered 1) (D.ordered 2) D.alternating2 D.hodge D.hodgeLaws s i z hz
  · exact normalizedCore_sd D.atlasLaws B D.connection D.metric D.reference_smooth D.lc_smooth
      D.actual_first_covariant (D.ordered 0) (D.ordered 1) (D.ordered 2) D.alternating2 D.hodge D.hodgeLaws s i z hz

local notation "W" => coreEquiv (D.ordered 1).toNativeLinearTransport D.weight
local notation "V" => targetEquiv (D.ordered 0) D.alternating2 D.hodge D.weight

theorem weight_read (s : D.SourceCore) :
    plain D B (W s) = V (nativeCore D B s) := by
  have hCore : nativeCore D B s = (V).symm (plain D B (W s)) :=
    conjugatedNormalizedCore_global D.atlasLaws B D.connection D.metric D.reference_smooth D.lc_smooth
      D.actual_first_covariant (D.ordered 0) (D.ordered 1) (D.ordered 2) D.alternating2 D.hodge D.hodgeLaws D.weight s
  have hTarget := congrArg (fun t : D.TargetCore => V t) hCore.symm
  exact ((V).apply_symm_apply (plain D B (W s))).symm.trans hTarget

#print axioms plain
#print axioms plain_read
#print axioms weight_read
end Knot036.NativeGraph

