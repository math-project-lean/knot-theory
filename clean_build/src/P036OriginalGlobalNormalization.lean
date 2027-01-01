import P036OriginalTargetSpace
import P053N12RawTargetOriginalTargetNormalization
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
open scoped ContDiff Topology
namespace KnotHolonomy.P036OriginalGlobalNormalization
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.P036OriginalTargetSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeExteriorJets NativeSobolevCompletion
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (m : ℕ)
    (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 0)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (H : NativeHodgeTwoData (originalNativeAtlas S) (OriginalNativeColour S))
local notation "T" => OriginalActualQuotients.targetCore S R0 Ra H

/-- Exact inverse (-scalar, 1/sqrt(2) alternating) normalization on the
actual original full-native core; the raw original jet map remains unchanged. -/
def toRaw : T ≃ₗ[ℝ] T := by
  letI := S.completion.ambientT2
  exact P036OriginalTargetNormalization.toOrdered (originalNativeAtlas S)
    (OriginalNativeColour S) (originalNativeAdjoint S) R0 Ra H

theorem toRaw_formula (s : T) :
    toRaw S R0 Ra H s = (-s.1, (Real.sqrt 2)⁻¹ • s.2) := rfl

theorem normalize_toRaw (s : T) : normalizeCore (toRaw S R0 Ra H s) = s := by
  letI := S.completion.ambientT2
  exact P036OriginalTargetNormalization.normalize_toOrdered (originalNativeAtlas S)
    (OriginalNativeColour S) (originalNativeAdjoint S) R0 Ra H s

@[instance_reducible]
def rawForm : PreInnerProductSpace.Core ℝ T :=
  productPreInner (orderedForm S hS m 0 R0)
    (pullbackPreInner (orderedForm S hS m 2 R2)
      (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 H))

/-- Literal all-jet integral equality on the SAME original full measure,
using the accepted sixteen/half-exterior normalization exactly once. -/
theorem original_global_energy (s : T) :
    (rawForm S hS m R0 Ra R2 H).inner (toRaw S R0 Ra H s) (toRaw S R0 Ra H s) =
      (targetForm S hS m R0 Ra R2 H).inner s s := by
  have hn := normalizeCore_energy (orderedForm S hS m 0 R0)
    (pullbackPreInner (orderedForm S hS m 2 R2)
      (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 H))
    (toRaw S R0 Ra H s)
  change (targetForm S hS m R0 Ra R2 H).inner
      (normalizeCore (toRaw S R0 Ra H s)) (normalizeCore (toRaw S R0 Ra H s)) =
    (rawForm S hS m R0 Ra R2 H).inner (toRaw S R0 Ra H s) (toRaw S R0 Ra H s) at hn
  exact hn.symm.trans (congrArg (fun v : T =>
    (targetForm S hS m R0 Ra R2 H).inner v v)
    (normalize_toRaw S R0 Ra H s))

theorem same_accepted_core_normalization (s : T) :
    toRaw S R0 Ra H s =
      letI := S.completion.ambientT2
      P036OriginalTargetNormalization.toOrdered (originalNativeAtlas S)
        (OriginalNativeColour S) (originalNativeAdjoint S) R0 Ra H s := rfl

#print axioms toRaw
#print axioms original_global_energy
#print axioms same_accepted_core_normalization
end KnotHolonomy.P036OriginalGlobalNormalization

