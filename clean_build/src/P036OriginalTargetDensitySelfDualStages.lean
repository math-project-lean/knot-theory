import P036OriginalTargetDensityPartitionStages
import P053N12RawTargetOriginalNativeHodgeData

/-! The actual partition decomposition preserves genuine self-duality
by scalar multiplication on every full-native point. Each original
alternating stage is therefore a genuine SD core, and their finite sum
is the original genuine core. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open KnotHolonomy.P036OriginalNativeHodgeData
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
local notation "F" => (fun i : OriginalNativeChart S => NativeAlternating 4 2 (OriginalNativeColour S i))
variable (s : SelfDualCore S hS Ra)
  (D : OriginalStageDecomposition S
    (fun i : OriginalNativeChart S => NativeAlternating 4 2 (OriginalNativeColour S i))
    Ra.toNativeLinearTransport s.val)

def originalSelfDualStage (a : D.Index) : SelfDualCore S hS Ra := by
  refine ⟨(D.stage a).val, ?_⟩
  intro i x hx
  rw [D.stage_value a i x hx, map_smul, s.property i x hx]

@[simp] theorem originalSelfDualStage_value (a : D.Index) :
    (originalSelfDualStage S hS Ra s D a).val = (D.stage a).val := rfl

theorem originalSelfDualStage_sum :
    (∑ a, originalSelfDualStage S hS Ra s D a) = s := by
  apply Subtype.ext
  simpa only [Submodule.coe_sum, originalSelfDualStage_value] using D.core_sum

#print axioms originalSelfDualStage
#print axioms originalSelfDualStage_sum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
