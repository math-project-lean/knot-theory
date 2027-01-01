import P053N12RawTargetOriginalNativeHodgeInvolution
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeOperator
open KnotHolonomy.P036OriginalNativeHodgeInvolution
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- Actual signed physical Hodge on the SAME original full-native atlas.
Smoothness and involution include the singular axes. -/
def hodge : NativeHodgeTwoData (originalNativeAtlas S) (OriginalNativeColour S) where
  star := star S
  smooth := star_smooth S hS
  involution := star_twice_full S hS

variable (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (Ro : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)

abbrev SelfDualCore :=
  ActualNativeCores.SelfDual (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) Ra (hodge S hS)

include Ro in
/-- A genuine Hodge-fixed full-native family produces an actual physical
alternating form fixed by the ORIGINAL hodgeAt at every original point. -/
theorem physicalAlternating_selfDual (s : SelfDualCore S hS Ra)
    (q : ASDGeometry.Complement S.completion) :
    ASDGeometry.hodgeAt S.completion S.metricData.metric q
      (physicalAlternating S Ra s.val q) = physicalAlternating S Ra s.val q := by
  let i : OriginalNativeChart S := Sum.inr q
  let z := regularCenterLift S q
  have hpoint :
      ASDGeometry.hodgeAt S.completion S.metricData.metric (originalNativePoint S i z)
        (physicalAlternating S Ra s.val (originalNativePoint S i z)) =
          physicalAlternating S Ra s.val (originalNativePoint S i z) := by
    apply nativeFormAt_injective S i z
    rw [← star_actualHodge S hS, nativeFormAt_physicalAlternating S Ra Ro]
    exact s.property i z.val z.property.1
  exact Eq.mp (congrArg (fun p : ASDGeometry.Complement S.completion =>
    ASDGeometry.hodgeAt S.completion S.metricData.metric p
      (physicalAlternating S Ra s.val p) = physicalAlternating S Ra s.val p)
    (regularCenter_point S q)) hpoint

theorem physicalSelfDual_ordered_values (s : SelfDualCore S hS Ra)
    (q : ASDGeometry.Complement S.completion) :
    physicalTensor S Ro (NativeTargetJets.alternatingCoreToOrdered Ra Ro s.val) q =
      (physicalAlternating S Ra s.val q).toContinuousMultilinearMap ∧
    ASDGeometry.hodgeAt S.completion S.metricData.metric q
      (physicalAlternating S Ra s.val q) = physicalAlternating S Ra s.val q :=
  ⟨physicalTensor_orderedAlternating S Ra Ro s.val q,
    physicalAlternating_selfDual S hS Ra Ro s q⟩

#print axioms hodge
#print axioms physicalAlternating_selfDual
#print axioms physicalSelfDual_ordered_values
end KnotHolonomy.P036OriginalNativeHodgeData

