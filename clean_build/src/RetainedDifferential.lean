import RetainedLowCores
import K036ConcreteDifferentials

/-! Use the original unaltered retained cores. They feed the actual
low-order pair and the genuine zero-jet target, not new completions
defined by a norm on an arbitrary core. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 12288
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 550000
set_option linter.unusedSectionVars false
namespace Knot036.Retained
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.P043OriginalWeight
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure
open ActualReferencePairClosure ActualReferencePairFredholm
open P036OriginalTargetDensity P043OriginalProductCores
attribute [local instance] originalA07Add originalA07Module

universe u v w
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)

include hphi in
theorem physical_core (hD : actualGraphRealizes S 0 D0) (a : OriginalCore S 1 R1) :
    actualReferencePairOutput S D0 (src S hS R1 D0 a) =
    tgt S hS R0 Ra R2
      ((KnotHolonomy.P036OriginalDifferentialCore.operatorCore S hS R0 R1 R2 Ra
        (originalBaseWeight S hphi)).toFun a) := by
  have he := P053N12OriginalCoreDefect.retained_D0_core x d n S hS hphi R1 R0 Ra R2 D0 hD a
  exact congrArg (actualHighToBaseTarget S) he

#print axioms physical_core
end Knot036.Retained
end
