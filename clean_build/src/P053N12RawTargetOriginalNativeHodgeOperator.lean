import P053N12RawTargetSignedHodgeOperator
import P053N12RawTargetOriginalNativeHodgeCoefficients
import P053E29RawOriginalNativeReadTransport
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.P036OriginalNativeHodgeOperator
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeCoefficients
open KnotHolonomy.P036SignedHodgeOperator
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

/-- Original signed full-native Hodge, before bundling its laws. -/
def star (i : OriginalNativeChart S) (z : Model 4) :
    FourForm (OriginalNativeColour S i) →L[ℝ] FourForm (OriginalNativeColour S i) :=
  ofCoefficients (OriginalNativeColour S i) (coefficient S i z)

theorem star_readback (i : OriginalNativeChart S) (z : Model 4)
    (T : FourForm (OriginalNativeColour S i)) (k : Fin 6) :
    actualTwoFormFrameCoefficient (star S i z T) e4 k =
      ∑ l, coefficient S i z k l • actualTwoFormFrameCoefficient T e4 l :=
  ofCoefficients_readback _ _ T k

theorem star_smooth (hS : S.GeometryConditions) (i : OriginalNativeChart S) :
    ContDiffOn ℝ ∞ (star S i) ((originalNativeAtlas S).domain i) :=
  ofCoefficients_smooth _ _ _ (coefficient_contDiffOn S hS i)

/-- The literal original tangent pullback and adjoint-frame readout. -/
def nativeFormAt (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i)
    (F : (TangentSpace (𝓡 4) (originalNativePoint S i z)) [⋀^Fin 2]→L[ℝ]
      ASDAdjoint.Fiber S.bundle (originalNativePoint S i z)) :
    FourForm ASDAdjoint.AdjointModel :=
  (originalNativeFrame S i z).toContinuousLinearMap.compContinuousAlternatingMap
    (F.compContinuousLinearMap (originalNativeTangent S i z))

theorem nativeFormAt_coefficients (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i)
    (F : (TangentSpace (𝓡 4) (originalNativePoint S i z)) [⋀^Fin 2]→L[ℝ]
      ASDAdjoint.Fiber S.bundle (originalNativePoint S i z)) (k : Fin 6) :
    actualTwoFormFrameCoefficient (nativeFormAt S i z F) e4 k =
      nativeSixAt S i z F k := by
  unfold actualTwoFormFrameCoefficient nativeFormAt nativeSixAt
  apply congrArg (originalNativeFrame S i z)
  apply congrArg F
  funext j
  fin_cases j <;> rfl

theorem star_actualHodge (hS : S.GeometryConditions)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i)
    (F : (TangentSpace (𝓡 4) (originalNativePoint S i z)) [⋀^Fin 2]→L[ℝ]
      ASDAdjoint.Fiber S.bundle (originalNativePoint S i z)) :
    star S i z.val (nativeFormAt S i z F) =
      nativeFormAt S i z
        (ASDGeometry.hodgeAt S.completion S.metricData.metric (originalNativePoint S i z) F) := by
  apply twoForm_eq_of_six_frame_values e4
  intro k
  rw [star_readback, nativeFormAt_coefficients, physicalHodge_nativeSixAt S hS]
  apply Finset.sum_congr rfl
  intro l hl
  rw [nativeFormAt_coefficients]

theorem nativeFormAt_physicalAlternating
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (Ro : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (s : OriginalAlternatingCore S Ra)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    nativeFormAt S i z (physicalAlternating S Ra s (originalNativePoint S i z)) = s.val i z.val := by
  apply twoForm_eq_of_six_frame_values e4
  intro k
  rw [nativeFormAt_coefficients]
  exact physicalAlternating_nativeSix S Ra Ro s i z k

#print axioms star_smooth
#print axioms star_actualHodge
#print axioms nativeFormAt_physicalAlternating
end KnotHolonomy.P036OriginalNativeHodgeOperator

