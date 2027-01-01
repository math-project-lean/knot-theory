import P043OriginalProductCores
import P053FirstJetCoercivity
import P053IncomingAdjointReadback
import P053N12OriginalActualChannels
import P053N12OriginalNativeCompleteness
import P053OutgoingAdjointReadback

/-! The transported product declarations have exactly their componentwise
definitions. Recover typeclass lookup using local unfolding for elaborating the three restored
abbreviations. Every operation below is the existing product operation. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 260000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalProductCores
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open P036OriginalTargetDensity P043NativeChannelCores

universe u v w
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (Cap : Bool → OriginalNativeAnalyticChannel.{v,w})


instance originalA07Add : AddCommGroup (Analytic.A07.targetCore S hS R0 Ra) :=
  inferInstanceAs (AddCommGroup (OriginalActualQuotients.targetCore S R0 Ra (hodge S hS)))

instance originalA07Module : Module ℝ (Analytic.A07.targetCore S hS R0 Ra) :=
  inferInstanceAs (Module ℝ (OriginalActualQuotients.targetCore S R0 Ra (hodge S hS)))

instance originalSourceAdd : AddCommGroup (MinusSourceCore S R1 Cap) :=
  inferInstanceAs (AddCommGroup (OriginalCore S 1 R1 × (∀ side, (Cap side).SourceCore)))

instance originalSourceModule : Module ℝ (MinusSourceCore S R1 Cap) :=
  inferInstanceAs (Module ℝ (OriginalCore S 1 R1 × (∀ side, (Cap side).SourceCore)))

instance originalTargetAdd : AddCommGroup (MinusTargetCore S hS R0 Ra Cap) :=
  inferInstanceAs (AddCommGroup (OriginalActualQuotients.targetCore S R0 Ra (hodge S hS) × (∀ side, (Cap side).TargetCore)))

instance originalTargetModule : Module ℝ (MinusTargetCore S hS R0 Ra Cap) :=
  inferInstanceAs (Module ℝ (OriginalActualQuotients.targetCore S R0 Ra (hodge S hS) × (∀ side, (Cap side).TargetCore)))

theorem originalSourceInsertion_add (a b : MinusSourceCore S R1 Cap) :
    sourceInsertion S hS R1 Cap (a+b) = sourceInsertion S hS R1 Cap a + sourceInsertion S hS R1 Cap b :=
  map_add (sourceInsertion S hS R1 Cap) a b

theorem originalTargetInsertion_add (a b : MinusTargetCore S hS R0 Ra Cap) :
    targetInsertion S hS R0 Ra R2 Cap (a+b) =
      targetInsertion S hS R0 Ra R2 Cap a + targetInsertion S hS R0 Ra R2 Cap b :=
  map_add (targetInsertion S hS R0 Ra R2 Cap) a b

#print axioms originalSourceAdd
#print axioms originalSourceModule
#print axioms originalTargetAdd
#print axioms originalTargetModule
#print axioms originalSourceInsertion_add
#print axioms originalTargetInsertion_add
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalProductCores
end
