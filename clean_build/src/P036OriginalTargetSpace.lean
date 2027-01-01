import P053E29OriginalJetPreInner

/-! The literal original target form, null quotient and completion.
Only the unused positive atlas-law premise is removed: the complete form,
quotient type and insertion are definitionally equal to the prior originals.
The physical A07/A08 isometry is assembled separately. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Set MeasureTheory
open scoped ContDiff Topology
namespace KnotHolonomy.P036OriginalTargetSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeExteriorJets NativeSobolevCompletion
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

abbrev Core (r : ℕ)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) :=
  NativeCompactCore.Core (originalNativeAtlas S)
    (fun i => NativeOrdered 4 r (OriginalNativeColour S i)) R.toNativeLinearTransport

def pairingField (m : ℕ) {r : ℕ}
    {R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r} (s t : Core S r R) : Completion.Ambient d → ℝ := by
  letI := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact P036OriginalJetPairing.field (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS)
    (originalNativeAtlas_lift_complete S) m (originalFullMeasure S) s t

@[instance_reducible]
def orderedForm (m r : ℕ)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) : PreInnerProductSpace.Core ℝ (Core S r R) := by
  letI := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact P036OriginalJetPairing.finitePreInner (R := R)
    (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS)
    (originalNativeAtlas_lift_complete S) m (originalFullMeasure S)

variable (m : ℕ)
    (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 0)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (H : NativeHodgeTwoData (originalNativeAtlas S) (OriginalNativeColour S))
local notation "T" => OriginalActualQuotients.targetCore S R0 Ra H

@[instance_reducible]
def targetForm : PreInnerProductSpace.Core ℝ T :=
  genuineProductPreInner (orderedForm S hS m 0 R0)
    (pullbackPreInner (orderedForm S hS m 2 R2)
      (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 H))

abbrev targetQuotient := constructedNullQuotient (targetForm S hS m R0 Ra R2 H)
abbrev targetSobolev := completedCore (targetForm S hS m R0 Ra R2 H)

def quotientInsertion : T →ₗ[ℝ] targetQuotient S hS m R0 Ra R2 H :=
  constructedQuotientLinearMap (targetForm S hS m R0 Ra R2 H)

def completionInsertion : T →ₗ[ℝ] targetSobolev S hS m R0 Ra R2 H :=
  coreInsertion (targetForm S hS m R0 Ra R2 H)

theorem form_eq_original (L : NativeAtlasLaws (originalNativeAtlas S)) :
    targetForm S hS m R0 Ra R2 H =
      OriginalActualQuotients.targetForm S hS L m R0 Ra R2 H := rfl

theorem quotient_eq_original (L : NativeAtlasLaws (originalNativeAtlas S)) :
    targetQuotient S hS m R0 Ra R2 H =
      OriginalActualQuotients.targetQuotient S hS L m R0 Ra R2 H := rfl

theorem quotientInsertion_eq_original (L : NativeAtlasLaws (originalNativeAtlas S)) :
    quotientInsertion S hS m R0 Ra R2 H =
      OriginalActualQuotients.targetInsertion S hS L m R0 Ra R2 H := rfl

theorem pairingField_eq_original (L : NativeAtlasLaws (originalNativeAtlas S))
    {r : ℕ} {R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r} (s t : Core S r R) :
    pairingField S hS m s t = OriginalActualQuotients.pairingField S hS L m s t := rfl

theorem targetForm_inner_originalMeasure (s t : T) :
    (targetForm S hS m R0 Ra R2 H).inner s t =
      (∫ q : ASDGeometry.Complement S.completion, pairingField S hS m s.1 t.1 q.val ∂S.measure) +
      (1/2 : ℝ) * (∫ q : ASDGeometry.Complement S.completion,
        pairingField S hS m
          (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 H s.2)
          (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 H t.2) q.val ∂S.measure) := by
  change (∫ p, pairingField S hS m s.1 t.1 p ∂originalFullMeasure S) +
    (1/2 : ℝ) * (∫ p, pairingField S hS m
      (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 H s.2)
      (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 H t.2) p ∂originalFullMeasure S) = _
  exact congrArg₂ (fun a b : ℝ => a + (1/2 : ℝ) * b)
    (originalFullMeasure_integral S (pairingField S hS m s.1 t.1))
    (originalFullMeasure_integral S (pairingField S hS m
      (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 H s.2)
      (OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 H t.2)))

theorem completionInsertion_norm_sq (s : T) :
    ‖completionInsertion S hS m R0 Ra R2 H s‖^2 =
      (targetForm S hS m R0 Ra R2 H).inner s s :=
  coreInsertion_norm_sq _ s

theorem completionInsertion_dense :
    DenseRange (completionInsertion S hS m R0 Ra R2 H) :=
  coreInsertion_denseRange _

theorem quotientInsertion_eq_iff (s t : T) :
    quotientInsertion S hS m R0 Ra R2 H s =
      quotientInsertion S hS m R0 Ra R2 H t ↔
    constructedSeminorm (targetForm S hS m R0 Ra R2 H) (s-t) = 0 :=
  constructedQuotientMap_eq_iff _ s t

#print axioms targetForm
#print axioms form_eq_original
#print axioms quotient_eq_original
#print axioms quotientInsertion_eq_original
#print axioms targetForm_inner_originalMeasure
#print axioms completionInsertion_norm_sq
#print axioms completionInsertion_dense
#print axioms quotientInsertion_eq_iff
end KnotHolonomy.P036OriginalTargetSpace

