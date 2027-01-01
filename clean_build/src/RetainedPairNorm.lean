import FastBound
import ReadZero
import OriginalPiece
/-! Actual six pieces in the low graph presentation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 12288
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
set_option linter.unusedSectionVars false
namespace Knot036.Neck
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

open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P043NativeChannelCores P053N12OriginalCoreDefect
open Excision Excision.Piece
attribute [local instance] originalSourceAdd originalSourceModule originalTargetAdd originalTargetModule
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))
  (mu : Bool → ℝ)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
  (hD : actualGraphRealizes S 0 D0)



open P043OriginalProductOrders KnotHolonomy.P036OriginalPhysicalFiniteCore
open KnotHolonomy.P036OriginalTargetSpace
open P053N12OriginalChannelDifferential
attribute [local instance] zeroGroup
universe v w'
variable (F : Bool → OriginalNativeAnalyticChannel.{v,w'})
  (c : ∀ i, NativeAdjointLaws (F i).atlas (F i).atlasLaws (F i).colour (F i).adjoint)
local notation "A0" => Retained.piece x d n S hS hphi R0 R1 Ra R2 D0 hD
local notation "C0" => (fun s : Bool => NativeGraph.piece (F s) (c s))
local notation "P0" => assemble (A0) (C0)

local instance minusGroup : NormedAddCommGroup (MinusSourceAt S F 0) := by
  unfold MinusSourceAt
  infer_instance

private theorem tuple_eq {E : Type*} {G : Bool → Type*} [NormedAddCommGroup E]
    [∀ i, NormedAddCommGroup (G i)] (a : E) (b : ∀ i,G i) {y : ℝ} (h : y = ‖a‖) :
    y^2 + ∑ i, ‖b i‖^2 = ‖WithLp.toLp 2 (a,WithLp.toLp 2 b)‖^2 := by
  rw [h, WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  rfl


theorem minus_source (a : MinusSourceCore S R1 F) :
    ‖(P0).J ((P0).src a)‖ = ‖sourceInsertionAt S hS R1 F 0 a‖ := by
  have h := value_norm_sq (A0) (C0) a
  have g := tuple_eq (originalOrderedCoreMap S hS 1 0 R1 a.1)
    (fun i => (F i).sourceInsertion 0 (a.2 i)) (zero_source x d n S hS R1 D0 a.1)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  k036_done h.trans g


theorem minus_target (a : MinusTargetCore S hS R0 Ra F) :
    ‖(P0).tgt a‖ = ‖targetInsertionAt S hS F 0 R0 Ra R2 a‖ := by
  have h := triple_norm_sq (A0).tgt (fun i => ((C0) i).tgt) a
  have g := tuple_eq (completionInsertion S hS 0 R0 Ra R2 (hodge S hS) a.1)
    (fun i => (F i).targetInsertion 0 (a.2 i)) (zero_target x d n S hS R0 Ra R2 a.1)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  k036_done h.trans g

#print axioms minus_source
#print axioms minus_target
end Knot036.Neck
end
