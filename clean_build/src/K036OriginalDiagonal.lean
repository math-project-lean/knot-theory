import K036OriginalWeightedReturn
import K036LocalPhysicalSquare
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000

section K036ReusedSlice1
/-! Original helper P043RotationOriginalDiagonal; exact post-import bytes follow. -/
section SourceAssemblyPart2

/-! The complete original-source diagonal of Rinv R. Its three concrete
return columns sum to the identity on the whole original native core. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalDiagonal
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre
open P037OriginalFlat P037ActualNative P043RotationPhysicalCutoff
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary P043RotationOriginalEndPartition
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) (di mi dout mout : ℝ)
local notation "Ai" => P043OriginalIncomingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 di mi
local notation "Di" => P043OriginalIncomingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 di mi
local notation "Ao" => P043OriginalOutgoingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 dout mout
local notation "Do" => P043OriginalOutgoingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 dout mout
local notation "Af" => P043RotationCompactToOriginal.linear x d n S hS hAb anchor hn w pos hR R1
local notation "Cf" => P043RotationCompactOriginal.linear x d n S hn anchor w hS hAb pos hR R1
local notation "g" => gA x d n S hn anchor w.B

private theorem of_component_weights (s left right : OriginalCore S 1 R1)
    (hleft : ∀ (p : Complement S.completion) (v : Fin 1→Model 4),
      physicalTensor S R1 left p v = (fA x d n S hn anchor w.B p.val)^2 • physicalTensor S R1 s p v)
    (hright : ∀ (p : Complement S.completion) (v : Fin 1→Model 4),
      physicalTensor S R1 right p v = (g p.val)^2 • physicalTensor S R1 s p v) : left + right = s := by
  refine KnotHolonomy.P043RotationOriginalCoreExt.physicalTensor_injective S R1 ?_
  funext p
  refine ContinuousMultilinearMap.ext ?_
  intro v
  have hSum := DFunLike.congr_fun (congrFun
    ((physicalTensorLinear S R1).map_add left right) p) v
  have hF := hleft p v
  have hG := hright p v
  let weightF := fA x d n S hn anchor w.B p.val
  let weightG := g p.val
  let value := physicalTensor S R1 s p v
  have hScale := (add_smul (weightF^2) (weightG^2) value).symm.trans
    ((congrArg (fun c : ℝ => c • value) (original_circle x d n S hn anchor w.B p.val)).trans
      (one_smul ℝ value))
  p053_kernel_application (hSum.trans ((congrArg₂ (fun a b => a+b) hF hG).trans hScale)) []

theorem diagonal (s : OriginalCore S 1 R1) : Af (Cf s)+(Ai (Di s)+Ao (Do s))=s := by
  p053_kernel_application (of_component_weights x d n S anchor hn w R1 s)
    [(Af (Cf s)), (Ai (Di s)+Ao (Do s)),
     P043RotationCompactOriginalRoundtrip.physical_square x d n S hS hAb anchor hn w pos hR R1 s,
     g_return x d n S hS hAb pos anchor hR tau hn w D26 R1 di mi dout mout s]

#print axioms g_return
#print axioms diagonal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalDiagonal

end
end SourceAssemblyPart2
end K036ReusedSlice1
