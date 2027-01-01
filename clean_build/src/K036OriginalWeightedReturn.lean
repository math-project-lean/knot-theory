import K036DeepInput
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
local notation "PI" => P043OriginalIncomingInverseGeometry.posting n x d S
local notation "PO" => P043OriginalOutgoingInverseGeometry.posting x d n S
local notation "g" => gA x d n S hn anchor w.B

theorem g_return (s : OriginalCore S 1 R1) (p : Complement S.completion) (v : Fin 1→Model 4) :
    physicalTensor S R1 (Ai (Di s)+Ao (Do s)) p v=g p.val^2 • physicalTensor S R1 s p v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hSum := DFunLike.congr_fun (congrFun
    ((physicalTensorLinear S R1).map_add (Ai (Di s)) (Ao (Do s))) p) v
  let P := fun y : Complement S.completion =>
    physicalTensor S R1 (Ai (Di s)) y v + physicalTensor S R1 (Ao (Do s)) y v =
    g y.val^2 • physicalTensor S R1 s y v
  suffices hp : P p by exact hSum.trans hp
  by_cases hi : p∈range PI
  · let q := hi.choose
    refine Eq.mp (congrArg P hi.choose_spec) ?_
    have ho : PI q∉range PO :=
      fun h => Set.disjoint_left.mp (ranges_disjoint x d n S) (mem_range_self q) h
    have hIncoming := P043OriginalIncomingSourceRoundtrip.inverse_forward_deep
      x d n S hS hAb pos anchor hR tau hn w D26 R1 di mi s q v
    have hOutgoing := (DFunLike.congr_fun
      (P043OriginalOutgoingSourceRoundtrip.inverse_forward_outside
        x d n S hS hAb pos anchor hn w D26 R1 dout mout s (PI q) ho) v).trans
      (ContinuousMultilinearMap.zero_apply v)
    have hWeight := congrArg (fun c : ℝ => c^2 • physicalTensor S R1 s (PI q) v)
      (incoming_g_at_posting x d n S hn anchor w.B q)
    exact (congrArg₂ (fun a b => a+b) hIncoming hOutgoing).trans
      ((add_zero _).trans hWeight)
  · by_cases ho : p∈range PO
    · let q := ho.choose
      refine Eq.mp (congrArg P ho.choose_spec) ?_
      have hi : PO q∉range PI :=
        fun h => Set.disjoint_left.mp (ranges_disjoint x d n S) h (mem_range_self q)
      have hIncoming := (DFunLike.congr_fun
        (P043OriginalIncomingSourceRoundtrip.inverse_forward_outside
          x d n S hS hAb pos anchor hR tau hn w D26 R1 di mi s (PO q) hi) v).trans
        (ContinuousMultilinearMap.zero_apply v)
      have hOutgoing := P043OriginalOutgoingSourceRoundtrip.inverse_forward_deep
        x d n S hS hAb pos anchor hn w D26 R1 dout mout s q v
      have hWeight := congrArg (fun c : ℝ => c^2 • physicalTensor S R1 s (PO q) v)
        (outgoing_g_at_posting x d n S hn anchor w.B q)
      exact (congrArg₂ (fun a b => a+b) hIncoming hOutgoing).trans
        ((zero_add _).trans hWeight)
    · have hIncoming := (DFunLike.congr_fun
        (P043OriginalIncomingSourceRoundtrip.inverse_forward_outside
          x d n S hS hAb pos anchor hR tau hn w D26 R1 di mi s p hi) v).trans
        (ContinuousMultilinearMap.zero_apply v)
      have hOutgoing := (DFunLike.congr_fun
        (P043OriginalOutgoingSourceRoundtrip.inverse_forward_outside
          x d n S hS hAb pos anchor hn w D26 R1 dout mout s p ho) v).trans
        (ContinuousMultilinearMap.zero_apply v)
      have hg := g_zero_outside x d n S hn anchor w.B p hi ho
      have hg2 : g p.val^2=0 := (congrArg (fun c : ℝ => c^2) hg).trans (by norm_num)
      have hWeight := (congrArg (fun c : ℝ => c • physicalTensor S R1 s p v) hg2).trans
        (zero_smul ℝ (physicalTensor S R1 s p v))
      exact (congrArg₂ (fun a b => a+b) hIncoming hOutgoing).trans
        ((add_zero _).trans hWeight.symm)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalDiagonal

end
end SourceAssemblyPart2
end K036ReusedSlice1
