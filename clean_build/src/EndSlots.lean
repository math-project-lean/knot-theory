import K036ExplicitApplication
import P043WeightedCapCylinderMatching
import P043WeightedCompactCapGeometry
import PointGap
import K036PhysicalReturn
import AtlasRead

/-! Exact rank-one source and scalar/ordered-two target readings in the
regular charts of the retained ends. -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 11000
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 380000
set_option linter.unusedSectionVars false

open Set Function Filter Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Atlas
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
  SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037OriginalFlat P037ActualNative P037SameWitness P036OriginalTargetDensity
open P043NativeChannelCores P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (pos : PositiveNormalConvention S)
  (w : Paired x d n S hn anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (δ : ℝ)


local notation "Col" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup Col := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ Col := P043InitialFibreInstances.inner x d S hS hAb anchor

private theorem slot_chain {α : Type*} {a b c d e : α}
    (h₁ : b = a) (h₂ : b = c) (h₃ : c = d) (h₄ : d = e) : a = e :=
  h₁.symm.trans (h₂.trans (h₃.trans h₄))

namespace Incoming

variable (hR : ReductionEndCondition S.bundle S.normalReduction) (tau : capAttachmentTimeOpen x d)

local notation "Q" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ (-δ)
local notation "oldC" => P043IncomingCylinderAtlas.oldCharts
local notation "newC" => P043IncomingCylinderAtlas.charts n
local notation "J" => P043IncomingCylinderAtlas.ChartIndex
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor w.B D26
local notation "oldOriginal" => P043OriginalIncomingCylinderCore.core x d n S hS hAb anchor hR tau hn w
local notation "QZ" => P043RotationCylinderRefinementEnergy.Incoming.QuotientCore x d n hn S hS hAb anchor w.B D26
local notation "Zq" => P043CoreCapCylinderIncoming.CylinderCore x d n S hS hAb anchor
local notation "TZ" => P043NativeEnergyIntegration.targetTwo (Q)
local notation "Hs" => P043OriginalIncomingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 δ (-δ)
local notation "Ht" => P043OriginalIncomingPhysicalForward.targetLinear x d n S hS hAb pos anchor hR tau hn w D26 Ra R2 R0 δ (-δ)
local notation "active" => P043OriginalIncomingCylinderTensor.active
local notation "U" => P043GlobalIncomingRegularEnergy.domain
local notation "raw" => P043GlobalIncomingRegularEnergy.raw x d n S hS hAb anchor hR tau
local notation "cutoff" => P043RotationPhysicalCutoff.gCylinder x d n S hn anchor w.B false


private theorem regular_ordered_slot (q : ℕ)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) q)
    (a : OriginalCore S q R) (s : (QZ) q) (hOld : k036_call (P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor w.B D26 (q := q)) [s] = k036_call (P043OriginalIncomingCylinderCore.core x d n S hS hAb anchor hR tau hn w (r := q)) [R, a])
    (j : J) (z₀ : E4) (hp₀ : (oldC j.1).symm z₀ ∈ active)
    (z : E4) (hz : z ∈ (newC j).target) (hReg : z ∈ U j.1 z₀ hp₀) :
    s.val j z = cutoff ((Q).atlas.projection j z) • (k036_call (P043GlobalIncomingRegularEnergy.raw x d n S hS hAb anchor hR tau j.1 z₀ hp₀ (r := q)) [R, a, z]) := by
  have hRef := k036_call (old_read x d n hn S hS hAb anchor w.B D26) [q, s, j, z, hz]
  have hOriginal := congrArg (fun b : (Zq) q => b.val j.1 z) hOld
  have hRaw := k036_call (P043GlobalIncomingOriginalColumnEnergy.regular_read
    x d n S hS hAb anchor hR tau hn w (r := q)) [R, a, j.1, z₀, hp₀, z, hReg]
  have hProj := k036_call (P043IncomingCylinderChannel.original_projection
    x d n hn S hS hAb anchor w.B D26 δ (-δ)) [j, z]
  have hWeight := P043RotationPhysicalCutoff.incoming_g_physical
    x d n S hn anchor w.B ((oldC j.1).symm z)
  have hCoeff := hWeight.trans (congrArg cutoff hProj.symm)
  have hScale := congrArg (fun c : ℝ => c • (k036_call (P043GlobalIncomingRegularEnergy.raw x d n S hS hAb anchor hR tau j.1 z₀ hp₀ (r := q)) [R, a, z])) hCoeff
  k036_done slot_chain hRef hOriginal hRaw hScale


/-- The actual incoming regular source, scalar and ordered two-form slots. -/
theorem regular_slots (a : OriginalCore S 1 R1) (t : Analytic.A07.targetCore S hS R0 Ra)
    (j : J) (z₀ : E4) (hp₀ : (oldC j.1).symm z₀ ∈ active)
    (z : E4) (hz : z ∈ (newC j).target) (hReg : z ∈ U j.1 z₀ hp₀) :
    let r := k036_call (runLinear Hs) [a]
    let u := k036_call (runLinear Ht) [t]
    let c := cutoff ((Q).atlas.projection j z)
    r.val j z = c • (k036_call (P043GlobalIncomingRegularEnergy.raw x d n S hS hAb anchor hR tau j.1 z₀ hp₀ (r := 1)) [R1, a, z]) ∧
      u.1.val j z = c • (k036_call (P043GlobalIncomingRegularEnergy.raw x d n S hS hAb anchor hR tau j.1 z₀ hp₀ (r := 0)) [R0, t.1, z]) ∧
      (k036_call (runLinear TZ) [u.2]).val j z =
        c • (k036_call (P043GlobalIncomingRegularEnergy.raw x d n S hS hAb anchor hR tau j.1 z₀ hp₀ (r := 2)) [R2, (NativeTargetJets.alternatingCoreToOrdered Ra R2 t.2.val), z]) := by
  let r := k036_call (runLinear Hs) [a]
  let u := k036_call (runLinear Ht) [t]
  have hSource := k036_call (P043GlobalIncomingOriginalBound.oldCore_read
    x d n S hS hAb pos anchor hR tau hn w D26 δ (-δ)) [R1, a]
  have hTarget := k036_call (forward_old x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ hR tau) [t]
  refine ⟨?_, ?_, ?_⟩
  · p053_kernel_application (regular_ordered_slot x d n hn S hS hAb anchor D26 w δ hR tau)
      [(1 : ℕ), R1, a, r, hSource, j, z₀, hp₀, z, hz, hReg]
  · p053_kernel_application (regular_ordered_slot x d n hn S hS hAb anchor D26 w δ hR tau)
      [(0 : ℕ), R0, t.1, u.1, hTarget.1, j, z₀, hp₀, z, hz, hReg]
  · p053_kernel_application (regular_ordered_slot x d n hn S hS hAb anchor D26 w δ hR tau)
      [(2 : ℕ), R2, (NativeTargetJets.alternatingCoreToOrdered Ra R2 t.2.val), (k036_call (runLinear TZ) [u.2]), hTarget.2, j, z₀, hp₀, z, hz, hReg]

#print axioms regular_slots

end Incoming

namespace Outgoing

local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

local notation "Q" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ (-δ)
local notation "oldC" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "newC" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "J" => P043OutgoingCylinderAtlas.ChartIndex x d n hn
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor w.B D26
local notation "oldOriginal" => P043OriginalOutgoingCylinderCore.core x d n S hS hAb pos anchor hn w
local notation "QZ" => P043RotationCylinderRefinementEnergy.Outgoing.QuotientCore x d n hn S hS hAb anchor w.B D26
local notation "Zq" => P043CoreCapCylinderOutgoing.CylinderCore x d n S hn hS hAb anchor
local notation "TZ" => P043NativeEnergyIntegration.targetTwo (Q)
local notation "Hs" => P043OriginalOutgoingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 δ (-δ)
local notation "Ht" => P043OriginalOutgoingPhysicalForward.targetLinear x d n S hS hAb pos anchor hn w D26 Ra R2 R0 δ (-δ)
local notation "active" => P043OriginalOutgoingCylinderTensor.active x d n
local notation "U" => P043GlobalOutgoingRegularEnergy.domain x d n hn
local notation "raw" => P043GlobalOutgoingRegularEnergy.raw x d n S hS hAb anchor hn
local notation "cutoff" => P043RotationPhysicalCutoff.gCylinder x d n S hn anchor w.B true


private theorem regular_ordered_slot (q : ℕ)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) q)
    (a : OriginalCore S q R) (s : (QZ) q) (hOld : k036_call (P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor w.B D26 (q := q)) [s] = k036_call (P043OriginalOutgoingCylinderCore.core x d n S hS hAb pos anchor hn w (r := q)) [R, a])
    (j : J) (z₀ : E4) (hp₀ : (oldC j.1).symm z₀ ∈ active)
    (z : E4) (hz : z ∈ (newC j).target) (hReg : z ∈ U j.1 z₀ hp₀) :
    s.val j z = cutoff ((Q).atlas.projection j z) • (k036_call (P043GlobalOutgoingRegularEnergy.raw x d n S hS hAb anchor hn j.1 z₀ hp₀ (r := q)) [R, a, z]) := by
  have hRef := k036_call (old_read x d n hn S hS hAb anchor w.B D26) [q, s, j, z, hz]
  have hOriginal := congrArg (fun b : (Zq) q => b.val j.1 z) hOld
  have hRaw := k036_call (P043GlobalOutgoingOriginalColumnEnergy.regular_read
    x d n S hS hAb pos anchor hn w (r := q)) [R, a, j.1, z₀, hp₀, z, hReg]
  have hProj := k036_call (P043OutgoingCylinderChannel.original_projection
    x d n hn S hS hAb anchor w.B D26 δ (-δ)) [j, z]
  have hWeight := P043RotationPhysicalCutoff.outgoing_g_physical
    x d n S hn anchor w.B ((oldC j.1).symm z)
  have hCoeff := hWeight.trans (congrArg cutoff hProj.symm)
  have hScale := congrArg (fun c : ℝ => c • (k036_call (P043GlobalOutgoingRegularEnergy.raw x d n S hS hAb anchor hn j.1 z₀ hp₀ (r := q)) [R, a, z])) hCoeff
  k036_done slot_chain hRef hOriginal hRaw hScale


/-- The actual outgoing regular source, scalar and ordered two-form slots. -/
theorem regular_slots (a : OriginalCore S 1 R1) (t : Analytic.A07.targetCore S hS R0 Ra)
    (j : J) (z₀ : E4) (hp₀ : (oldC j.1).symm z₀ ∈ active)
    (z : E4) (hz : z ∈ (newC j).target) (hReg : z ∈ U j.1 z₀ hp₀) :
    let r := k036_call (runLinear Hs) [a]
    let u := k036_call (runLinear Ht) [t]
    let c := cutoff ((Q).atlas.projection j z)
    r.val j z = c • (k036_call (P043GlobalOutgoingRegularEnergy.raw x d n S hS hAb anchor hn j.1 z₀ hp₀ (r := 1)) [R1, a, z]) ∧
      u.1.val j z = c • (k036_call (P043GlobalOutgoingRegularEnergy.raw x d n S hS hAb anchor hn j.1 z₀ hp₀ (r := 0)) [R0, t.1, z]) ∧
      (k036_call (runLinear TZ) [u.2]).val j z =
        c • (k036_call (P043GlobalOutgoingRegularEnergy.raw x d n S hS hAb anchor hn j.1 z₀ hp₀ (r := 2)) [R2, (NativeTargetJets.alternatingCoreToOrdered Ra R2 t.2.val), z]) := by
  let r := k036_call (runLinear Hs) [a]
  let u := k036_call (runLinear Ht) [t]
  have hSource := k036_call (P043GlobalOutgoingOriginalBound.oldCore_read
    x d n S hS hAb pos anchor hn w D26 δ (-δ)) [R1, a]
  have hTarget := k036_call (forward_old x d n hn S hS hAb anchor D26 pos w R0 Ra R2 δ) [t]
  refine ⟨?_, ?_, ?_⟩
  · p053_kernel_application (regular_ordered_slot x d n hn S hS hAb anchor D26 pos w δ)
      [(1 : ℕ), R1, a, r, hSource, j, z₀, hp₀, z, hz, hReg]
  · p053_kernel_application (regular_ordered_slot x d n hn S hS hAb anchor D26 pos w δ)
      [(0 : ℕ), R0, t.1, u.1, hTarget.1, j, z₀, hp₀, z, hz, hReg]
  · p053_kernel_application (regular_ordered_slot x d n hn S hS hAb anchor D26 pos w δ)
      [(2 : ℕ), R2, (NativeTargetJets.alternatingCoreToOrdered Ra R2 t.2.val), (k036_call (runLinear TZ) [u.2]), hTarget.2, j, z₀, hp₀, z, hz, hReg]

#print axioms regular_slots

end Outgoing


end Knot036.Atlas
end
