import P043GlobalProductBound
import FastScale
import P043OriginalProductOrders
import P043GlobalRetainedIndependentEnergyTail
import P043GlobalOriginalForwardEnergyAssembly
import P043GlobalRetainedEnergyAssembly
import K036OutgoingInverseBound
import P043GlobalCompactCapEnergyAssembly
import K036CapTargetBound
import K036IncomingNativeBand
import K036CapSourceBound
import K036TargetReadbacks

set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
/-! The actual genuine scalar plus self-dual-two forward rotation on the
literal five original channels. The target inverse belongs to P049. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 7900000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 16384
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalActualTargetBounds
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P043RotationWholeTarget P043OriginalProductOrders P043GlobalProductBound
open KnotHolonomy.P036OriginalTargetSpace
open P037SameWitness P043OriginalProductCores P043NativeChannelCores
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData KnotHolonomy.P043OriginalWeight
section
universe v z
variable (H : P036OriginalTargetDensity.OriginalNativeAnalyticChannel.{v,z}) (m : ℕ)

private theorem positive_pair (u x y : H.TargetCore) (a b : ℝ)
    (he : u = x+y) (hx : ‖H.targetInsertion m x‖ ≤ a) (hy : ‖H.targetInsertion m y‖ ≤ b) :
    ‖H.targetInsertion m u‖ ≤ a+b := by
  have heq : H.targetInsertion m u = H.targetInsertion m x + H.targetInsertion m y := by
    rw [he]
    exact (targetInsertionLinear H m).map_add x y
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hx hy)

private theorem negative_pair (u x y : H.TargetCore) (a b : ℝ)
    (he : u = -x+y) (hx : ‖H.targetInsertion m x‖ ≤ a) (hy : ‖H.targetInsertion m y‖ ≤ b) :
    ‖H.targetInsertion m u‖ ≤ a+b := by
  have hneg : H.targetInsertion m (-x) = - H.targetInsertion m x := by
    exact map_neg (targetInsertionLinear H m) x
  refine positive_pair H m u (-x) y a b he ?_ hy
  rw [hneg,norm_neg]
  exact hx
end
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (D26 : GG26Data x d S hS hAb anchor)
  {reducible : Bool→Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool→ℝ)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=reducible) (mu:=mu)
local notation "C" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=mu) (pos:=pos) (hReduction:=hR)
local notation "D" => P043N01ActualChannels.cylinders (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (hphi:=hphi) (mu:=mu)
local notation "δ" => effectiveRate (reducible:=reducible) (delta:=S.delta)
local notation "A" => (OriginalCore S 0 R0×SelfDualCore S hS Ra)
local notation "Caps" => (∀side,(Cap side).TargetCore)
local notation "Fm" => MinusTargetCore S hS R0 Ra Cap
local notation "Fp" => PlusTargetCore C D

local notation "Rot" => P043RotationWholeTarget.R_F x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R0 Ra R2

local notation "InputNorm" => (fun (m : ℕ) (s : Fm) =>
  ‖targetInsertionAt S hS Cap m R0 Ra R2 s‖)
local notation "CompactNorm" => (fun (m : ℕ) (s : Fm) =>
  ‖(C).targetInsertion m (Rot s).1‖)
local notation "IncomingNorm" => (fun (m : ℕ) (s : Fm) =>
  ‖(D false).targetInsertion m ((Rot s).2 false)‖)
local notation "OutgoingNorm" => (fun (m : ℕ) (s : Fm) =>
  ‖(D true).targetInsertion m ((Rot s).2 true)‖)


private theorem target_input_components (m : ℕ) (s : Fm) :
    ‖completionInsertion S hS m R0 Ra R2 (hodge S hS) s.1‖ ≤ InputNorm m s ∧
    ‖(Cap false).targetInsertion m (s.2 false)‖ ≤ InputNorm m s ∧
    ‖(Cap true).targetInsertion m (s.2 true)‖ ≤ InputNorm m s := by
  let a := completionInsertion S hS m R0 Ra R2 (hodge S hS) s.1
  let b := fun side => (Cap side).targetInsertion m (s.2 side)
  exact ⟨tuple_fst_le a b, tuple_side_le a b false, tuple_side_le a b true⟩


/-- A bound for the literal whole genuine R_F at every finite order, in the original
genuine target product. Every column bound is constructed from actual
finite cutoff jets, physical measures and core maps. -/
theorem R_F_bound_at (m : ℕ) :
    ∃B0 : ℝ,0≤B0 ∧ ∀s : Fm,
      ‖plusTargetInsertion m C D (Rot s)‖≤B0*‖targetInsertionAt S hS Cap m R0 Ra R2 s‖ := by
  let wa := P043GlobalCompactTargetBound.finite_bound_at x d n S hn anchor w hS hAb pos hR R0 Ra R2 hphi mu m
  let a : ℝ := wa.choose
  have ha := wa.choose_spec.1
  have hA := wa.choose_spec.2
  let wb := P043GlobalCompactCapsTargetBound.finite_bound x d n S hn anchor w hS hAb pos hR D26 hphi mu m
  let b : ℝ := wb.choose
  have hb := wb.choose_spec.1
  have hB := wb.choose_spec.2
  let wi := P043GlobalIncomingOriginalTargetBound.finite_bound_at
    x d n S hS hAb pos anchor hR tau hn w D26 (δ false) (mu false) R0 Ra R2 m
  let i : ℝ := wi.choose
  have hi := wi.choose_spec.1
  have hI := wi.choose_spec.2
  let wf := P043GlobalCapCylinderTargetBound.Incoming.finite_bound
    x d n hn S hS hAb anchor w.B D26 (δ false) (mu false) (δ false) (mu false) m
  let f : ℝ := wf.choose
  have hf := wf.choose_spec.1
  have hF := wf.choose_spec.2
  let wo := P043GlobalOutgoingOriginalTargetBound.finite_bound_at
    x d n S hS hAb pos anchor hn w D26 (δ true) (mu true) R0 Ra R2 m
  let o : ℝ := wo.choose
  have ho := wo.choose_spec.1
  have hO := wo.choose_spec.2
  let wg := P043GlobalCapCylinderTargetBound.Outgoing.finite_bound
    x d n hn S hS hAb anchor w.B D26 (δ true) (mu true) (δ true) (mu true) m
  let g : ℝ := wg.choose
  have hg := wg.choose_spec.1
  have hG := wg.choose_spec.2
  refine ⟨a+2*b+i+o+f+g,by positivity,?_⟩
  intro s
  let N := InputNorm m s
  let comp := target_input_components x d n S hS hAb anchor hn w D26 (reducible := reducible) mu R0 Ra R2 m s
  have h0 := comp.1
  have h1 := comp.2.1
  have h2 := comp.2.2
  have hA0 := k036_scale (hA s.1) by_nonneg ha to_bound h0
  have hB0 := k036_scale (hB (s.2 false) (s.2 true)) by_nonneg hb to_bound (add_le_add h1 h2)
  have hI0 := k036_scale (hI s.1) by_nonneg hi to_bound h0
  have hO0 := k036_scale (hO s.1) by_nonneg ho to_bound h0
  have hF0 := k036_scale (hF (s.2 false)) by_nonneg hf to_bound h1
  have hG0 := k036_scale (hG (s.2 true)) by_nonneg hg to_bound h2
  have hC : CompactNorm m s ≤ a*N+b*(N+N) := by
    p053_kernel_application (positive_pair C m)
      [(Rot s).1,
       (P043RotationCompactOriginalTarget.linear x d n S hS hAb anchor hn w pos hR R0 Ra R2) s.1,
       (P043RotationCompactCapsTarget.linear x d n S hS hAb anchor hn w pos hR D26
         (δ false) (mu false) (δ true) (mu true)) (s.2 false, s.2 true),
       a*N, b*(N+N), R_F_compact x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R0 Ra R2 s, hA0, hB0]
  have hZi : IncomingNorm m s ≤ i*N+f*N := by
    p053_kernel_application (negative_pair (D false) m)
      [(Rot s).2 false,
       (P043OriginalIncomingPhysicalForward.targetLinear x d n S hS hAb pos anchor hR tau hn w D26
         Ra R2 R0 (δ false) (mu false)) s.1,
       (P043CoreCapCylinderPhysicalTarget.Incoming.toCylinder x d n hn S hS hAb anchor w.B D26
         (δ false) (mu false) (δ false) (mu false)) (s.2 false),
       i*N, f*N, R_F_incoming x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R0 Ra R2 s, hI0, hF0]
  have hZo : OutgoingNorm m s ≤ o*N+g*N := by
    p053_kernel_application (negative_pair (D true) m)
      [(Rot s).2 true,
       (P043OriginalOutgoingPhysicalForward.targetLinear x d n S hS hAb pos anchor hn w D26
         Ra R2 R0 (δ true) (mu true)) s.1,
       (P043CoreCapCylinderPhysicalTarget.Outgoing.toCylinder x d n hn S hS hAb anchor w.B D26
         (δ true) (mu true) (δ true) (mu true)) (s.2 true),
       o*N, g*N, R_F_outgoing x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R0 Ra R2 s, hO0, hG0]
  have hsum := tuple_norm_le ((C).targetInsertion m (Rot s).1)
    (fun side=>(D side).targetInsertion m ((Rot s).2 side))
  have he : (a*N+b*(N+N)) + (i*N+f*N) + (o*N+g*N) = (a+2*b+i+o+f+g)*N := by ring
  k036_done (hsum.trans (add_le_add (add_le_add hC hZi) hZo)).trans_eq he

#print axioms R_F_bound_at
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalActualTargetBounds
