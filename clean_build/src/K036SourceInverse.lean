import P043GlobalProductBound
import FastScale
import P043OriginalProductOrders
import P043GlobalCapCylinderSourceBound
import K036RetainedActualIntegral
import P043GlobalOriginalForwardEnergyAssembly
import K036SourceCapCore
import P043GlobalRetainedEnergyAssembly
import K036OutgoingInverseBound
import K036OutgoingOriginalBound
import K036CompactIncomingFamilyRead
import K036CompactCapsZeroRead
import P043GlobalCompactCapEnergyAssembly
import K036CapSourceOriginalRead
import K036IncomingCapSquare
import K036OutgoingCapSquare
import K036LocalOutgoingBand
import K036CapTargetBound
import K036IncomingOriginalBound
import P043RotationWholeSourceMaps
set_option linter.unusedSectionVars false
/-! The whole original source rotation on the literal five N01 channels.
Every summand is a concrete native branch map. Both inverse identities
are proved separately from these definitions; no such identity is an input. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 6500000
set_option maxRecDepth 16384
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalActualSourceBounds
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P043RotationWholeSource P043OriginalProductOrders P043GlobalProductBound
open P036OriginalTargetDensity KnotHolonomy.P036OriginalPhysicalFiniteCore
open P037SameWitness P043OriginalProductCores P043NativeChannelCores
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P043OriginalWeight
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
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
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
local notation "A" => OriginalCore S 1 R1
local notation "Caps" => (∀side,(Cap side).SourceCore)
local notation "Cyls" => (∀side,(D side).SourceCore)
local notation "Em" => MinusSourceCore S R1 Cap
local notation "Ep" => PlusSourceCore C D


local notation "Rot" => P043RotationWholeSource.R x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1
local notation "Inv" => P043RotationWholeSource.Rinv x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1

/-- The actual source inverse has a global bound at every finite order. -/
theorem Rinv_bound_at (m : ℕ) :
    ∃B0 : ℝ,0≤B0 ∧ ∀s : Ep,
      ‖sourceInsertionAt S hS R1 Cap m (Inv s)‖≤B0*‖plusSourceInsertion m C D s‖ := by
  let wa := P043GlobalOriginalInverseBound.finite_bound x d n S hn anchor w hS hAb pos hR R1 hphi mu m
  let a : ℝ := wa.choose
  have ha := wa.choose_spec.1
  have hA := wa.choose_spec.2
  let wb := P043GlobalIncomingInverseBound.finite_bound x d n S hn anchor w hS hAb pos hR D26 hphi mu m
  let b : ℝ := wb.choose
  have hb := wb.choose_spec.1
  have hB := wb.choose_spec.2
  let wc := P043GlobalOutgoingInverseBound.finite_bound x d n S hn anchor w hS hAb pos hR D26 hphi mu m
  let c : ℝ := wc.choose
  have hc := wc.choose_spec.1
  have hC := wc.choose_spec.2
  let wi := P043GlobalIncomingInverseOriginalBound.finite_bound x d n S hS hAb pos anchor hR tau hn w D26 (δ false) (mu false) R1 m
  let i : ℝ := wi.choose
  have hi := wi.choose_spec.1
  have hI := wi.choose_spec.2
  let wo := P043GlobalOutgoingInverseOriginalBound.finite_bound x d n S hS hAb pos anchor hn w D26 (δ true) (mu true) R1 m
  let o : ℝ := wo.choose
  have ho := wo.choose_spec.1
  have hO := wo.choose_spec.2
  let wf := P043GlobalCapCylinderSourceBound.Incoming.inverse_bound x d n hn S hS hAb anchor w.B D26
    (δ false) (mu false) (δ false) (mu false) m
  let f : ℝ := wf.choose
  have hf := wf.choose_spec.1
  have hF := wf.choose_spec.2
  let wg := P043GlobalCapCylinderSourceBound.Outgoing.inverse_bound x d n hn S hS hAb anchor w.B D26
    (δ true) (mu true) (δ true) (mu true) m
  let g : ℝ := wg.choose
  have hg := wg.choose_spec.1
  have hG := wg.choose_spec.2
  refine ⟨a+b+c+i+o+f+g,by positivity,?_⟩
  intro s
  let N := ‖plusSourceInsertion m C D s‖
  have h0 : ‖(C).sourceInsertion m s.1‖≤N :=
    tuple_fst_le ((C).sourceInsertion m s.1) (fun side=>(D side).sourceInsertion m (s.2 side))
  have h1 : ‖(D false).sourceInsertion m (s.2 false)‖≤N :=
    tuple_side_le ((C).sourceInsertion m s.1) (fun side=>(D side).sourceInsertion m (s.2 side)) false
  have h2 : ‖(D true).sourceInsertion m (s.2 true)‖≤N :=
    tuple_side_le ((C).sourceInsertion m s.1) (fun side=>(D side).sourceInsertion m (s.2 side)) true

  have hA₀ := k036_scale (hA s.1) by_nonneg ha to_bound h0
  have hI₀ := k036_scale (hI (s.2 false)) by_nonneg hi to_bound h1
  have hO₀ := k036_scale (hO (s.2 true)) by_nonneg ho to_bound h2
  have hB₀ := k036_scale (hB s.1 incomingCenter) by_nonneg hb to_bound h0
  have hC₀ := k036_scale (hC s.1) by_nonneg hc to_bound h0
  have hF₀ := k036_scale (hF (s.2 false)) by_nonneg hf to_bound h1
  have hG₀ := k036_scale (hG (s.2 true)) by_nonneg hg to_bound h2
  have hOrig : ‖originalOrderedCoreMap S hS 1 m R1 (Inv s).1‖≤a*N+i*N+o*N := by
    k036_sub (Knot036.KernelSlots.triple (originalOrderedCoreMap S hS 1 m R1)) using
      (Rinv_original x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1 s)
      and hA₀ and hI₀ and hO₀
  have hBi : ‖(Cap false).sourceInsertion m ((Inv s).2 false)‖≤b*N+f*N := by
    k036_sum (Knot036.KernelSlots.pos (sourceInsertionLinear (Cap false) m)) using
      (Rinv_incoming x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1 s) and hB₀ and hF₀
  have hBo : ‖(Cap true).sourceInsertion m ((Inv s).2 true)‖≤c*N+g*N := by
    k036_sum (Knot036.KernelSlots.pos (sourceInsertionLinear (Cap true) m)) using
      (Rinv_outgoing x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R1 s) and hC₀ and hG₀
  have hsum := tuple_norm_le (originalOrderedCoreMap S hS 1 m R1 (Inv s).1)
    (fun side=>(Cap side).sourceInsertion m ((Inv s).2 side))
  have he : a*N+i*N+o*N + (b*N+f*N) + (c*N+g*N) = (a+b+c+i+o+f+g)*N := by ring
  k036_done (hsum.trans (add_le_add (add_le_add hOrig hBi) hBo)).trans_eq he

#print axioms Rinv_bound_at
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalActualSourceBounds
