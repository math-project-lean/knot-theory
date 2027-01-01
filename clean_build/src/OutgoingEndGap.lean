import K036ExplicitApplication
import RegularEndExtension
import CapGMatch
import EndZone
import RetainedEndIntegral
import CapClosedIntegral
import CapCylinderIntegral
import PhysicalEscapes
import OutgoingEndpointSymbol
import K036GapIncoming
import K036GapOutgoing
import PhysicalSeven
import PhysicalBoth
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 12288
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 420000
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

local notation "rate" => effectiveRate (reducible:=fun _ => True) (delta:=S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "C" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=μ₀) (pos:=pos) (hReduction:=hR)
local notation "D" => P043N01ActualChannels.cylinders (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (hphi:=hphi) (mu:=μ₀)
local notation "capBL" => P053N12OriginalActualDifferentials.capLaws
  x d n S hS hAb anchor hn w D26 (reducible := fun _ => True) μ₀
local notation "closedBL" => P053N12OriginalActualDifferentials.closedLaws
  x d n S hS hAb pos anchor hn w hR hphi μ₀
local notation "cylBL" => P053N12OriginalActualDifferentials.cylinderLaws
  x d n S hS hAb anchor hn w D26 hphi μ₀
local notation "A" => Retained.piece x d n S hS hphi R0 R1 Ra R2 D0 hD
local notation "B" => NativeGraph.piece C closedBL
local notation "Cyl" => (fun s : Bool => NativeGraph.piece (D s) (cylBL s))

open P043OriginalProductOrders
attribute [local instance] zeroGroup minusGroup



open Function

local notation "H₁" => P043OriginalOutgoingPhysicalForward.targetLinear x d n S hS hAb pos anchor hn w D26 Ra R2 R0 (rate true) (-rate true)

open Knot036.Atlas
local notation "Ho" => P043OriginalOutgoingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 (rate true) (-rate true)
local notation "mA" => retainedMass x d n S hS anchor hn w R1


open P043RotationPhysicalCutoff P043OriginalPhysicalEndEnergy
open GG39bOriginalNative GG39bOriginalTails GG39bOriginalNativeProduct
open P053N12OriginalChannelDifferential P043ChannelMeasureTransport Knot036.Cutoff
open Geometry.GG41Original Geometry.GG41Product
open KnotHolonomy.Dots.Development.ImmersedCobordism
local notation "QZ" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 (rate true) (-(rate true))
local notation "τ" => rate true
local notation "op" => KnotHolonomy.P036OriginalDifferentialCore.operatorCore S hS R0 R1 R2 Ra (originalBaseWeight S hphi)
local notation "π₀" => P043PhysicalCylinderProjection.Outgoing.projection x d n
local notation "ζ" => P043GlobalOutgoingOriginalEnergy.clampedPoint x d n S
local notation "E₀" => P043OriginalEnergyReadback.energy S hS R1 0
local notation "f" => fA x d n S hn anchor w.B
local notation "inc" => P043GlobalPhysicalEndIntegral.inclusion
local notation "act" => P043OriginalOutgoingCylinderTensor.active x d n
open KnotHolonomy.ContractRevision20261109.SourceCapFilledHausdorff P037ActualNative
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "cyl" => P043OutgoingCylinderAtlas.oldCharts x d n hn

private theorem outgoing_extend (E : UnitS3 × ℝ → ℝ) (hE : Continuous E)
    (a : OriginalCore S 1 R1) (c : ℝ) (hc : 0 ≤ c)
    (hzero : ∀ p, (p : UnitS3 × ℝ).2 ≤ 1 → E p = 0)
    (hpoint : ∀ q : OutgoingCylinder x d n, q ∈ act → 1 < q.2 → E (π₀ q) ≤ c * (f (ζ q) * E₀ a (ζ q))) :
    ∀ p : UnitS3 × Completion.PositiveTime, E (inc p) ≤
      c * (f (physicalEndPoint S true p) * E₀ a (physicalEndPoint S true p)) := by
  let e := fun q : Completion.Ambient d.disk => c * (f q * E₀ a q)
  have hf : Continuous f :=
    entryF_smooth.continuous.comp
      (GG39bOriginalNative.originalCutoff_continuous x d n S hn w.B.D
        (sameBandLevels x d n S hn anchor w.B))
  have he : Continuous e :=
    continuous_const.mul (hf.mul (P043OriginalEnergyReadback.energy_spec S hS R1 0 a).1)
  intro p
  by_cases h : 1 < p.2.val
  · k036_done outgoing_regular_end x d n S hn hS anchor w E e hE he hpoint p h
  exact (hzero (inc p) (le_of_not_gt h)).trans_le (mul_nonneg hc (mul_nonneg
    (Knot036.Quadrant.original x d n S hn anchor w.B _).1.1
    (P043OriginalEnergyReadback.energy_nonneg S hS R1 0 a _)))

private theorem outgoing_switch {x y u t v w c : ℝ} (h : x ≤ c * (u * v))
    (hxy : x = y) (hut : u = t) (hvw : v = w) : y ≤ c * (t * w) := by
  rw [← hxy,← hut,← hvw]; exact h


theorem outgoing_end_gap : GapBound (A) ((Cyl) true) (runLinear (Ho)) (runLinear (H₁)) (mA) := by
  have bound := (outgoing_controls x d n S hS hAb anchor hn w D26 hphi).2
  refine Exists.elim bound ?_
  intro c hb
  have hc := hb.1
  have hpt := hb.2
  refine ⟨c,hc,?_⟩
  intro a
  let u := k036_call (runLinear (op)) [a]
  let v := k036_call (runLinear (Ho)) [a]
  let t : (QZ).TargetCore :=
    (k036_call (runLinear (nativeCore (QZ) (cylBL true))) [v]) -
      (k036_call (runLinear (H₁)) [u])
  let E := k036_call (targetEnergy (QZ) 0) [t]
  have hzero := k036_call (Knot036.Atlas.Outgoing.retained_gap_outside
    x d n hn S hS hAb anchor D26 pos w R1 R0 Ra R2 (τ)) [cylBL true,a,u]
  have hsymbol := k036_call (Knot036.Atlas.Outgoing.endpoint_symbol
    x d n hn S hS hAb anchor D26 pos w R1 R0 Ra R2 hphi) [cylBL true,a]
  have hp : ∀ q : OutgoingCylinder x d n, q ∈ act → 1 < q.2 → E (π₀ q) ≤ c * (f (ζ q) * E₀ a (ζ q)) := by
    intro q hq ht
    obtain ⟨j,z,h₀,hz,hp,hU,hy⟩ := Knot036.Back.Outgoing.regular_zone x d n hn S hS anchor w q hq ht
    let p := (cyl j.1).symm z
    have hsym := k036_call (hsymbol) [j,z,h₀,z,hz,hU]
    let r := (P043OriginalOutgoingCylinderRegular.physicalPoint x d n S (cyl j.1) z h₀ z).val
    have hbound := k036_call (hpt) [t,π₀ p,E₀ a r,hsym]
    have hmatch := k036_call (Knot036.Back.Outgoing.regular_f_match x d n hn S anchor w) [j.1,z,h₀,z,hU]
    have hread := outgoing_f_physical x d n S hn anchor w.B p
    have h₁ := congrArg (fun u => E (π₀ u)) hp
    have h₂ := hread.symm.trans (hmatch.trans (congrArg (f) hy))
    have h₃ := congrArg ((E₀) a) hy
    k036_done outgoing_switch hbound h₁ h₂ h₃
  have hi := k036_call (outgoing_extend x d n S hS anchor hn w R1)
    [E,k036_call (targetEnergy_continuous (QZ) 0) [t],a,c,hc,hzero,hp]
  k036_bind (retained_outgoing_integral x d n S hS hAb anchor hn w D26 R1 (τ) (-(τ))) from_slots
    [a,t,c,hc,hzero,hi]

#print axioms outgoing_end_gap
end Knot036.Neck
end
