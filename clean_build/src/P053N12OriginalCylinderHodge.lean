import P053N12OriginalCylinderCoreEquiv
import P053N12OriginalIncomingCylinderChannel
import P053N12OriginalOutgoingCylinderChannel
import P053E29OriginalCylinderMetricReadback
import P053E29GenuineNormSpec
import P053RefinedHodgeForward
import P053ProductUnrefineHodge
set_option linter.unusedSectionVars false
set_option quotPrecheck false

/-! Concrete original cylinder Hodge binding. Raw genuine self-dual
cores are sent through the actual orientation refinement, all-centre
chart restriction and signed quotient descent. The actual original
Hodge fields are identified from their constructors. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalCylinderHodge
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product
open P037NativeAtlas P037OriginalFlat P037ActualNative P037ProductCalibration
open NativeFiniteJets NativeTargetJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) [NeZero n]
  (hAb : AbelianBoundary S) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "std" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

namespace Incoming
local notation "oldC" => P043IncomingCylinderAtlas.oldCharts
local notation "oldCover" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "F" => incomingCylinderFiniteDiffeomorph n
local notation "z0" => P043PhysicalCylinderProjection.Incoming.action_zero n
local notation "za" => P043PhysicalCylinderProjection.Incoming.action_add n
local notation "zo" => P043PhysicalCylinderProjection.Incoming.orbit_type n
local notation "C" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor G D26 delta mu
local notation "Hraw" => P053E29Cap.originalHodgeTwo x d S hS hAb anchor hn G .incomingCylinder
local notation "Hplus" => P053ProductNativePackets.incomingHodge x d n hn S hS hAb anchor
local notation "RawSD" => P053E29Cap.signedSelfDual x d S hS hAb anchor D26 hn G .incomingCylinder Hraw
local notation "PhysicalSD" => ActualNativeCores.selfDualSubmodule
  (C).atlas (C).colour (C).adjoint (C).alternating2 (C).hodge
local notation "E" => P053N12OriginalCylinderCoreEquiv.Incoming.equivalence x d n hn S hS hAb anchor G D26 2
local notation "refine" => P053RefinedCore.refineCore x d S hS hAb anchor SphereTimeModel
  incomingCylinderChartE4 incomingCylinderCharts_cover incomingCylinderData 2

theorem physical_hodge (p : P043IncomingCylinderAtlas.ChartIndex) (z : NativeE 4) (T : NativeAlternating 4 2 V) :
    (C).hodge.star p z T = (Hplus).star p.1 z T := by
  exact (P053E29OriginalCylinderMetricReadback.Incoming.hodge_field
    x d n hn S hS anchor G hAb p z T).trans
      ((P039ActualCapHodge.nativeData_actual x d S hS hAb anchor
        (P037ProductOriented.incomingCylinderAtlas) (P037ProductOriented.incomingCylinderMetric x d n hn S hS) std p.1 z T).trans
        (P053PositiveFlatHodge.readback x d S hS hAb anchor SphereTimeModel
          oldC oldCover (P037ProductOriented.incomingCylinderMetric x d n hn S hS) p.1 z T).symm)

theorem forward_selfDual (a : RawSD) (p : P043IncomingCylinderAtlas.ChartIndex) (z : NativeE 4)
    (hz : z ∈ (C).atlas.domain p) :
    (C).hodge.star p z ((E a.val).val p z) = (E a.val).val p z := by
  rw [physical_hodge x d n hn S hS hAb anchor G D26 delta mu]
  rw [P053N12OriginalCylinderCoreEquiv.Incoming.forward_value
    x d n hn S hS hAb anchor G D26 2 a.val p z hz]
  apply P053RefinedHodgeForward.refine_selfDual x d S hS hAb anchor SphereTimeModel
    incomingCylinderChartE4 incomingCylinderCharts_cover incomingCylinderData incomingCylinderSign (fun _ _ => rfl)
    (P037CylinderMetric.incomingCylinder x d n hn S hS) a.val.val _ p.1 z
      (P043QuotientAtlasAllRefinement.charts_target_subset SphereTimeModel oldC F z0 za zo p hz)
  intro i y hy
  exact (P053E29Cap.originalHodgeTwo_readback x d S hS hAb anchor hn G .incomingCylinder
    i y _).symm.trans (a.property i y hy)

def forward : RawSD →ₗ[ℝ] PhysicalSD where
  toFun a := ⟨E a.val, forward_selfDual x d n hn S hS hAb anchor G D26 delta mu a⟩
  map_add' a b := Subtype.ext ((E).map_add a.val b.val)
  map_smul' c a := Subtype.ext ((E).map_smul c a.val)

theorem backward_selfDual (a : PhysicalSD) : (E).symm a.val ∈ RawSD := by
  let b := (E).symm a.val
  have hb : ∀ i z, z ∈ (oldC i).target →
      (Hplus).star i z ((refine b.val).val i z) = (refine b.val).val i z := by
    intro i z hz
    let p := P043RotationRestrictedCore.pointIndex SphereTimeModel oldC i z hz
    have hp := P043RotationRestrictedCore.pointIndex_target SphereTimeModel oldC F z0 za zo i z hz
    have hs := a.property p z hp
    rw [physical_hodge x d n hn S hS hAb anchor G D26 delta mu] at hs
    rw [← P053N12OriginalCylinderCoreEquiv.Incoming.inverse_refined_value
      x d n hn S hS hAb anchor G D26 2 a.val p z hp] at hs
    exact hs
  intro i z hz
  have h := P053ProductUnrefineHodge.incoming_unrefine_selfDual
    x d n hn S hS hAb anchor G (refine b.val) hb i z hz
  rw [P053RefinedCore.unrefineLinear_refine] at h
  exact h

def backward : PhysicalSD →ₗ[ℝ] RawSD where
  toFun a := ⟨(E).symm a.val, backward_selfDual x d n hn S hS hAb anchor G D26 delta mu a⟩
  map_add' a b := Subtype.ext ((E).symm.map_add a.val b.val)
  map_smul' c a := Subtype.ext ((E).symm.map_smul c a.val)

def equivalence : RawSD ≃ₗ[ℝ] PhysicalSD where
  __ := forward x d n hn S hS hAb anchor G D26 delta mu
  invFun := backward x d n hn S hS hAb anchor G D26 delta mu
  left_inv a := Subtype.ext ((E).symm_apply_apply a.val)
  right_inv a := Subtype.ext ((E).apply_symm_apply a.val)

#print axioms physical_hodge
#print axioms forward_selfDual
#print axioms backward_selfDual
#print axioms equivalence
end Incoming

namespace Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "oldC" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "oldCover" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "F" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "z0" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "za" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "zo" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn
local notation "C" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor G D26 delta mu
local notation "Hraw" => P053E29Cap.originalHodgeTwo x d S hS hAb anchor hn G .outgoingCylinder
local notation "Hplus" => P053ProductNativePackets.outgoingHodge x d n hn S hS hAb anchor G
local notation "RawSD" => P053E29Cap.signedSelfDual x d S hS hAb anchor D26 hn G .outgoingCylinder Hraw
local notation "PhysicalSD" => ActualNativeCores.selfDualSubmodule
  (C).atlas (C).colour (C).adjoint (C).alternating2 (C).hodge
local notation "E" => P053N12OriginalCylinderCoreEquiv.Outgoing.equivalence x d n hn S hS hAb anchor G D26 2
local notation "refine" => P053RefinedCore.refineCore x d S hS hAb anchor OutgoingNativeProductModel
  (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn) (outgoingCylinderData x d n hn) 2

theorem physical_hodge (p : P043OutgoingCylinderAtlas.ChartIndex x d n hn) (z : NativeE 4) (T : NativeAlternating 4 2 V) :
    (C).hodge.star p z T = (Hplus).star p.1 z T := by
  exact (P053E29OriginalCylinderMetricReadback.Outgoing.hodge_field
    x d n hn S hS anchor G hAb p z T).trans
      ((P039ActualCapHodge.nativeData_actual x d S hS hAb anchor
        (P037ProductOriented.outgoingCylinderAtlas x d n hn) (P037ProductOriented.outgoingCylinderMetric x d n hn S anchor G) std p.1 z T).trans
        (P053PositiveFlatHodge.readback x d S hS hAb anchor OutgoingNativeProductModel
          oldC oldCover (P037ProductOriented.outgoingCylinderMetric x d n hn S anchor G) p.1 z T).symm)

theorem forward_selfDual (a : RawSD) (p : P043OutgoingCylinderAtlas.ChartIndex x d n hn) (z : NativeE 4)
    (hz : z ∈ (C).atlas.domain p) :
    (C).hodge.star p z ((E a.val).val p z) = (E a.val).val p z := by
  rw [physical_hodge x d n hn S hS hAb anchor G D26 delta mu]
  rw [P053N12OriginalCylinderCoreEquiv.Outgoing.forward_value
    x d n hn S hS hAb anchor G D26 2 a.val p z hz]
  apply P053RefinedHodgeForward.refine_selfDual x d S hS hAb anchor OutgoingNativeProductModel
    (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn) (outgoingCylinderData x d n hn) (outgoingCylinderSign x d n hn) (fun _ _ => rfl)
    (P037CylinderMetric.outgoingCylinder x d n hn S anchor G) a.val.val _ p.1 z
      (P043QuotientAtlasAllRefinement.charts_target_subset OutgoingNativeProductModel oldC F z0 za zo p hz)
  intro i y hy
  exact (P053E29Cap.originalHodgeTwo_readback x d S hS hAb anchor hn G .outgoingCylinder
    i y _).symm.trans (a.property i y hy)

def forward : RawSD →ₗ[ℝ] PhysicalSD where
  toFun a := ⟨E a.val, forward_selfDual x d n hn S hS hAb anchor G D26 delta mu a⟩
  map_add' a b := Subtype.ext ((E).map_add a.val b.val)
  map_smul' c a := Subtype.ext ((E).map_smul c a.val)

theorem backward_selfDual (a : PhysicalSD) : (E).symm a.val ∈ RawSD := by
  let b := (E).symm a.val
  have hb : ∀ i z, z ∈ (oldC i).target →
      (Hplus).star i z ((refine b.val).val i z) = (refine b.val).val i z := by
    intro i z hz
    let p := P043RotationRestrictedCore.pointIndex OutgoingNativeProductModel oldC i z hz
    have hp := P043RotationRestrictedCore.pointIndex_target OutgoingNativeProductModel oldC F z0 za zo i z hz
    have hs := a.property p z hp
    rw [physical_hodge x d n hn S hS hAb anchor G D26 delta mu] at hs
    rw [← P053N12OriginalCylinderCoreEquiv.Outgoing.inverse_refined_value
      x d n hn S hS hAb anchor G D26 2 a.val p z hp] at hs
    exact hs
  intro i z hz
  have h := P053ProductUnrefineHodge.outgoing_unrefine_selfDual
    x d n hn S hS hAb anchor G (refine b.val) hb i z hz
  rw [P053RefinedCore.unrefineLinear_refine] at h
  exact h

def backward : PhysicalSD →ₗ[ℝ] RawSD where
  toFun a := ⟨(E).symm a.val, backward_selfDual x d n hn S hS hAb anchor G D26 delta mu a⟩
  map_add' a b := Subtype.ext ((E).symm.map_add a.val b.val)
  map_smul' c a := Subtype.ext ((E).symm.map_smul c a.val)

def equivalence : RawSD ≃ₗ[ℝ] PhysicalSD where
  __ := forward x d n hn S hS hAb anchor G D26 delta mu
  invFun := backward x d n hn S hS hAb anchor G D26 delta mu
  left_inv a := Subtype.ext ((E).symm_apply_apply a.val)
  right_inv a := Subtype.ext ((E).apply_symm_apply a.val)

#print axioms physical_hodge
#print axioms forward_selfDual
#print axioms backward_selfDual
#print axioms equivalence
end Outgoing

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalCylinderHodge
