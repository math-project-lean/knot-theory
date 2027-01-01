import K036CapSquareReads
import NativePack
import CapsFromCylinder

/-! Ordered roundtrips for the original physical cap and cylinder targets. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 12288

open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace Knot036.Back

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P043RotationNativeCoordinates
open P043CoreCapCylinderRefinementTarget P043CoreCapCylinderAlternatingTransport Knot036.Atlas

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
  (δ : ℝ)

namespace Incoming

local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C₀" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cv₀" => P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "Dc" => P043IncomingPhysicalAtlas.cover x d n

local notation "IZ" => SphereTimeModel
local notation "Z" => P043IncomingCylinderAtlas.oldCharts
local notation "zcv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "G" => incomingCylinderFiniteDiffeomorph n
local notation "h0" => P043PhysicalCylinderProjection.Incoming.action_zero n
local notation "ha" => P043PhysicalCylinderProjection.Incoming.action_add n
local notation "ht" => P043PhysicalCylinderProjection.Incoming.orbit_type n
local notation "Dz" => P043IncomingCylinderAtlas.coverData n x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "zg₀" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "zg₁" => P043PhysicalCylinderMetric.Incoming.metric x d n hn S hS anchor B
local notation "NU" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "ZU" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "oldN" => P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor B D26

local notation "NV" => P039ActualCapChannel.Incoming.channel x d n hn S hS hAb anchor B δ
local notation "ZV" => P043N01CylinderChannels.Incoming.channel x d n hn S hS hAb anchor B δ (-δ)
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor B D26
local notation "K" => P043CoreCapCylinderPhysicalTarget.Incoming.toCylinder x d n hn S hS hAb anchor B D26 δ (-δ) δ (-δ)
local notation "J" => fromCylinder x d n hn S hS hAb anchor B D26 δ
local notation "scatter" => P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor B
local notation "gather" => P043CoreCapCylinderIncoming.toCap x d n S hn hS hAb anchor B
local notation "Lift" => P043CoreCapCylinderPhysicalTarget.Incoming.capLift x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "Forward" => P043CoreCapCylinderPhysicalTarget.Incoming.nativeForward x d n hn S hS hAb anchor B D26 δ (-δ) δ (-δ)
local notation "BackN" => nativeBack x d n hn S hS hAb anchor B D26 δ
local notation "backLinear" => (toCap x d n hn S hS hAb anchor B δ δ (-δ)).comp (liftCylinder x d n hn S hS hAb anchor B D26 δ)
local notation "Zord" => P043NativeEnergyIntegration.targetTwo (ZU)
local notation "Nord" => P043NativeEnergyIntegration.targetTwo (NU)
local notation "NVord" => P043NativeEnergyIntegration.targetTwo (NV)
local notation "ZVord" => P043NativeEnergyIntegration.targetTwo (ZV)


private theorem capLift_read (s : (NU).TargetCore) :
    let l := runLinear Lift s
    l.1 = oldN s.1 ∧ NVord l.2 = oldN (Nord s.2) := by
  letI := CS
  refine ⟨rfl, ?_⟩
  k036_done P043CoreCapCylinderGlobalTarget.two_inclusion x d S hS hAb anchor D26
    (𝓡 4) C₀ cal cv₀ L Dc s.2.val


/-- The two ordered components of the original physical forward cap map. -/
theorem toCylinder_read (s : (NU).TargetCore) :
    let z := runLinear K s
    oldZ z.1 = runLinear (scatter 0) (oldN s.1) ∧
      oldZ (Zord z.2) = runLinear (scatter 2) (oldN (Nord s.2)) := by
  let p := runLinear Lift s
  let z := runLinear K s
  let z₀ := runLinear Forward s
  have hDown : oldZ z.1 = z₀.1 ∧ oldZ (Zord z.2) = ZVord z₀.2 := by
    k036_done Knot036.Back.Local.down_target_cancel x d S hS hAb anchor D26
      IZ Z zcv G h0 ha ht Dz zg₀ zg₁ (fun _ _ => rfl) z₀
      (P043CoreCapCylinderPhysicalTarget.Incoming.forward_scalar_signed x d n hn S hS hAb anchor B D26 δ (-δ) δ (-δ) s)
      (P043CoreCapCylinderPhysicalTarget.Incoming.forward_two_signed x d n hn S hS hAb anchor B D26 δ (-δ) δ (-δ) s)
  have h₀ : z₀.1 = runLinear (scatter 0) p.1 := by
    k036_done P043CoreCapCylinderNativeTarget.Incoming.scalar_read x d n hn S hS hAb anchor B δ δ (-δ) p
  have h₂ : ZVord z₀.2 = runLinear (scatter 2) (NVord p.2) := by
    k036_done P043CoreCapCylinderNativeTarget.Incoming.ordered_two_read x d n hn S hS hAb anchor B δ δ (-δ) p
  have hp := capLift_read x d n hn S hS hAb anchor B D26 δ s
  exact ⟨hDown.1.trans (h₀.trans (congrArg (runLinear (scatter 0)) hp.1)),
    hDown.2.trans (h₂.trans (congrArg (runLinear (scatter 2)) hp.2))⟩


/-- The physical cylinder roundtrip reads as the ordered cap return followed by posting. -/
theorem cylinder_roundtrip_read (s : (ZU).TargetCore) :
    let z := runLinear K (J s)
    oldZ z.1 = runLinear (scatter 0) (runLinear (gather 0) (oldZ s.1)) ∧
      oldZ (Zord z.2) = runLinear (scatter 2) (runLinear (gather 2) (oldZ (Zord s.2))) := by
  have hK := toCylinder_read x d n hn S hS hAb anchor B D26 δ (J s)
  have hJ := fromCylinder_read x d n hn S hS hAb anchor B D26 δ s
  exact ⟨hK.1.trans (congrArg (runLinear (scatter 0)) hJ.1),
    hK.2.trans (congrArg (runLinear (scatter 2)) hJ.2)⟩


/-- The physical cap roundtrip reads as ordered posting followed by the cap return. -/
theorem cap_roundtrip_read (s : (NU).TargetCore) :
    let p := J (runLinear K s)
    oldN p.1 = runLinear (gather 0) (runLinear (scatter 0) (oldN s.1)) ∧
      oldN (Nord p.2) = runLinear (gather 2) (runLinear (scatter 2) (oldN (Nord s.2))) := by
  have hJ := fromCylinder_read x d n hn S hS hAb anchor B D26 δ (runLinear K s)
  have hK := toCylinder_read x d n hn S hS hAb anchor B D26 δ s
  exact ⟨hJ.1.trans (congrArg (runLinear (gather 0)) hK.1),
    hJ.2.trans (congrArg (runLinear (gather 2)) hK.2)⟩


private theorem capLift_injective (s t : (NU).TargetCore)
    (h : runLinear Lift s = runLinear Lift t) : s = t := by
  have hs := capLift_read x d n hn S hS hAb anchor B D26 δ s
  have hOther := capLift_read x d n hn S hS hAb anchor B D26 δ t
  apply ext_target (NU) s t
  · apply upN_injective x d n hn S hS hAb anchor B D26 0
    exact hs.1.symm.trans ((congrArg (fun p : (NV).TargetCore => p.1) h).trans hOther.1)
  · apply upN_injective x d n hn S hS hAb anchor B D26 2
    exact hs.2.symm.trans ((congrArg (fun p : (NV).TargetCore => NVord p.2) h).trans hOther.2)


private theorem capLift_fromCylinder (s : (ZU).TargetCore) :
    runLinear Lift (J s) = BackN s := by
  have hLift := capLift_read x d n hn S hS hAb anchor B D26 δ (J s)
  have hPost := postCap_read x d n hn S hS hAb anchor B D26 δ (BackN s)
    (back_zero_signed x d n hn S hS hAb anchor B D26 δ s) (back_two_signed x d n hn S hS hAb anchor B D26 δ s)
  exact ext_target (NV) _ _ (hLift.1.trans hPost.1) (hLift.2.trans hPost.2)


theorem toCylinder_zero :
    runLinear K (0 : (NU).TargetCore) = (0 : (ZU).TargetCore) := by
  k036_done map_zero (K)

theorem fromCylinder_zero :
    J (0 : (ZU).TargetCore) = (0 : (NU).TargetCore) := by
  apply capLift_injective x d n hn S hS hAb anchor B D26 δ
  have hBack : BackN (0 : (ZU).TargetCore) = (0 : (NV).TargetCore) := by
    k036_done map_zero (backLinear)
  have hLift : runLinear Lift (0 : (NU).TargetCore) = (0 : (NV).TargetCore) := by
    k036_done map_zero (Lift)
  exact (capLift_fromCylinder x d n hn S hS hAb anchor B D26 δ 0).trans (hBack.trans hLift.symm)

theorem fromCylinder_neg (s : (ZU).TargetCore) : J (-s) = -(J s) := by
  apply capLift_injective x d n hn S hS hAb anchor B D26 δ
  have hBack : BackN (-s) = -(BackN s) := by
    k036_done map_neg (backLinear) s
  have hLift : runLinear Lift (-(J s)) = -(runLinear Lift (J s)) := by
    k036_done map_neg (Lift) (J s)
  exact (capLift_fromCylinder x d n hn S hS hAb anchor B D26 δ (-s)).trans
    (hBack.trans ((congrArg Neg.neg (capLift_fromCylinder x d n hn S hS hAb anchor B D26 δ s).symm).trans hLift.symm))

#print axioms toCylinder_read
#print axioms cylinder_roundtrip_read
#print axioms cap_roundtrip_read
#print axioms toCylinder_zero
#print axioms fromCylinder_zero
#print axioms fromCylinder_neg
end Incoming

namespace Outgoing

local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) := outgoingAuxiliary_hausdorff x d
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor B hS
local notation "base" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "h0c" => P043OutgoingPhysical.base_zero x d n hn S anchor B hS
local notation "hac" => P043OutgoingPhysical.base_add x d n hn S anchor B hS
local notation "htc" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor B hS
local notation "Dc" => P043OutgoingPhysical.coverData x d n hn S anchor B hS

local notation "IZ" => OutgoingNativeProductModel
local notation "Z" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "zcv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "G" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "h0" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "ha" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "ht" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn
local notation "Dz" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor B
local notation "zg₀" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B
local notation "zg₁" => P043PhysicalCylinderMetric.Outgoing.metric x d n hn S hS anchor B
local notation "NU" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "ZU" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "oldN" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor B D26

local notation "NV" => P039ActualCapChannel.Outgoing.channel x d n hn S hS hAb anchor B δ
local notation "ZV" => P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor B δ (-δ)
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor B D26
local notation "K" => P043CoreCapCylinderPhysicalTarget.Outgoing.toCylinder x d n hn S hS hAb anchor B D26 δ (-δ) δ (-δ)
local notation "J" => fromCylinder x d n hn S hS hAb anchor B D26 δ
local notation "scatter" => P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor B
local notation "gather" => P043CoreCapCylinderOutgoing.toCap x d n S hn hS hAb anchor B
local notation "Lift" => P043CoreCapCylinderPhysicalTarget.Outgoing.capLift x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "Forward" => P043CoreCapCylinderPhysicalTarget.Outgoing.nativeForward x d n hn S hS hAb anchor B D26 δ (-δ) δ (-δ)
local notation "BackN" => nativeBack x d n hn S hS hAb anchor B D26 δ
local notation "backLinear" => (toCap x d n hn S hS hAb anchor B δ δ (-δ)).comp (liftCylinder x d n hn S hS hAb anchor B D26 δ)
local notation "Zord" => P043NativeEnergyIntegration.targetTwo (ZU)
local notation "Nord" => P043NativeEnergyIntegration.targetTwo (NU)
local notation "NVord" => P043NativeEnergyIntegration.targetTwo (NV)
local notation "ZVord" => P043NativeEnergyIntegration.targetTwo (ZV)


private theorem capLift_read (s : (NU).TargetCore) :
    let l := runLinear Lift s
    l.1 = oldN s.1 ∧ NVord l.2 = oldN (Nord s.2) := by
  letI := CS
  refine ⟨rfl, ?_⟩
  k036_done upTwo_inclusion x d S hS hAb anchor D26 (𝓡 4) C cv base h0c hac htc Dc s.2.val


/-- The two ordered components of the original physical forward cap map. -/
theorem toCylinder_read (s : (NU).TargetCore) :
    let z := runLinear K s
    oldZ z.1 = runLinear (scatter 0) (oldN s.1) ∧
      oldZ (Zord z.2) = runLinear (scatter 2) (oldN (Nord s.2)) := by
  let p := runLinear Lift s
  let z := runLinear K s
  let z₀ := runLinear Forward s
  have hDown : oldZ z.1 = z₀.1 ∧ oldZ (Zord z.2) = ZVord z₀.2 := by
    k036_done Knot036.Back.Local.down_target_cancel x d S hS hAb anchor D26
      IZ Z zcv G h0 ha ht Dz zg₀ zg₁ (fun _ _ => rfl) z₀
      (P043CoreCapCylinderPhysicalTarget.Outgoing.forward_scalar_signed x d n hn S hS hAb anchor B D26 δ (-δ) δ (-δ) s)
      (P043CoreCapCylinderPhysicalTarget.Outgoing.forward_two_signed x d n hn S hS hAb anchor B D26 δ (-δ) δ (-δ) s)
  have h₀ : z₀.1 = runLinear (scatter 0) p.1 := by
    k036_done P043CoreCapCylinderNativeTarget.Outgoing.scalar_read x d n hn S hS hAb anchor B δ δ (-δ) p
  have h₂ : ZVord z₀.2 = runLinear (scatter 2) (NVord p.2) := by
    k036_done P043CoreCapCylinderNativeTarget.Outgoing.ordered_two_read x d n hn S hS hAb anchor B δ δ (-δ) p
  have hp := capLift_read x d n hn S hS hAb anchor B D26 δ s
  exact ⟨hDown.1.trans (h₀.trans (congrArg (runLinear (scatter 0)) hp.1)),
    hDown.2.trans (h₂.trans (congrArg (runLinear (scatter 2)) hp.2))⟩


/-- The physical cylinder roundtrip reads as the ordered cap return followed by posting. -/
theorem cylinder_roundtrip_read (s : (ZU).TargetCore) :
    let z := runLinear K (J s)
    oldZ z.1 = runLinear (scatter 0) (runLinear (gather 0) (oldZ s.1)) ∧
      oldZ (Zord z.2) = runLinear (scatter 2) (runLinear (gather 2) (oldZ (Zord s.2))) := by
  have hK := toCylinder_read x d n hn S hS hAb anchor B D26 δ (J s)
  have hJ := fromCylinder_read x d n hn S hS hAb anchor B D26 δ s
  exact ⟨hK.1.trans (congrArg (runLinear (scatter 0)) hJ.1),
    hK.2.trans (congrArg (runLinear (scatter 2)) hJ.2)⟩


/-- The physical cap roundtrip reads as ordered posting followed by the cap return. -/
theorem cap_roundtrip_read (s : (NU).TargetCore) :
    let p := J (runLinear K s)
    oldN p.1 = runLinear (gather 0) (runLinear (scatter 0) (oldN s.1)) ∧
      oldN (Nord p.2) = runLinear (gather 2) (runLinear (scatter 2) (oldN (Nord s.2))) := by
  have hJ := fromCylinder_read x d n hn S hS hAb anchor B D26 δ (runLinear K s)
  have hK := toCylinder_read x d n hn S hS hAb anchor B D26 δ s
  exact ⟨hJ.1.trans (congrArg (runLinear (gather 0)) hK.1),
    hJ.2.trans (congrArg (runLinear (gather 2)) hK.2)⟩


private theorem capLift_injective (s t : (NU).TargetCore)
    (h : runLinear Lift s = runLinear Lift t) : s = t := by
  have hs := capLift_read x d n hn S hS hAb anchor B D26 δ s
  have hOther := capLift_read x d n hn S hS hAb anchor B D26 δ t
  apply ext_target (NU) s t
  · apply upN_injective x d n hn S hS hAb anchor B D26 0
    exact hs.1.symm.trans ((congrArg (fun p : (NV).TargetCore => p.1) h).trans hOther.1)
  · apply upN_injective x d n hn S hS hAb anchor B D26 2
    exact hs.2.symm.trans ((congrArg (fun p : (NV).TargetCore => NVord p.2) h).trans hOther.2)


private theorem capLift_fromCylinder (s : (ZU).TargetCore) :
    runLinear Lift (J s) = BackN s := by
  have hLift := capLift_read x d n hn S hS hAb anchor B D26 δ (J s)
  have hPost := postCap_read x d n hn S hS hAb anchor B D26 δ (BackN s)
    (back_zero_signed x d n hn S hS hAb anchor B D26 δ s) (back_two_signed x d n hn S hS hAb anchor B D26 δ s)
  exact ext_target (NV) _ _ (hLift.1.trans hPost.1) (hLift.2.trans hPost.2)


theorem toCylinder_zero :
    runLinear K (0 : (NU).TargetCore) = (0 : (ZU).TargetCore) := by
  k036_done map_zero (K)

theorem fromCylinder_zero :
    J (0 : (ZU).TargetCore) = (0 : (NU).TargetCore) := by
  apply capLift_injective x d n hn S hS hAb anchor B D26 δ
  have hBack : BackN (0 : (ZU).TargetCore) = (0 : (NV).TargetCore) := by
    k036_done map_zero (backLinear)
  have hLift : runLinear Lift (0 : (NU).TargetCore) = (0 : (NV).TargetCore) := by
    k036_done map_zero (Lift)
  exact (capLift_fromCylinder x d n hn S hS hAb anchor B D26 δ 0).trans (hBack.trans hLift.symm)

theorem fromCylinder_neg (s : (ZU).TargetCore) : J (-s) = -(J s) := by
  apply capLift_injective x d n hn S hS hAb anchor B D26 δ
  have hBack : BackN (-s) = -(BackN s) := by
    k036_done map_neg (backLinear) s
  have hLift : runLinear Lift (-(J s)) = -(runLinear Lift (J s)) := by
    k036_done map_neg (Lift) (J s)
  exact (capLift_fromCylinder x d n hn S hS hAb anchor B D26 δ (-s)).trans
    (hBack.trans ((congrArg Neg.neg (capLift_fromCylinder x d n hn S hS hAb anchor B D26 δ s).symm).trans hLift.symm))

#print axioms toCylinder_read
#print axioms cylinder_roundtrip_read
#print axioms cap_roundtrip_read
#print axioms toCylinder_zero
#print axioms fromCylinder_zero
#print axioms fromCylinder_neg
end Outgoing

end Knot036.Back
end
