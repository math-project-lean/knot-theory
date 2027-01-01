import CapRound

/-! The original cap and cylinder target roundtrips at the tangent and field level. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 12288

open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace Knot036.Back

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037NativeAtlas P037ActualNative P037IncomingAuxiliary P037IncomingGeometry
open P039FlatSignedSource P043RotationNativeCoordinates P043RotationPartialCopy
open P043RotationPhysicalCutoff Knot036.Atlas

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
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C₀ cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) C₀ cal
  (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
local notation "IZ" => SphereTimeModel
local notation "Z" => P043IncomingCylinderAtlas.oldCharts
local notation "zcv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "fN" => P043RotationIncomingCapCutoff.f x d n S hn anchor B
local notation "fZ" => fIncoming x d n S hn anchor B
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "NU" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "ZU" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "oldN" => P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor B D26

local notation "oldZ" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor B D26
local notation "K" => P043CoreCapCylinderPhysicalTarget.Incoming.toCylinder x d n hn S hS hAb anchor B D26 δ (-δ) δ (-δ)
local notation "J" => fromCylinder x d n hn S hS hAb anchor B D26 δ
local notation "scatter" => P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor B
local notation "gather" => P043CoreCapCylinderIncoming.toCap x d n S hn hS hAb anchor B
local notation "Zord" => P043NativeEnergyIntegration.targetTwo (ZU)
local notation "Nord" => P043NativeEnergyIntegration.targetTwo (NU)
local notation "ZCore" => P043CoreCapCylinderIncoming.CylinderCore x d n S hS hAb anchor
local notation "NCore" => P043CoreCapCylinderIncoming.CapCore x d n S hn hS hAb anchor B
local notation "tanZ" => tangent x d S hS hAb anchor IZ Z zcv
local notation "tanN" => tangent x d S hS hAb anchor (𝓡 4) C cv


private theorem ordered_cylinder_square {q : ℕ} (s : (ZCore) q)
    (p : IncomingCylinder) (v : Fin q → (Model 3 × ℝ)) :
    letI := CS
    tanZ (runLinear (scatter q) (runLinear (gather q) s)) p v =
      fZ p^2 • tanZ s p v := by
  letI := CS
  k036_done pairedCore_roundtrip_source x d S hS hAb anchor (𝓡 4) IZ C cv Z zcv F fZ fN
    (incoming_f_smooth x d n S hn anchor B)
    (P043RotationIncomingCapCutoff.f_smooth x d n S hn anchor B)
    (P043CoreCapCylinderSupport.Incoming.cylinder_f_support x d n S hn anchor B)
    (P043CoreCapCylinderSupport.Incoming.cap_f_support x d n S hn anchor B)
    (P043CoreCapCylinderIncoming.match_source x d n S hn anchor B)
    (P043CoreCapCylinderIncoming.match_target x d n S hn anchor B) s p v

private theorem ordered_cap_square {q : ℕ} (s : (NCore) q)
    (p : ActualIncomingNativeCap x d) (v : Fin q → E4) :
    letI := CS
    tanN (runLinear (gather q) (runLinear (scatter q) s)) p v =
      fN p^2 • tanN s p v := by
  letI := CS
  k036_done pairedCore_roundtrip_target x d S hS hAb anchor (𝓡 4) IZ C cv Z zcv F fZ fN
    (incoming_f_smooth x d n S hn anchor B)
    (P043RotationIncomingCapCutoff.f_smooth x d n S hn anchor B)
    (P043CoreCapCylinderSupport.Incoming.cylinder_f_support x d n S hn anchor B)
    (P043CoreCapCylinderSupport.Incoming.cap_f_support x d n S hn anchor B)
    (P043CoreCapCylinderIncoming.match_source x d n S hn anchor B)
    (P043CoreCapCylinderIncoming.match_target x d n S hn anchor B) s p v


/-- The two ordered cylinder components are multiplied by the original cutoff squared. -/
theorem cylinder_roundtrip_tangent (s : (ZU).TargetCore) (p : IncomingCylinder) :
    letI := CS
    let t := runLinear K (J s)
    (∀ v : Fin 0 → (Model 3 × ℝ), tanZ (oldZ t.1) p v = fZ p^2 • tanZ (oldZ s.1) p v) ∧
      (∀ v : Fin 2 → (Model 3 × ℝ),
        tanZ (oldZ (Zord t.2)) p v = fZ p^2 • tanZ (oldZ (Zord s.2)) p v) := by
  letI := CS
  have hRead := cylinder_roundtrip_read x d n hn S hS hAb anchor B D26 δ s
  refine ⟨?_, ?_⟩
  · intro v
    exact (congrArg (fun a : (ZCore) 0 => tanZ a p v) hRead.1).trans
      (ordered_cylinder_square x d n hn S hS hAb anchor B (oldZ s.1) p v)
  · intro v
    exact (congrArg (fun a : (ZCore) 2 => tanZ a p v) hRead.2).trans
      (ordered_cylinder_square x d n hn S hS hAb anchor B (oldZ (Zord s.2)) p v)


/-- The two ordered cap components are multiplied by the original cutoff squared. -/
theorem cap_roundtrip_tangent (s : (NU).TargetCore) (p : ActualIncomingNativeCap x d) :
    letI := CS
    let t := J (runLinear K s)
    (∀ v : Fin 0 → E4, tanN (oldN t.1) p v = fN p^2 • tanN (oldN s.1) p v) ∧
      (∀ v : Fin 2 → E4,
        tanN (oldN (Nord t.2)) p v = fN p^2 • tanN (oldN (Nord s.2)) p v) := by
  letI := CS
  have hRead := cap_roundtrip_read x d n hn S hS hAb anchor B D26 δ s
  refine ⟨?_, ?_⟩
  · intro v
    exact (congrArg (fun a : (NCore) 0 => tanN a p v) hRead.1).trans
      (ordered_cap_square x d n hn S hS hAb anchor B (oldN s.1) p v)
  · intro v
    exact (congrArg (fun a : (NCore) 2 => tanN a p v) hRead.2).trans
      (ordered_cap_square x d n hn S hS hAb anchor B (oldN (Nord s.2)) p v)


private theorem cap_field_of_tangent {q : ℕ}
    (a b : P043RotationIncomingEnergy.QuotientCore x d n S hS hAb anchor D26 q)
    (z : E4) (v : Fin q → E4)
    (h : letI := CS
      tanN (oldN a) ((L).symm z) (fun k => mfderiv (𝓡 4) (𝓡 4) (L).symm z (v k)) =
        fN ((L).symm z)^2 •
          tanN (oldN b) ((L).symm z) (fun k => mfderiv (𝓡 4) (𝓡 4) (L).symm z (v k))) :
    letI := CS
    a.val () z v = fN ((L).symm z)^2 • b.val () z v := by
  letI := CS
  have ha := DFunLike.congr_fun
    (P043RotationIncomingEnergy.oldCore_global x d n hn S hS hAb anchor B D26 a z) v
  have hb := DFunLike.congr_fun
    (P043RotationIncomingEnergy.oldCore_global x d n hn S hS hAb anchor B D26 b z) v
  have hWeighted := congrArg (fun t : InitialFibre x d S hS hAb anchor =>
    fN ((L).symm z)^2 • t) hb
  exact ha.symm.trans (h.trans hWeighted)


/-- The same incoming cap roundtrip in its global physical coordinates. -/
theorem cap_roundtrip_field (s : (NU).TargetCore) (z : E4) :
    letI := CS
    let p := J (runLinear K s)
    (∀ v : Fin 0 → E4, p.1.val () z v = fN ((L).symm z)^2 • s.1.val () z v) ∧
      (∀ v : Fin 2 → E4,
        (Nord p.2).val () z v = fN ((L).symm z)^2 • (Nord s.2).val () z v) := by
  letI := CS
  let p := J (runLinear K s)
  have h := cap_roundtrip_tangent x d n hn S hS hAb anchor B D26 δ s ((L).symm z)
  refine ⟨?_, ?_⟩
  · intro v
    exact cap_field_of_tangent x d n hn S hS hAb anchor B D26 p.1 s.1 z v
      (h.1 (fun k => mfderiv (𝓡 4) (𝓡 4) (L).symm z (v k)))
  · intro v
    exact cap_field_of_tangent x d n hn S hS hAb anchor B D26 (Nord p.2) (Nord s.2) z v
      (h.2 (fun k => mfderiv (𝓡 4) (𝓡 4) (L).symm z (v k)))

#print axioms cap_roundtrip_field

#print axioms cylinder_roundtrip_tangent
#print axioms cap_roundtrip_tangent

end Incoming

namespace Outgoing

local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "NativeCap" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : T2Space NativeCap := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) := outgoingAuxiliary_hausdorff x d
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor B hS
local notation "IZ" => OutgoingNativeProductModel
local notation "Z" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "zcv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor B hS
local notation "fN" => P043RotationOutgoingCapCutoff.f x d n S hn anchor B hS
local notation "fZ" => fOutgoing x d n S hn anchor B
local notation "NU" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "ZU" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "oldN" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor B D26

local notation "oldZ" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor B D26
local notation "K" => P043CoreCapCylinderPhysicalTarget.Outgoing.toCylinder x d n hn S hS hAb anchor B D26 δ (-δ) δ (-δ)
local notation "J" => fromCylinder x d n hn S hS hAb anchor B D26 δ
local notation "scatter" => P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor B
local notation "gather" => P043CoreCapCylinderOutgoing.toCap x d n S hn hS hAb anchor B
local notation "Zord" => P043NativeEnergyIntegration.targetTwo (ZU)
local notation "Nord" => P043NativeEnergyIntegration.targetTwo (NU)
local notation "ZCore" => P043CoreCapCylinderOutgoing.CylinderCore x d n S hn hS hAb anchor
local notation "NCore" => P043CoreCapCylinderOutgoing.CapCore x d n S hn hS hAb anchor B
local notation "tanZ" => tangent x d S hS hAb anchor IZ Z zcv
local notation "tanN" => tangent x d S hS hAb anchor (𝓡 4) C cv


private theorem ordered_cylinder_square {q : ℕ} (s : (ZCore) q)
    (p : OutgoingCylinder x d n) (v : Fin q → (BoundaryCoord × ℝ)) :
    letI := CS
    tanZ (runLinear (scatter q) (runLinear (gather q) s)) p v =
      fZ p^2 • tanZ s p v := by
  letI := CS
  k036_done pairedCore_roundtrip_source x d S hS hAb anchor (𝓡 4) IZ C cv Z zcv F fZ fN
    (outgoing_f_smooth x d n S hn anchor B hS)
    (P043RotationOutgoingCapCutoff.f_smooth x d n S hn anchor B hS)
    (P043CoreCapCylinderSupport.Outgoing.cylinder_f_support x d n S hn anchor B hS)
    (P043CoreCapCylinderSupport.Outgoing.cap_f_support x d n S hn anchor B hS)
    (P043CoreCapCylinderOutgoing.match_source x d n S hn hS anchor B)
    (P043CoreCapCylinderOutgoing.match_target x d n S hn hS anchor B) s p v

private theorem ordered_cap_square {q : ℕ} (s : (NCore) q)
    (p : NativeCap) (v : Fin q → E4) :
    letI := CS
    tanN (runLinear (gather q) (runLinear (scatter q) s)) p v =
      fN p^2 • tanN s p v := by
  letI := CS
  k036_done pairedCore_roundtrip_target x d S hS hAb anchor (𝓡 4) IZ C cv Z zcv F fZ fN
    (outgoing_f_smooth x d n S hn anchor B hS)
    (P043RotationOutgoingCapCutoff.f_smooth x d n S hn anchor B hS)
    (P043CoreCapCylinderSupport.Outgoing.cylinder_f_support x d n S hn anchor B hS)
    (P043CoreCapCylinderSupport.Outgoing.cap_f_support x d n S hn anchor B hS)
    (P043CoreCapCylinderOutgoing.match_source x d n S hn hS anchor B)
    (P043CoreCapCylinderOutgoing.match_target x d n S hn hS anchor B) s p v


/-- The two ordered cylinder components are multiplied by the original cutoff squared. -/
theorem cylinder_roundtrip_tangent (s : (ZU).TargetCore) (p : OutgoingCylinder x d n) :
    letI := CS
    let t := runLinear K (J s)
    (∀ v : Fin 0 → (BoundaryCoord × ℝ), tanZ (oldZ t.1) p v = fZ p^2 • tanZ (oldZ s.1) p v) ∧
      (∀ v : Fin 2 → (BoundaryCoord × ℝ),
        tanZ (oldZ (Zord t.2)) p v = fZ p^2 • tanZ (oldZ (Zord s.2)) p v) := by
  letI := CS
  have hRead := cylinder_roundtrip_read x d n hn S hS hAb anchor B D26 δ s
  refine ⟨?_, ?_⟩
  · intro v
    exact (congrArg (fun a : (ZCore) 0 => tanZ a p v) hRead.1).trans
      (ordered_cylinder_square x d n hn S hS hAb anchor B (oldZ s.1) p v)
  · intro v
    exact (congrArg (fun a : (ZCore) 2 => tanZ a p v) hRead.2).trans
      (ordered_cylinder_square x d n hn S hS hAb anchor B (oldZ (Zord s.2)) p v)


/-- The two ordered cap components are multiplied by the original cutoff squared. -/
theorem cap_roundtrip_tangent (s : (NU).TargetCore) (p : NativeCap) :
    letI := CS
    let t := J (runLinear K s)
    (∀ v : Fin 0 → E4, tanN (oldN t.1) p v = fN p^2 • tanN (oldN s.1) p v) ∧
      (∀ v : Fin 2 → E4,
        tanN (oldN (Nord t.2)) p v = fN p^2 • tanN (oldN (Nord s.2)) p v) := by
  letI := CS
  have hRead := cap_roundtrip_read x d n hn S hS hAb anchor B D26 δ s
  refine ⟨?_, ?_⟩
  · intro v
    exact (congrArg (fun a : (NCore) 0 => tanN a p v) hRead.1).trans
      (ordered_cap_square x d n hn S hS hAb anchor B (oldN s.1) p v)
  · intro v
    exact (congrArg (fun a : (NCore) 2 => tanN a p v) hRead.2).trans
      (ordered_cap_square x d n hn S hS hAb anchor B (oldN (Nord s.2)) p v)


#print axioms cylinder_roundtrip_tangent
#print axioms cap_roundtrip_tangent

end Outgoing

end Knot036.Back
end
