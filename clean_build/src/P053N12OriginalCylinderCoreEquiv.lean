import P053E29AuxiliaryGeometry
import P053RefinedSignedInverse
import P053E29OriginalRestrictedAlternatingCore
import P053E29OriginalLocalAlternatingCore
import P053E29OriginalIncomingCylinderAtlas
import P053E29OriginalOutgoingCylinderAtlas
set_option linter.unusedSectionVars false
set_option quotPrecheck false

/-! Actual original signed cylinder compact cores and their original
physical quotient atlases. The three composed maps are the proved
orientation refinement, actual finite-orbit chart restriction, and signed
physical quotient descent. No abstract channel equivalence is an input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalCylinderCoreEquiv
open scoped P053E29Cap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product
open P037NativeAtlas P037OriginalFlat P037ActualNative P037ProductCalibration
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) [NeZero n]
  (hAb : AbelianBoundary S) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)

namespace Incoming
local notation "oldC" => P043IncomingCylinderAtlas.oldCharts
local notation "oldCover" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "newC" => P043IncomingCylinderAtlas.charts n
local notation "F" => incomingCylinderFiniteDiffeomorph n
local notation "D" => P043IncomingCylinderAtlas.coverData n x d G.gamma G.gamma_pos G.gamma_lt_width.le
local notation "z0" => P043PhysicalCylinderProjection.Incoming.action_zero n
local notation "za" => P043PhysicalCylinderProjection.Incoming.action_add n
local notation "zo" => P043PhysicalCylinderProjection.Incoming.orbit_type n
local notation "Raw" q => P053E29Cap.Core x d S hS hAb anchor D26 hn G .incomingCylinder q
local notation "Physical" q => P053E29OriginalLocalAlternatingCore.QuotientAlternating
  x d S hS hAb anchor D26 SphereTimeModel newC F D q

def equivalence (q : ℕ) : (Raw q) ≃ₗ[ℝ] (Physical q) :=
  (P053RefinedCore.physicalCoreEquiv x d S hS hAb anchor D26 SphereTimeModel
    incomingCylinderChartE4 incomingCylinderCharts_cover incomingCylinderData F q).trans
      ((P053E29OriginalRestrictedAlternatingCore.equivalence x d S hS hAb anchor D26
        SphereTimeModel oldC oldCover F z0 za zo q).trans
        (P053E29OriginalLocalAlternatingCore.equivalence x d S hS hAb anchor D26
          SphereTimeModel newC F D q))

/-- The actual quotient chart retains every alternating slot of the
original orientation-refined raw core on its full native domain. -/
theorem forward_value (q : ℕ) (a : Raw q) (p : P043IncomingCylinderAtlas.ChartIndex)
    (z : NativeE 4) (hz : z ∈ (newC p).target) :
    (equivalence x d n hn S hS hAb anchor G D26 q a).val p z =
      (P053RefinedCore.refineCore x d S hS hAb anchor SphereTimeModel
        incomingCylinderChartE4 incomingCylinderCharts_cover incomingCylinderData q a.val).val p.1 z := by
  let ar := P053RefinedCore.refinePhysicalCore x d S hS hAb anchor D26 SphereTimeModel
    incomingCylinderChartE4 incomingCylinderCharts_cover incomingCylinderData F q a
  calc
    _ = (P053E29OriginalRestrictedAlternatingCore.restrictPhysical x d S hS hAb anchor D26
        SphereTimeModel oldC oldCover F z0 za zo q ar).val.val p z :=
      P053E29OriginalLocalAlternatingCore.forward_value x d S hS hAb anchor D26
        SphereTimeModel newC F D q
        (P053E29OriginalRestrictedAlternatingCore.restrictPhysical x d S hS hAb anchor D26
          SphereTimeModel oldC oldCover F z0 za zo q ar) p z
    _ = _ := by
      apply ContinuousAlternatingMap.ext
      exact P053E29OriginalRestrictedAlternatingCore.restrict_slots x d S hS hAb anchor
        SphereTimeModel oldC oldCover F z0 za zo q ar.val p z hz

/-- The inverse has the same original positive-chart reading; the raw
orientation change is the already proved inverse refinement. -/
theorem inverse_refined_value (q : ℕ) (a : Physical q)
    (p : P043IncomingCylinderAtlas.ChartIndex) (z : NativeE 4) (hz : z ∈ (newC p).target) :
    (P053RefinedCore.refineCore x d S hS hAb anchor SphereTimeModel
      incomingCylinderChartE4 incomingCylinderCharts_cover incomingCylinderData q
      ((equivalence x d n hn S hS hAb anchor G D26 q).symm a).val).val p.1 z = a.val p z := by
  have h := forward_value x d n hn S hS hAb anchor G D26 q
    ((equivalence x d n hn S hS hAb anchor G D26 q).symm a) p z hz
  exact h.symm.trans (congrArg (fun b : Physical q => b.val p z)
    ((equivalence x d n hn S hS hAb anchor G D26 q).apply_symm_apply a))

theorem inverse_forward (q : ℕ) (a : Raw q) :
    (equivalence x d n hn S hS hAb anchor G D26 q).symm
      (equivalence x d n hn S hS hAb anchor G D26 q a) = a :=
  (equivalence x d n hn S hS hAb anchor G D26 q).symm_apply_apply a

theorem forward_inverse (q : ℕ) (a : Physical q) :
    equivalence x d n hn S hS hAb anchor G D26 q
      ((equivalence x d n hn S hS hAb anchor G D26 q).symm a) = a :=
  (equivalence x d n hn S hS hAb anchor G D26 q).apply_symm_apply a
end Incoming

namespace Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "rawC" => outgoingCylinderChartE4 x d n hn
local notation "rawCover" => outgoingCylinderCharts_cover x d hn
local notation "cal" => outgoingCylinderData x d n hn
local notation "oldC" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "oldCover" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "newC" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "F" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "D" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor G
local notation "z0" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "za" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "zo" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn
local notation "Raw" q => P053E29Cap.Core x d S hS hAb anchor D26 hn G .outgoingCylinder q
local notation "Physical" q => P053E29OriginalLocalAlternatingCore.QuotientAlternating
  x d S hS hAb anchor D26 OutgoingNativeProductModel newC F D q

def equivalence (q : ℕ) : (Raw q) ≃ₗ[ℝ] (Physical q) :=
  (P053RefinedCore.physicalCoreEquiv x d S hS hAb anchor D26 OutgoingNativeProductModel
    rawC rawCover cal F q).trans
      ((P053E29OriginalRestrictedAlternatingCore.equivalence x d S hS hAb anchor D26
        OutgoingNativeProductModel oldC oldCover F z0 za zo q).trans
        (P053E29OriginalLocalAlternatingCore.equivalence x d S hS hAb anchor D26
          OutgoingNativeProductModel newC F D q))

/-- The actual quotient chart retains every alternating slot of the
original orientation-refined raw core on its full native domain. -/
theorem forward_value (q : ℕ) (a : Raw q) (p : P043OutgoingCylinderAtlas.ChartIndex x d n hn)
    (z : NativeE 4) (hz : z ∈ (newC p).target) :
    (equivalence x d n hn S hS hAb anchor G D26 q a).val p z =
      (P053RefinedCore.refineCore x d S hS hAb anchor OutgoingNativeProductModel
        rawC rawCover cal q a.val).val p.1 z := by
  let ar := P053RefinedCore.refinePhysicalCore x d S hS hAb anchor D26 OutgoingNativeProductModel
    rawC rawCover cal F q a
  calc
    _ = (P053E29OriginalRestrictedAlternatingCore.restrictPhysical x d S hS hAb anchor D26
        OutgoingNativeProductModel oldC oldCover F z0 za zo q ar).val.val p z :=
      P053E29OriginalLocalAlternatingCore.forward_value x d S hS hAb anchor D26
        OutgoingNativeProductModel newC F D q
        (P053E29OriginalRestrictedAlternatingCore.restrictPhysical x d S hS hAb anchor D26
          OutgoingNativeProductModel oldC oldCover F z0 za zo q ar) p z
    _ = _ := by
      apply ContinuousAlternatingMap.ext
      exact P053E29OriginalRestrictedAlternatingCore.restrict_slots x d S hS hAb anchor
        OutgoingNativeProductModel oldC oldCover F z0 za zo q ar.val p z hz

/-- The inverse has the same original positive-chart reading; the raw
orientation change is the already proved inverse refinement. -/
theorem inverse_refined_value (q : ℕ) (a : Physical q)
    (p : P043OutgoingCylinderAtlas.ChartIndex x d n hn) (z : NativeE 4) (hz : z ∈ (newC p).target) :
    (P053RefinedCore.refineCore x d S hS hAb anchor OutgoingNativeProductModel
      rawC rawCover cal q
      ((equivalence x d n hn S hS hAb anchor G D26 q).symm a).val).val p.1 z = a.val p z := by
  have h := forward_value x d n hn S hS hAb anchor G D26 q
    ((equivalence x d n hn S hS hAb anchor G D26 q).symm a) p z hz
  exact h.symm.trans (congrArg (fun b : Physical q => b.val p z)
    ((equivalence x d n hn S hS hAb anchor G D26 q).apply_symm_apply a))

theorem inverse_forward (q : ℕ) (a : Raw q) :
    (equivalence x d n hn S hS hAb anchor G D26 q).symm
      (equivalence x d n hn S hS hAb anchor G D26 q a) = a :=
  (equivalence x d n hn S hS hAb anchor G D26 q).symm_apply_apply a

theorem forward_inverse (q : ℕ) (a : Physical q) :
    equivalence x d n hn S hS hAb anchor G D26 q
      ((equivalence x d n hn S hS hAb anchor G D26 q).symm a) = a :=
  (equivalence x d n hn S hS hAb anchor G D26 q).apply_symm_apply a
end Outgoing

#print axioms Incoming.equivalence
#print axioms Incoming.forward_value
#print axioms Incoming.inverse_refined_value
#print axioms Incoming.inverse_forward
#print axioms Incoming.forward_inverse
#print axioms Outgoing.equivalence
#print axioms Outgoing.forward_value
#print axioms Outgoing.inverse_refined_value
#print axioms Outgoing.inverse_forward
#print axioms Outgoing.forward_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalCylinderCoreEquiv
