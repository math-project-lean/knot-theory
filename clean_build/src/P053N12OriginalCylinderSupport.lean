import P053N12OriginalCylinderCoreEquiv
import P053N12OriginalIncomingCylinderChannel
import P053N12OriginalOutgoingCylinderChannel
set_option linter.unusedSectionVars false
set_option quotPrecheck false

/-! Exact preservation and reflection of literal physical support in every
original alternating degree. The same physical set is tested on every raw
native chart and every actual quotient chart. All-centre finite windows
and the original orientation cover are used, including the native axes. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalCylinderSupport
open scoped P053E29Cap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product
open P037NativeAtlas P037OriginalFlat P037ActualNative P037ProductCalibration P037OrientedCharts
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) [NeZero n]
  (hAb : AbelianBoundary S) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)

namespace Incoming
local notation "C" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor G D26 delta mu
local notation "A" => P053E29Cap.atlas x d S hS anchor hn G .incomingCylinder
local notation "pi" => P053E29Cap.physicalProjection x d hn .incomingCylinder
local notation "Raw" q => P053E29Cap.Core x d S hS hAb anchor D26 hn G .incomingCylinder q
local notation "oldC" => P043IncomingCylinderAtlas.oldCharts
local notation "oldCover" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "Cs" => P043IncomingCylinderAtlas.charts n
local notation "F" => incomingCylinderFiniteDiffeomorph n
local notation "D" => P043IncomingCylinderAtlas.coverData n x d G.gamma G.gamma_pos G.gamma_lt_width.le
local notation "z0" => P043PhysicalCylinderProjection.Incoming.action_zero n
local notation "za" => P043PhysicalCylinderProjection.Incoming.action_add n
local notation "zo" => P043PhysicalCylinderProjection.Incoming.orbit_type n
local notation "QCore" q => P053E29OriginalLocalAlternatingCore.QuotientAlternating
  x d S hS hAb anchor D26 SphereTimeModel Cs F D q
local notation "E" q => P053N12OriginalCylinderCoreEquiv.Incoming.equivalence
  x d n hn S hS hAb anchor G D26 q
local notation "refine" q => P053RefinedCore.refineCore x d S hS hAb anchor SphereTimeModel
  incomingCylinderChartE4 incomingCylinderCharts_cover incomingCylinderData q

variable (K : Set (P053E29Cap.PhysicalCarrier x d .incomingCylinder))

def rawSupported (q : ℕ) (a : Raw q) : Prop :=
  ∀ i z, z ∈ (A).domain i → pi ((A).projection i z) ∉ K → a.val.val i z = 0

def quotientSupported (q : ℕ) (a : QCore q) : Prop :=
  ∀ i z, z ∈ (C).atlas.domain i → (C).atlas.projection i z ∉ K → a.val i z = 0

theorem forward (q : ℕ) (a : Raw q)
    (ha : rawSupported x d n hn S hS hAb anchor G D26 K q a) :
    quotientSupported x d n hn S hS hAb anchor G D26 delta mu K q ((E q) a) := by
  intro p z hz hK
  have hzo := P043QuotientAtlasAllRefinement.charts_target_subset SphereTimeModel oldC F z0 za zo p hz
  have hzr := P037OrientedMetric.refined_target_raw SphereTimeModel incomingCylinderChartE4
    (incomingCylinderData).sign (incomingCylinderData).locally_constant p.1 z hzo
  have hp : (C).atlas.projection p z = pi ((A).projection p.1.1
      ((signEquiv (m:=4) p.1.2).symm z)) := rfl
  have hzero := ha p.1.1 ((signEquiv (m:=4) p.1.2).symm z) hzr (by simpa only [hp] using hK)
  rw [P053N12OriginalCylinderCoreEquiv.Incoming.forward_value
    x d n hn S hS hAb anchor G D26 q a p z hz]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [P053RefinedCore.refineCore_readback x d S hS hAb anchor SphereTimeModel
    incomingCylinderChartE4 incomingCylinderCharts_cover incomingCylinderData q a.val p.1 z hzo v,hzero]
  rfl

theorem backward (q : ℕ) (a : Raw q)
    (ha : quotientSupported x d n hn S hS hAb anchor G D26 delta mu K q ((E q) a)) :
    rawSupported x d n hn S hS hAb anchor G D26 K q a := by
  intro i z hz hK
  obtain ⟨b,hb⟩ := P053RefinedCore.raw_sign_cover SphereTimeModel incomingCylinderChartE4 incomingCylinderData i z hz
  let y := signEquiv (m:=4) b z
  let p := P043RotationRestrictedCore.pointIndex SphereTimeModel oldC (i,b) y hb
  have hp := P043RotationRestrictedCore.pointIndex_target SphereTimeModel oldC F z0 za zo (i,b) y hb
  have hpoint : (C).atlas.projection p y = pi ((A).projection i z) := by
    change pi ((A).projection i ((signEquiv (m:=4) b).symm (signEquiv (m:=4) b z))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hzero : ((refine q) a.val).val (i,b) y = 0 :=
    (P053N12OriginalCylinderCoreEquiv.Incoming.forward_value
      x d n hn S hS hAb anchor G D26 q a p y hp).symm.trans
        (ha p y hp (by simpa only [hpoint] using hK))
  apply ContinuousAlternatingMap.ext
  intro v
  have h := congrArg (fun T => T (fun j => signEquiv (m:=4) b (v j))) hzero
  rw [P053RefinedCore.refineCore_readback x d S hS hAb anchor SphereTimeModel
    incomingCylinderChartE4 incomingCylinderCharts_cover incomingCylinderData q a.val (i,b) y hb] at h
  simp only [y,ContinuousLinearEquiv.symm_apply_apply] at h
  exact h.trans (by rfl)

theorem supported_iff (q : ℕ) (a : Raw q) :
    rawSupported x d n hn S hS hAb anchor G D26 K q a ↔
    quotientSupported x d n hn S hS hAb anchor G D26 delta mu K q ((E q) a) :=
  ⟨forward x d n hn S hS hAb anchor G D26 delta mu K q a,
    backward x d n hn S hS hAb anchor G D26 delta mu K q a⟩

#print axioms forward
#print axioms backward
#print axioms supported_iff
end Incoming

namespace Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "C" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor G D26 delta mu
local notation "A" => P053E29Cap.atlas x d S hS anchor hn G .outgoingCylinder
local notation "pi" => P053E29Cap.physicalProjection x d hn .outgoingCylinder
local notation "Raw" q => P053E29Cap.Core x d S hS hAb anchor D26 hn G .outgoingCylinder q
local notation "oldC" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "oldCover" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "Cs" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "F" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "D" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor G
local notation "z0" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "za" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "zo" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn
local notation "QCore" q => P053E29OriginalLocalAlternatingCore.QuotientAlternating
  x d S hS hAb anchor D26 OutgoingNativeProductModel Cs F D q
local notation "E" q => P053N12OriginalCylinderCoreEquiv.Outgoing.equivalence
  x d n hn S hS hAb anchor G D26 q
local notation "refine" q => P053RefinedCore.refineCore x d S hS hAb anchor OutgoingNativeProductModel
  (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn) (outgoingCylinderData x d n hn) q

variable (K : Set (P053E29Cap.PhysicalCarrier x d .outgoingCylinder))

def rawSupported (q : ℕ) (a : Raw q) : Prop :=
  ∀ i z, z ∈ (A).domain i → pi ((A).projection i z) ∉ K → a.val.val i z = 0

def quotientSupported (q : ℕ) (a : QCore q) : Prop :=
  ∀ i z, z ∈ (C).atlas.domain i → (C).atlas.projection i z ∉ K → a.val i z = 0

theorem forward (q : ℕ) (a : Raw q)
    (ha : rawSupported x d n hn S hS hAb anchor G D26 K q a) :
    quotientSupported x d n hn S hS hAb anchor G D26 delta mu K q ((E q) a) := by
  intro p z hz hK
  have hzo := P043QuotientAtlasAllRefinement.charts_target_subset OutgoingNativeProductModel oldC F z0 za zo p hz
  have hzr := P037OrientedMetric.refined_target_raw OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
    ((outgoingCylinderData x d n hn)).sign ((outgoingCylinderData x d n hn)).locally_constant p.1 z hzo
  have hp : (C).atlas.projection p z = pi ((A).projection p.1.1
      ((signEquiv (m:=4) p.1.2).symm z)) := rfl
  have hzero := ha p.1.1 ((signEquiv (m:=4) p.1.2).symm z) hzr (by simpa only [hp] using hK)
  rw [P053N12OriginalCylinderCoreEquiv.Outgoing.forward_value
    x d n hn S hS hAb anchor G D26 q a p z hz]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [P053RefinedCore.refineCore_readback x d S hS hAb anchor OutgoingNativeProductModel
    (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn) (outgoingCylinderData x d n hn) q a.val p.1 z hzo v,hzero]
  rfl

theorem backward (q : ℕ) (a : Raw q)
    (ha : quotientSupported x d n hn S hS hAb anchor G D26 delta mu K q ((E q) a)) :
    rawSupported x d n hn S hS hAb anchor G D26 K q a := by
  intro i z hz hK
  obtain ⟨b,hb⟩ := P053RefinedCore.raw_sign_cover OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn) (outgoingCylinderData x d n hn) i z hz
  let y := signEquiv (m:=4) b z
  let p := P043RotationRestrictedCore.pointIndex OutgoingNativeProductModel oldC (i,b) y hb
  have hp := P043RotationRestrictedCore.pointIndex_target OutgoingNativeProductModel oldC F z0 za zo (i,b) y hb
  have hpoint : (C).atlas.projection p y = pi ((A).projection i z) := by
    change pi ((A).projection i ((signEquiv (m:=4) b).symm (signEquiv (m:=4) b z))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hzero : ((refine q) a.val).val (i,b) y = 0 :=
    (P053N12OriginalCylinderCoreEquiv.Outgoing.forward_value
      x d n hn S hS hAb anchor G D26 q a p y hp).symm.trans
        (ha p y hp (by simpa only [hpoint] using hK))
  apply ContinuousAlternatingMap.ext
  intro v
  have h := congrArg (fun T => T (fun j => signEquiv (m:=4) b (v j))) hzero
  rw [P053RefinedCore.refineCore_readback x d S hS hAb anchor OutgoingNativeProductModel
    (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn) (outgoingCylinderData x d n hn) q a.val (i,b) y hb] at h
  simp only [y,ContinuousLinearEquiv.symm_apply_apply] at h
  exact h.trans (by rfl)

theorem supported_iff (q : ℕ) (a : Raw q) :
    rawSupported x d n hn S hS hAb anchor G D26 K q a ↔
    quotientSupported x d n hn S hS hAb anchor G D26 delta mu K q ((E q) a) :=
  ⟨forward x d n hn S hS hAb anchor G D26 delta mu K q a,
    backward x d n hn S hS hAb anchor G D26 delta mu K q a⟩

#print axioms forward
#print axioms backward
#print axioms supported_iff
end Outgoing

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalCylinderSupport
