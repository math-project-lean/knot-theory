import P037IncomingOriented

import P043NativeScalarCoverBounds
import P043NativeScalarExteriorPairBounds
import P043CylinderCutoffCovariantBounds
import P043RotationIncomingCapCutoff
import P043RotationOutgoingCapCutoff
import P053E29OriginalOutgoingPhysicalAtlas
import P037AuxiliaryGlobalMetric


/-! Actual global covariant budgets on the complete original auxiliary
caps. Their original closed cores are compact, and the literal same-Q
rotation entries equal (1,0) on the whole nonnegative attached tail. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CapCutoffCovariantBounds
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original Geometry.GG41Product
open P037ActualNative P037NativeAtlas P037IncomingAuxiliary P037IncomingGeometry
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P043NativeScalarJets P043NativeTensorAlgebra P043RotationPhysicalCutoff

section IncomingCover
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (beta : ℝ) (hbeta : 0<beta) (hwidth : beta≤KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment.capAttachmentWidth x d)
local notation "Ai" => P037IncomingOriented.nativeAtlas x d beta hbeta hwidth
local notation "Ci" => P037OrientedGeometry.charts (𝓡 4)
  (P037IncomingCalibration.charts x d beta hbeta hwidth)
  (P037IncomingOriented.calibration x d beta hbeta hwidth)
local notation "covi" => P037OrientedGeometry.charts_cover (𝓡 4)
  (P037IncomingCalibration.charts x d beta hbeta hwidth)
  (P037IncomingOriented.calibration x d beta hbeta hwidth)
  (P037IncomingShort.charts_cover x d beta hbeta hwidth)

theorem incoming_native_lifts (i j : (Ai).Chart) (z y : NativeE 4)
    (hz : z∈(Ai).domain i) (hy : y∈(Ai).domain j)
    (he : (Ai).projection i z=(Ai).projection j y) :
    ∃a,(Ai).sourceChart a=i ∧ (Ai).targetChart a=j ∧
      z∈(Ai).arrowDomain a ∧ (Ai).arrow a z=y := by
  letI := P037IncomingShort.chartedSpace x d beta hbeta hwidth
  exact P043NativeScalarCoverBounds.complete_lifts (𝓡 4) Ci covi i j z y hz hy he

theorem incoming_native_smooth (rho : ActualIncomingNativeCap x d→ℝ)
    (hrho : letI := P037IncomingShort.chartedSpace x d beta hbeta hwidth
      ContMDiff (𝓡 4) 𝓘(ℝ) ∞ rho) (i : (Ai).Chart) :
    ContDiffOn ℝ ∞ (fun z=>rho ((Ai).projection i z)) ((Ai).domain i) := by
  letI := P037IncomingShort.chartedSpace x d beta hbeta hwidth
  exact P043CylinderCutoffCovariantBounds.native_smooth (𝓡 4) Ci covi rho hrho i
end IncomingCover

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)

namespace Incoming
open P037IncomingShort
open P043RotationIncomingCapCutoff
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C0" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cov0" => P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C0 cal
local notation "cov" => P037OrientedGeometry.charts_cover (𝓡 4) C0 cal cov0
local notation "A" => P037IncomingOriented.nativeAtlas x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "metric" => P037IncomingOriented.nativeMetric x d n hn S anchor B hS

theorem theta_exterior (p : ActualIncomingNativeCap x d) (hp : p∉closedCore x d) :
    theta x d n S hn anchor B p=1 := by
  have hc : p∈closedCore x d ∪ tailPoint x d '' {q : ActualIncomingTail x d|0≤q.2.val} := by
    rw [core_and_positive_tail_cover];trivial
  obtain ⟨q,hq,rfl⟩ := hc.resolve_left hp
  have hnonneg : 0≤q.2.val := hq
  have hg : 0<B.gamma := B.gamma_pos
  let q' : ShortTail B.gamma := (q.1,⟨q.2.val,by change -B.gamma<q.2.val;linarith⟩)
  have he : tailPoint x d q=shortTailPoint x d B.gamma B.gamma_lt_width.le q' := rfl
  rw [he,theta_tail]
  exact GG39bOriginalNativeProduct.incomingCutoff_low x d n S hn anchor B
    (q'.1,2-q'.2.val) (by change 2-q.2.val≤2+B.gamma/3;linarith)

theorem entries_exterior (p : ActualIncomingNativeCap x d) (hp : p∉closedCore x d) :
    f x d n S hn anchor B p=1 ∧ g x d n S hn anchor B p=0 := by
  simp only [f,g,Function.comp_apply,theta_exterior x d n hn S anchor B p hp,
    entryF_one,entryG_one,and_self]

theorem bounds (m : ℕ) :
    letI := CS
    ∃B0 : ℝ,0≤B0 ∧ ∀k≤m,∀i z,z∈(A).domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A metric i z)
        (field A metric (f x d n S hn anchor B) k i z)≤B0 ∧
      coefficientL1 (Geometry.GG37.nativeMetricFrame A metric i z)
        (field A metric (g x d n S hn anchor B) k i z)≤B0 := by
  letI := CS
  have hLift := incoming_native_lifts x d B.gamma B.gamma_pos B.gamma_lt_width.le
  have hf := incoming_native_smooth x d B.gamma B.gamma_pos B.gamma_lt_width.le _
    (f_smooth x d n S hn anchor B)
  have hg := incoming_native_smooth x d B.gamma B.gamma_pos B.gamma_lt_width.le _
    (g_smooth x d n S hn anchor B)
  have hbound := P043NativeScalarExteriorPairBounds.bounds A hLift metric
    (f x d n S hn anchor B) (g x d n S hn anchor B) hf hg
    (closedCore x d) (closedCore_compact x d)
    (entries_exterior x d n hn S anchor B) m
  exact hbound

end Incoming

namespace Outgoing
open P043RotationOutgoingCapCutoff
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "cov" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor B hS
local notation "A" => P037OutgoingOriented.nativeAtlas x d n hn S anchor B hS
local notation "metric" => P037OutgoingOriented.nativeMetric x d n hn S anchor B hS
local notation "K" => range (actualOutgoingNativeClosedCoreMap x d n hn)

theorem theta_exterior (p : N) (hp : p∉K) :
    theta x d n S hn anchor B hS p=1 := by
  have hc : p∈K ∪ range (actualOutgoingNativeClosedTailMap x d n hn) := by
    rw [actualOutgoingNativeCore_closedTail_cover];trivial
  obtain ⟨q,rfl⟩ := hc.resolve_left hp
  have hnonneg : 0≤q.2.val := q.2.property
  have hg : 0<B.gamma := B.gamma_pos
  let q' : OutgoingBoundary x d n×gg40SignedTailTime B.gamma :=
    (q.1,⟨q.2.val,by change -B.gamma<q.2.val;linarith⟩)
  have he : actualOutgoingNativeClosedTailMap x d n hn q=
      actualGG40SignedTailPosting x d n hn S anchor B q' := rfl
  rw [he,theta_tail]
  exact GG39bOriginalNativeProduct.outgoingCutoff_low x d n S hn anchor B
    (q'.1,2-q'.2.val) (by change 2-q.2.val≤2+B.gamma/3;linarith)

theorem entries_exterior (p : N) (hp : p∉K) :
    f x d n S hn anchor B hS p=1 ∧ g x d n S hn anchor B hS p=0 := by
  simp only [f,g,Function.comp_apply,theta_exterior x d n hn S hS anchor B p hp,
    entryF_one,entryG_one,and_self]

theorem bounds (m : ℕ) :
    letI := CS
    ∃B0 : ℝ,0≤B0 ∧ ∀k≤m,∀i z,z∈(A).domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A metric i z)
        (field A metric (f x d n S hn anchor B hS) k i z)≤B0 ∧
      coefficientL1 (Geometry.GG37.nativeMetricFrame A metric i z)
        (field A metric (g x d n S hn anchor B hS) k i z)≤B0 := by
  letI := CS
  have hLift := P043NativeScalarCoverBounds.complete_lifts (𝓡 4) C cov
  have hf := P043CylinderCutoffCovariantBounds.native_smooth (𝓡 4) C cov _
    (f_smooth x d n S hn anchor B hS)
  have hg := P043CylinderCutoffCovariantBounds.native_smooth (𝓡 4) C cov _
    (g_smooth x d n S hn anchor B hS)
  obtain ⟨Bf,hBf,hef⟩ := P043NativeScalarCoverBounds.exterior_bounds A hLift metric
    (f x d n S hn anchor B hS) hf K (actualOutgoingNativeClosedCore_compact x d n hn) 1
    (fun p hp=>(entries_exterior x d n hn S hS anchor B p hp).1) m
  obtain ⟨Bg,hBg,heg⟩ := P043NativeScalarCoverBounds.exterior_bounds A hLift metric
    (g x d n S hn anchor B hS) hg K (actualOutgoingNativeClosedCore_compact x d n hn) 0
    (fun p hp=>(entries_exterior x d n hn S hS anchor B p hp).2) m
  refine ⟨max Bf Bg,hBf.trans (le_max_left _ _),?_⟩
  intro k hk i z hz
  exact ⟨(hef k hk i z hz).trans (le_max_left _ _),(heg k hk i z hz).trans (le_max_right _ _)⟩
end Outgoing
#print axioms Incoming.bounds
#print axioms Outgoing.bounds
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CapCutoffCovariantBounds
