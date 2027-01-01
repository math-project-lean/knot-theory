import P043NativeProductPlateauBounds
import P043RotationPhysicalCutoff
import P053E29OriginalPhysicalCylinderMetric


/-! Global true covariant derivative budgets for the actual same-cutoff
entries on both complete cylinders. The boundary is the original compact
boundary and the metric is the unchanged original positive product metric. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CylinderCutoffCovariantBounds
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product
open P037NativeAtlas P037ActualNative P043NativeScalarJets P043NativeTensorAlgebra
open P043RotationPhysicalCutoff

section Scalar
universe v w r
variable {M : Type v} [TopologicalSpace M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
theorem native_smooth (rho : M→ℝ) (hrho : ContMDiff I 𝓘(ℝ) ∞ rho) (i : ι) :
    ContDiffOn ℝ ∞ (fun z=>rho ((ofDiffeomorphicCover I C covers).projection i z))
      ((ofDiffeomorphicCover I C covers).domain i) :=
  (hrho.comp_contMDiffOn (C i).symm.contMDiffOn_toFun).contDiffOn
end Scalar

section Pair
universe v
variable {Y : Type v} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  (A : NativeAtlasData (Y×ℝ)) (L : NativeAtlasLaws A) (g : NativeMetricData A)
include L in
theorem pair_budget (f h : Y×ℝ→ℝ)
    (hf : ∀i,ContDiffOn ℝ ∞ (fun z=>f ((A).projection i z)) ((A).domain i))
    (hh : ∀i,ContDiffOn ℝ ∞ (fun z=>h ((A).projection i z)) ((A).domain i))
    (lo hi : ℝ) (hlo : ∀p : Y×ℝ,p.2≤lo→f p=1 ∧ h p=0)
    (hhi : ∀p : Y×ℝ,hi≤p.2→f p=0 ∧ h p=1) (m : ℕ) :
    ∃B : ℝ,0≤B ∧ ∀k≤m,∀i z,z∈(A).domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g i z) (field A g f k i z)≤B ∧
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g i z) (field A g h k i z)≤B := by
  obtain ⟨Bf,hBf,hef⟩ := product_plateau_covariant_jets A L g f hf lo hi 1 0
    (fun p hp=>(hlo p hp).1) (fun p hp=>(hhi p hp).1) m
  obtain ⟨Bh,hBh,heh⟩ := product_plateau_covariant_jets A L g h hh lo hi 0 1
    (fun p hp=>(hlo p hp).2) (fun p hp=>(hhi p hp).2) m
  refine ⟨max Bf Bh,hBf.trans (le_max_left _ _),?_⟩
  intro k hk i z hz
  exact ⟨(hef k hk i z hz).trans (le_max_left _ _),
    (heh k hk i z hz).trans (le_max_right _ _)⟩
end Pair

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
namespace Incoming
local notation "A" => P037ProductOriented.incomingCylinderAtlas
local notation "L" => P037ProductOriented.incomingCylinderLaws
local notation "g" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cov" => P043IncomingCylinderAtlas.oldCharts_cover

theorem bounds (m : ℕ) :
    ∃B0 : ℝ,0≤B0 ∧ ∀k≤m,∀i z,z∈(A).domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g i z)
        (field A g (fIncoming x d n S hn anchor B) k i z)≤B0 ∧
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g i z)
        (field A g (gIncoming x d n S hn anchor B) k i z)≤B0 :=
  pair_budget A L g (fIncoming x d n S hn anchor B) (gIncoming x d n S hn anchor B)
    (native_smooth SphereTimeModel C cov _ (incoming_f_smooth x d n S hn anchor B))
    (native_smooth SphereTimeModel C cov _ (incoming_g_smooth x d n S hn anchor B))
    (2+B.gamma/3) (2+2*B.gamma/3)
    (incoming_lower x d n S hn anchor B) (incoming_upper x d n S hn anchor B) m
end Incoming

namespace Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : CompactSpace (OutgoingBoundary x d n) :=
  GG39bActualBoundary.outgoingCompact x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "A" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "L" => P037ProductOriented.outgoingCylinderLaws x d n hn
local notation "g" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cov" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn

include hS in
theorem bounds (m : ℕ) :
    ∃B0 : ℝ,0≤B0 ∧ ∀k≤m,∀i z,z∈(A).domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g i z)
        (field A g (fOutgoing x d n S hn anchor B) k i z)≤B0 ∧
      coefficientL1 (Geometry.GG37.nativeMetricFrame A g i z)
        (field A g (gOutgoing x d n S hn anchor B) k i z)≤B0 := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact pair_budget A L g (fOutgoing x d n S hn anchor B) (gOutgoing x d n S hn anchor B)
    (native_smooth OutgoingNativeProductModel C cov _ (outgoing_f_smooth x d n S hn anchor B hS))
    (native_smooth OutgoingNativeProductModel C cov _ (outgoing_g_smooth x d n S hn anchor B hS))
    (2+B.gamma/3) (2+2*B.gamma/3)
    (outgoing_lower x d n S hn anchor B) (outgoing_upper x d n S hn anchor B) m
end Outgoing
#print axioms Incoming.bounds
#print axioms Outgoing.bounds
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CylinderCutoffCovariantBounds
