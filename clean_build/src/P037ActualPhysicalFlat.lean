import P037GlobalSignedCore
import P037OriginalBoundaryActions
import P037IncomingCapSmoothAction
import P037OutgoingDeckSmooth

/-! Actual globally equivariant flat d on both original auxiliary caps,
both original cylinders and their degree-0..3 native boundary roots.
The signed action is the original GG26 action on the original initial fibre.
No action, global flatness, or d-stability output is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ActualNative
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open GG41Original GG41Product P037OriginalFlat P037NativeAtlas P037SmoothGluing
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary P037IncomingAuxiliary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (hn : 0 < n)
  (B : GG41OriginalSelection x d n S hn anchor)

theorem incomingBoundaryCharts_cover (p : IncomingBoundary) :
    ∃ i, p ∈ (incomingBoundaryChartE3 i).source := by
  obtain ⟨i,hi⟩ := incomingFixedBoundaryChart_cover p
  exact ⟨i,(incomingBoundaryChartE3_source i).symm ▸ hi⟩

theorem incomingCylinderCharts_cover (p : IncomingCylinder) :
    ∃ i, p ∈ (incomingCylinderChartE4 i).source := by
  obtain ⟨i,hi⟩ := incomingFixedBoundaryChart_cover p.1
  refine ⟨(i,0), ?_⟩
  rw [incomingCylinderChartE4_source]
  exact ⟨hi,mem_univ _⟩

def incomingBoundaryPhysicalCore (q : ℕ) :=
  physicalCore x d S hS hAb anchor D26 (𝓡 3) incomingBoundaryChartE3
    incomingBoundaryCharts_cover (incomingBoundaryFiniteDiffeomorph n) q

def incomingBoundaryPhysicalD (q : ℕ) :=
  physicalD x d S hS hAb anchor D26 (𝓡 3) incomingBoundaryChartE3
    incomingBoundaryCharts_cover (incomingBoundaryFiniteDiffeomorph n) q

theorem incomingBoundaryPhysicalD_square (q : ℕ) :
    (incomingBoundaryPhysicalD x d S hS hAb anchor D26 (q+1)).comp
      (incomingBoundaryPhysicalD x d S hS hAb anchor D26 q) = 0 :=
  physicalD_square x d S hS hAb anchor D26 (𝓡 3) incomingBoundaryChartE3
    incomingBoundaryCharts_cover (incomingBoundaryFiniteDiffeomorph n) q

def incomingCylinderPhysicalCore (q : ℕ) :=
  physicalCore x d S hS hAb anchor D26 SphereTimeModel incomingCylinderChartE4
    incomingCylinderCharts_cover (incomingCylinderFiniteDiffeomorph n) q

def incomingCylinderPhysicalD (q : ℕ) :=
  physicalD x d S hS hAb anchor D26 SphereTimeModel incomingCylinderChartE4
    incomingCylinderCharts_cover (incomingCylinderFiniteDiffeomorph n) q

theorem incomingCylinderPhysicalD_square (q : ℕ) :
    (incomingCylinderPhysicalD x d S hS hAb anchor D26 (q+1)).comp
      (incomingCylinderPhysicalD x d S hS hAb anchor D26 q) = 0 :=
  physicalD_square x d S hS hAb anchor D26 SphereTimeModel incomingCylinderChartE4
    incomingCylinderCharts_cover (incomingCylinderFiniteDiffeomorph n) q

section OutgoingCylinders
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : T2Space (SourceCapBranchedCarrier.CapFilledCarrier x d n) :=
  SourceCapFilledHausdorff.capFilled_t2Space x d n

theorem outgoingBoundaryCharts_cover (p : OutgoingBoundary x d n) :
    ∃ i, p ∈ (outgoingBoundaryChartE3 x d n hn i).source := by
  obtain ⟨i,hi⟩ := outgoingFixedBoundaryChart_cover x d n hn p
  exact ⟨i,(outgoingBoundaryChartE3_source x d n hn i).symm ▸ hi⟩

theorem outgoingCylinderCharts_cover (p : OutgoingCylinder x d n) :
    ∃ i, p ∈ (outgoingCylinderChartE4 x d n hn i).source := by
  obtain ⟨i,hi⟩ := outgoingCylinderChart_cover x d n hn (fun _ => 0) p
  exact ⟨(i,0),(outgoingCylinderChartE4_source x d n hn (i,0)).symm ▸ hi⟩

def outgoingBoundaryPhysicalCore (q : ℕ) :=
  physicalCore x d S hS hAb anchor D26 𝓘(ℝ,BoundaryCoord) (outgoingBoundaryChartE3 x d n hn)
    (outgoingBoundaryCharts_cover x d hn) (outgoingBoundaryFiniteDiffeomorph x d n hn) q

def outgoingBoundaryPhysicalD (q : ℕ) :=
  physicalD x d S hS hAb anchor D26 𝓘(ℝ,BoundaryCoord) (outgoingBoundaryChartE3 x d n hn)
    (outgoingBoundaryCharts_cover x d hn) (outgoingBoundaryFiniteDiffeomorph x d n hn) q

theorem outgoingBoundaryPhysicalD_square (q : ℕ) :
    (outgoingBoundaryPhysicalD x d S hS hAb anchor D26 hn (q+1)).comp
      (outgoingBoundaryPhysicalD x d S hS hAb anchor D26 hn q) = 0 :=
  physicalD_square x d S hS hAb anchor D26 𝓘(ℝ,BoundaryCoord) (outgoingBoundaryChartE3 x d n hn)
    (outgoingBoundaryCharts_cover x d hn) (outgoingBoundaryFiniteDiffeomorph x d n hn) q

def outgoingCylinderPhysicalCore (q : ℕ) :=
  physicalCore x d S hS hAb anchor D26 OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
    (outgoingCylinderCharts_cover x d hn) (outgoingCylinderFiniteDiffeomorph x d n hn) q

def outgoingCylinderPhysicalD (q : ℕ) :=
  physicalD x d S hS hAb anchor D26 OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
    (outgoingCylinderCharts_cover x d hn) (outgoingCylinderFiniteDiffeomorph x d n hn) q

theorem outgoingCylinderPhysicalD_square (q : ℕ) :
    (outgoingCylinderPhysicalD x d S hS hAb anchor D26 hn (q+1)).comp
      (outgoingCylinderPhysicalD x d S hS hAb anchor D26 hn q) = 0 :=
  physicalD_square x d S hS hAb anchor D26 OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
    (outgoingCylinderCharts_cover x d hn) (outgoingCylinderFiniteDiffeomorph x d n hn) q
end OutgoingCylinders

section IncomingCap

def incomingMatchedCharts :=
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  coverPartialDiffeomorph
    (P037IncomingShort.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingShort.charts_smooth x d B.gamma B.gamma_pos B.gamma_lt_width.le)

def incomingCapPhysicalCore (q : ℕ) :=
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  physicalCore x d S hS hAb anchor D26 (𝓡 4) (incomingMatchedCharts x d S anchor hn B)
    (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingGeometry.shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n) q

def incomingCapPhysicalD (q : ℕ) :=
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  physicalD x d S hS hAb anchor D26 (𝓡 4) (incomingMatchedCharts x d S anchor hn B)
    (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingGeometry.shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n) q

theorem incomingCapPhysicalD_square (q : ℕ) :
    (incomingCapPhysicalD x d S hS hAb anchor D26 hn B (q+1)).comp
      (incomingCapPhysicalD x d S hS hAb anchor D26 hn B q) = 0 := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact physicalD_square x d S hS hAb anchor D26 (𝓡 4) (incomingMatchedCharts x d S anchor hn B)
    (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingGeometry.shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n) q
end IncomingCap

section OutgoingCap
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn

def outgoingMatchedCharts :=
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  coverPartialDiffeomorph (P037OutgoingAtlas.charts x d n hn S anchor B)
    (P037OutgoingAtlas.charts_cover x d n hn S anchor B)
    (P037OutgoingAtlas.charts_smooth x d n hn S anchor B hS)

def outgoingCapFiniteDiffeomorph (k : ZMod n) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    Diffeomorph (𝓡 4) (𝓡 4) (ActualOutgoingAuxiliaryNativeCap x d n hn)
      (ActualOutgoingAuxiliaryNativeCap x d n hn) ∞ := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact nativeFiniteDiffeomorph (𝓡 4) (outgoingActualPositiveDeckHomeomorph x d n hn)
    (P037OutgoingDeck.positiveDeck_smooth x d n hn S anchor B hS)
    (outgoingActualPositiveDeck_iterate_period x d n hn) k

def outgoingCapPhysicalCore (q : ℕ) :=
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  physicalCore x d S hS hAb anchor D26 (𝓡 4) (outgoingMatchedCharts x d S hS anchor hn B)
    (P037OutgoingAtlas.charts_cover x d n hn S anchor B)
    (outgoingCapFiniteDiffeomorph x d S hS anchor hn B) q

def outgoingCapPhysicalD (q : ℕ) :=
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  physicalD x d S hS hAb anchor D26 (𝓡 4) (outgoingMatchedCharts x d S hS anchor hn B)
    (P037OutgoingAtlas.charts_cover x d n hn S anchor B)
    (outgoingCapFiniteDiffeomorph x d S hS anchor hn B) q

theorem outgoingCapPhysicalD_square (q : ℕ) :
    (outgoingCapPhysicalD x d S hS hAb anchor D26 hn B (q+1)).comp
      (outgoingCapPhysicalD x d S hS hAb anchor D26 hn B q) = 0 := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact physicalD_square x d S hS hAb anchor D26 (𝓡 4) (outgoingMatchedCharts x d S hS anchor hn B)
    (P037OutgoingAtlas.charts_cover x d n hn S anchor B)
    (outgoingCapFiniteDiffeomorph x d S hS anchor hn B) q
end OutgoingCap

#print axioms outgoingCapPhysicalD
#print axioms incomingCapPhysicalD
#print axioms outgoingCylinderPhysicalD
#print axioms incomingCylinderPhysicalD
#print axioms outgoingBoundaryPhysicalD
#print axioms incomingBoundaryPhysicalD
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ActualNative
