import P043CoreCapCylinderPositiveMetric


/-! Every actual full short-tail point lies in a matched pair of original
positive cap/cylinder charts. This includes all native isotropy axes. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderMatchedCharts
open P037NativeAtlas P037OrientedCharts P037OrientedGeometry
universe u v

theorem index_cover {M ι : Type v} {E H : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) {m : ℕ} [NeZero m]
    (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
    (cal : CalibrationData I C) (i : ι) (p : M) (hp : p∈(C i).source) :
    ∃b,p∈(charts I C cal (i,b)).source := by
  rcases (sq_eq_one_iff).mp (cal.square i ⟨p,hp⟩) with h|h
  · refine ⟨true,?_⟩
    rw [charts,refinedChart_source]
    exact ⟨⟨p,hp⟩,h,rfl⟩
  · refine ⟨false,?_⟩
    rw [charts,refinedChart_source]
    exact ⟨⟨p,hp⟩,h,rfl⟩

open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open P037ActualNative P037IncomingGeometry P037IncomingAuxiliary P037IncomingShort
open P037ProductCalibration P037OutgoingCalibration
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)

section Incoming
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "D" => incomingCylinderChartE4
local notation "cc" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "dc" => incomingCylinderData
local notation "C'" => P037OrientedGeometry.charts (𝓡 4) C cc
local notation "D'" => P037OrientedGeometry.charts SphereTimeModel D dc

theorem incoming (q : ShortTail B.gamma) : letI := CS;
    ∃(ia : IncomingChartIndex×ℝ) (a b : Bool),
      shortTailPoint x d B.gamma B.gamma_lt_width.le q∈(C' (.inr ia,a)).source ∧
      (q.1,2-q.2.val)∈(D' ((ia.1,-ia.2),b)).source := by
  letI := CS
  obtain ⟨ia,hq⟩ := P037IncomingShort.tailChart_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le q
  have hc : shortTailPoint x d B.gamma B.gamma_lt_width.le q∈(C (.inr ia)).source :=
    ⟨q,hq,rfl⟩
  have hd : (q.1,2-q.2.val)∈(D (ia.1,-ia.2)).source := by
    rw [incomingCylinderChartE4_source]
    exact ⟨P037IncomingTailCalibration.tailChart_boundary_source x d B.gamma B.gamma_pos
      B.gamma_lt_width.le ia q hq,mem_univ _⟩
  obtain ⟨a,ha⟩ := index_cover (𝓡 4) C cc (.inr ia)
    (shortTailPoint x d B.gamma B.gamma_lt_width.le q) hc
  obtain ⟨b,hb⟩ := index_cover SphereTimeModel D dc (ia.1,-ia.2) (q.1,2-q.2.val) hd
  exact ⟨ia,a,b,ha,hb⟩
end Incoming

section Outgoing
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "C" => P037OutgoingCalibration.actualCharts x d n hn S anchor B hS
local notation "D" => outgoingCylinderChartE4 x d n hn
local notation "cc" => P037OutgoingCalibration.calibration x d n hn S anchor B hS
local notation "dc" => outgoingCylinderData x d n hn
local notation "C'" => P037OrientedGeometry.charts (𝓡 4) C cc
local notation "D'" => P037OrientedGeometry.charts OutgoingNativeProductModel D dc

theorem outgoing (q : OutgoingBoundary x d n×gg40SignedTailTime B.gamma) : letI := CS;
    ∃(ia : OutgoingChartIndex x d n hn×ℝ) (a b : Bool),
      actualGG40SignedTailPosting x d n hn S anchor B q∈(C' (.inr ia,a)).source ∧
      (q.1,2-q.2.val)∈(D' ((ia.1,-ia.2),b)).source := by
  letI := CS
  obtain ⟨ia,hq⟩ := P037OutgoingAtlas.tailChart_cover x d n hn S anchor B q
  have hc : actualGG40SignedTailPosting x d n hn S anchor B q∈(C (.inr ia)).source :=
    ⟨q,hq,rfl⟩
  have hd : (q.1,2-q.2.val)∈(D (ia.1,-ia.2)).source := by
    rw [outgoingCylinderChartE4_source]
    exact ⟨P037OutgoingCalibration.tailChart_original_source x d n hn S anchor B ia q hq,mem_univ _⟩
  obtain ⟨a,ha⟩ := index_cover (𝓡 4) C cc (.inr ia)
    (actualGG40SignedTailPosting x d n hn S anchor B q) hc
  obtain ⟨b,hb⟩ := index_cover OutgoingNativeProductModel D dc (ia.1,-ia.2) (q.1,2-q.2.val) hd
  exact ⟨ia,a,b,ha,hb⟩
end Outgoing

#print axioms incoming
#print axioms outgoing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderMatchedCharts
