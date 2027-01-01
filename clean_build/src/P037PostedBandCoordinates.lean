import P037ActualBandCoordinates

/-! The local reflection above is now identified with the chart expression
of the actual global cap/cylinder partial diffeomorphism. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandCoordinates
open P037OpenPartial P037BandPoints P037MetricGluing P037BandMaps P037NativeAtlas
open P037OutgoingCalibration Geometry.GG41Product Geometry.GG41ProductMeasure Geometry.GG41Original
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open KnotHolonomy.Dots.SharedGeometry

section Posted
variable {U M N X E H F K G L Q R : Type*}
  [TopologicalSpace U] [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H U]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K] [ChartedSpace K M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace L] [ChartedSpace L N]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [TopologicalSpace R] [ChartedSpace R X]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {I' : ModelWithCorners ℝ G L} {J' : ModelWithCorners ℝ Q R}
  (b : PartialDiffeomorph I J U M ∞) (c : PartialDiffeomorph I I' U N ∞)
  (r : PartialDiffeomorph J J' M X ∞)

theorem postedSpan_source (q : M) (hr : q ∈ r.source) (hq : q ∈ (b.symm.trans c).source) :
    r q ∈ ((b.trans r).symm.trans c).source := by
  have he : r.symm (r q) = q := r.left_inv hr
  change (r q ∈ r.target ∧ r.symm (r q) ∈ b.target) ∧ b.symm (r.symm (r q)) ∈ c.source
  rw [he]
  exact ⟨⟨r.map_source hr,hq.1⟩,hq.2⟩

theorem postedSpan_value (q : M) (hr : q ∈ r.source) :
    ((b.trans r).symm.trans c) (r q) = (b.symm.trans c) q := by
  have he : r.symm (r q) = q := r.left_inv hr
  change c (b.symm (r.symm (r q))) = c (b.symm q)
  rw [he]
end Posted

section Charts
variable {Y E H X : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [ChartedSpace H Y] (I : ModelWithCorners ℝ E H) [IsManifold I ∞ Y]
  [TopologicalSpace X] [ChartedSpace E4 X]
  (γ : ℝ) (hγ : 0 < γ)
variable (f : PartialDiffeomorph (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E4) (Y × gg40SignedTailTime γ) E4 ∞)
  (c : PartialDiffeomorph (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E4) (Y × ℝ) E4 ∞)
  (r : PartialDiffeomorph (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E4) (Y × gg40SignedTailTime γ) X ∞)
  (C : PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) X E4 ∞)
  (hr : r.source=univ) (hC : ∀ z, C.symm z = r (f.symm z)) (hCt : C.target=f.target)

def postedTransition : PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) E4 E4 ∞ :=
  (C.symm.trans (((bandToSigned I γ hγ).trans r).symm.trans (bandToCylinder I γ hγ))).trans c

include hr hC hCt in
theorem postedTransition_source_of (z : E4) (hz : z ∈ (actualTransition I γ hγ f c).source) :
    z ∈ (postedTransition I γ hγ c r C).source := by
  have hq : f.symm z ∈ r.source := by rw [hr];trivial
  have hm := postedSpan_source (bandToSigned I γ hγ) (bandToCylinder I γ hγ) r (f.symm z) hq hz.1.2
  have hv := postedSpan_value (bandToSigned I γ hγ) (bandToCylinder I γ hγ) r (f.symm z) hq
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact hCt.symm ▸ hz.1.1
  · change C.symm z ∈ (((bandToSigned I γ hγ).trans r).symm.trans (bandToCylinder I γ hγ)).source
    rw [hC]
    exact hm
  · change c.source (((bandToSigned I γ hγ).trans r).symm.trans (bandToCylinder I γ hγ) (C.symm z))
    rw [hC,hv]
    exact hz.2

include hr hC in
theorem postedTransition_value (z : E4) :
    postedTransition I γ hγ c r C z = actualTransition I γ hγ f c z := by
  have hq : f.symm z ∈ r.source := by rw [hr];trivial
  change c ((((bandToSigned I γ hγ).trans r).symm.trans (bandToCylinder I γ hγ)) (C.symm z)) = _
  rw [hC,postedSpan_value _ _ _ _ hq]
  rfl
end Charts

open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open Geometry.GG41 Geometry.GG25Canonical P037ActualNative
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

/-- Actual outgoing global cap/cylinder copy in the actual native charts. -/
def outgoingGlobalTransition (ia : OutgoingChartIndex x d n hn × ℝ) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) E4 E4 ∞ := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact (((P037OutgoingCalibration.actualCharts x d n hn S anchor B hS (.inr ia)).symm.trans
    (outgoingCapCylinder x d n hn S anchor B hS)).trans
    (outgoingCylinderChartE4 x d n hn (ia.1,-ia.2)))

theorem outgoingGlobalTransition_source (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z ∈ (outgoingTransition x d n hn S anchor B ia).source) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    z ∈ (outgoingGlobalTransition x d n hn S anchor B hS ia).source := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact postedTransition_source_of 𝓘(ℝ,BoundaryCoord) B.gamma B.gamma_pos
    (P037OutgoingAtlas.tailChart x d n hn S anchor B ia)
    (outgoingCylinderChartE4 x d n hn (ia.1,-ia.2))
    (P037Postings.outgoingTailPosting x d n hn S anchor B hS)
    (P037OutgoingCalibration.actualCharts x d n hn S anchor B hS (.inr ia))
    (P037Postings.outgoingTailPosting_source x d n hn S anchor B hS) (fun _ => rfl) rfl z hz

theorem outgoingGlobalTransition_value (ia : OutgoingChartIndex x d n hn × ℝ) (z : E4) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    outgoingGlobalTransition x d n hn S anchor B hS ia z = outgoingTransition x d n hn S anchor B ia z := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact postedTransition_value 𝓘(ℝ,BoundaryCoord) B.gamma B.gamma_pos
    (P037OutgoingAtlas.tailChart x d n hn S anchor B ia)
    (outgoingCylinderChartE4 x d n hn (ia.1,-ia.2))
    (P037Postings.outgoingTailPosting x d n hn S anchor B hS)
    (P037OutgoingCalibration.actualCharts x d n hn S anchor B hS (.inr ia))
    (P037Postings.outgoingTailPosting_source x d n hn S anchor B hS) (fun _ => rfl) z

/-- The unchanged incoming quotient and the short same-B chart family. -/
def incomingActualChart (ia : IncomingChartIndex × ℝ) :=
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  P037SmoothGluing.coverPartialDiffeomorph
    (P037IncomingShort.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingShort.charts_smooth x d B.gamma B.gamma_pos B.gamma_lt_width.le) (.inr ia)

def incomingGlobalTransition (ia : IncomingChartIndex × ℝ) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) E4 E4 ∞ := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact (((incomingActualChart x d n hn S anchor B ia).symm.trans
    (incomingCapCylinder x d n hn S anchor B)).trans (incomingCylinderChartE4 (ia.1,-ia.2)))

theorem incomingGlobalTransition_source (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ (incomingTransition x d n hn S anchor B ia).source) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    z ∈ (incomingGlobalTransition x d n hn S anchor B ia).source := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact postedTransition_source_of (𝓡 3) B.gamma B.gamma_pos
    (P037IncomingShort.tailChart x d B.gamma B.gamma_pos ia)
    (incomingCylinderChartE4 (ia.1,-ia.2))
    (P037IncomingGeometry.shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (incomingActualChart x d n hn S anchor B ia)
    (P037IncomingGeometry.shortTailPosting_source x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (fun _ => rfl) rfl z hz

theorem incomingGlobalTransition_value (ia : IncomingChartIndex × ℝ) (z : E4) :
    letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
    incomingGlobalTransition x d n hn S anchor B ia z = incomingTransition x d n hn S anchor B ia z := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  exact postedTransition_value (𝓡 3) B.gamma B.gamma_pos
    (P037IncomingShort.tailChart x d B.gamma B.gamma_pos ia)
    (incomingCylinderChartE4 (ia.1,-ia.2))
    (P037IncomingGeometry.shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (incomingActualChart x d n hn S anchor B ia)
    (P037IncomingGeometry.shortTailPosting_source x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (fun _ => rfl) z

#print axioms outgoingGlobalTransition_source
#print axioms outgoingGlobalTransition_value
#print axioms incomingGlobalTransition_source
#print axioms incomingGlobalTransition_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandCoordinates
