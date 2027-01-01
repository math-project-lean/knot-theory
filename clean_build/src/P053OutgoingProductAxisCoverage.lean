import P053OutgoingOriginalFullMetricChange

/-! Every actual outgoing product axis point has a genuine fixed-sheet
coordinate neighborhood. The root is the original cap boundary root,
the four-dimensional lift is P003's actualFullLift, and the selected
product chart is the original requested chart. The regular locus agrees
with the original native off-axis locus throughout each such source. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingAxisCoverage
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapNormalCharts SourceActualCapBoundaryNormalTrivialization
open SourceActualCapNativeRootMetric SourceCapBoundaryRootData
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open BoundaryConnectionRestriction
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product
open P037OriginalProduct P037ActualNative
open KnotHolonomy.P002I02 P053OutgoingDeepEnd
open _root_.P053.OutgoingNativeCoordinateChange

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) :=
  outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

section Fixed
variable (R : CapMetricRootData x d n) (cap : CapSurface x)
  (a₀ : CapSmoothFullDomain x d cap)
  (y₀ : fixedSheetBoundaryDomain x d n hn R cap a₀)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (c : Completion.Surface d.disk) (b : normalBase)
  (L : FullLift S.completion (S.atlas.charts c).chart true n b)
  (ia : OutgoingChartIndex x d n hn × ℝ)

/-- Both regular-locus implications use the same original physical
square, including the original surface preimage law. -/
theorem coordinate_regular_iff (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source) :
    coordinateChange x d n hn R cap a₀ y₀ S c b L ia z ∈
      originalNativeOffAxisSet S (.inl c) ↔
    ((outgoingCylinderChartE4 x d n hn ia).symm z).1 ∈ outgoingRegularBoundaryOpen x d n := by
  constructor
  · intro hoff
    rw [parameter_readback x d n hn R cap a₀ y₀ S c b L ia z hz]
    exact _root_.P053.OutgoingOriginalMetricChange.parameter_regular
      x d n hn R cap a₀ y₀ S c b L ia z hz hoff
  · intro hreg
    have hq : (parameter x d n hn R cap a₀ y₀ ia z).1.val ∈
        outgoingRegularBoundaryOpen x d n := by
      simpa only [parameter_readback x d n hn R cap a₀ y₀ S c b L ia z hz] using hreg
    refine ⟨L.target_uniform (image_native x d n hn R cap a₀ y₀ S c b L ia z hz),?_⟩
    intro hsurf
    apply hq
    have hs : ((parameter x d n hn R cap a₀ y₀ ia z).1.val.val.2,
        (parameter x d n hn R cap a₀ y₀ ia z).2) ∈
        Completion.outerOpenEnd d.disk ⁻¹' range (Completion.surfaceMap d.disk) := by
      change uniformizingMap S.completion n (S.atlas.charts c).chart
        (coordinateChange x d n hn R cap a₀ y₀ S c b L ia z) ∈
          range (Completion.surfaceMap d.disk) at hsurf
      rw [physical_square x d n hn R cap a₀ y₀ S c b L ia z hz] at hsurf
      exact hsurf
    rw [S.completion.outerOpenEnd_surface_preimage] at hs
    exact hs

theorem coordinate_normal_ne_zero_iff (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (coordinateChange x d n hn R cap a₀ y₀ S c b L ia).source) :
    normalProjection (coordinateChange x d n hn R cap a₀ y₀ S c b L ia z) ≠ 0 ↔
    ((outgoingCylinderChartE4 x d n hn ia).symm z).1 ∈ outgoingRegularBoundaryOpen x d n := by
  constructor
  · intro hnormal
    apply (coordinate_regular_iff x d n hn R cap a₀ y₀ S c b L ia z hz).mp
    exact (originalOffAxis_iff_normalProjection_ne_zero S.bundle (S.atlas.charts c)).mpr
      ⟨L.target_uniform (image_native x d n hn R cap a₀ y₀ S c b L ia z hz),hnormal⟩
  · intro hreg
    exact ((originalOffAxis_iff_normalProjection_ne_zero S.bundle (S.atlas.charts c)).mp
      ((coordinate_regular_iff x d n hn R cap a₀ y₀ S c b L ia z hz).mpr hreg)).2
end Fixed

variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)

/-- An arbitrary original product chart at an arbitrary actual outgoing
axis point and deep time is covered by an actual four-dimensional root
lift. No local coordinate map or axis frame is supplied as a premise. -/
theorem actual_axis_coordinate_coverage
    (y : OutgoingBoundary x d n) (hy : y.val.2 ∈ range d.representative)
    (t : Completion.PositiveTime) (ht : 1 < t.val)
    (ia : OutgoingChartIndex x d n hn × ℝ) (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hz : z ∈ (outgoingCylinderChartE4 x d n hn ia).target)
    (hb : (outgoingCylinderChartE4 x d n hn ia).symm z = (y,t.val)) :
    ∃ cap : CapSurface x, ∃ a₀ : CapSmoothFullDomain x d cap, ∃ circle : Circle,
    ∃ hdom : y ∈ fixedSheetBoundaryDomain x d n hn
      (capActualBoundaryRoot x d n hn circle) cap a₀,
      let L := actualFullLift S hS true t ht circle
      let F := coordinateChange x d n hn (capActualBoundaryRoot x d n hn circle)
        cap a₀ ⟨y,hdom⟩ S (endSurfacePoint true t circle) (circle,t) L ia
      z ∈ F.source ∧ normalProjection (F z) = 0 := by
  obtain ⟨cap,a₀,circle,hdom,haxis⟩ := exists_fixedSheet_axis_data x d n hn y hy
  let R := capActualBoundaryRoot x d n hn circle
  let L := actualFullLift S hS true t ht circle
  let y₀ : fixedSheetBoundaryDomain x d n hn R cap a₀ := ⟨y,hdom⟩
  let Q : fixedSheetBoundaryDomain x d n hn R cap a₀ × Completion.PositiveTime := (y₀,t)
  let I := boundaryInclusion x d n hn R cap a₀ y₀
  let F := coordinateChange x d n hn R cap a₀ y₀ S
    (endSurfacePoint true t circle) (circle,t) L ia
  have hQI : Q ∈ I.source := by
    simp only [I,boundaryInclusion,_root_.P053.OpenSubtypeDiffeomorph.product_source,
      _root_.P053.OpenSubtypeDiffeomorph.inclusion_source,mem_prod,mem_univ,and_self]
  have hIQ : I Q = (outgoingCylinderChartE4 x d n hn ia).symm z := hb.symm
  have htarget : (outgoingCylinderChartE4 x d n hn ia).symm z ∈ I.target :=
    hIQ ▸ I.map_source hQI
  have hparam : parameter x d n hn R cap a₀ y₀ ia z = Q := by
    change I.symm ((outgoingCylinderChartE4 x d n hn ia).symm z) = Q
    rw [← hIQ]
    exact I.left_inv hQI
  have hQ : fixedSheetProduct x d n hn R cap a₀ Q ∈ L.chart.source := by
    change (fixedSheetTube x d n hn R cap a₀ y,t) ∈ L.chart.source
    rw [haxis]
    exact L.axis_mem
  have hF : z ∈ F.source := by
    refine ⟨hz,htarget,?_⟩
    change parameter x d n hn R cap a₀ y₀ ia z ∈
      (nativeLiftChart x d n hn R cap a₀ y₀ S
        (endSurfacePoint true t circle) (circle,t) L).source
    rw [hparam,nativeLiftChart_source]
    exact hQ
  refine ⟨cap,a₀,circle,hdom,hF,?_⟩
  apply norm_eq_zero.mp
  have hnorm := L.normal_norm (fixedSheetProduct x d n hn R cap a₀ Q) hQ
  change ‖normalProjection (L.chart (fixedSheetProduct x d n hn R cap a₀ Q))‖ =
    ‖(fixedSheetTube x d n hn R cap a₀ y).2‖ at hnorm
  have hvalue : F z = L.chart (fixedSheetProduct x d n hn R cap a₀ Q) := by
    change fixedSheetLift x d n hn R cap a₀ S
      (endSurfacePoint true t circle) (circle,t) L
      (parameter x d n hn R cap a₀ y₀ ia z) = _
    rw [hparam]
    rfl
  change ‖normalProjection (F z)‖ = 0
  rw [hvalue,hnorm,haxis]
  exact norm_zero

#print axioms coordinate_regular_iff
#print axioms coordinate_normal_ne_zero_iff
#print axioms actual_axis_coordinate_coverage
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingAxisCoverage
