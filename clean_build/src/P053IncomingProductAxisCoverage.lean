import P053IncomingProductRegularTensor
import P053IncomingFixedSheetTensor

/-! Every actual incoming axis point at time greater than one belongs
to the source of a genuine root/full-lift coordinate change. The centre
is obtained from the original root-sphere formula and the actual P003
full lift. No coverage or inverse branch is supplied as a hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingProductAxis
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotNormalFrame
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingRootTube001 SourceActualIncomingRootBallParameter001
open SourceActualIncomingFrameRoot001
open Geometry.GG41 Geometry.GG41Original P037ActualNative
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open _root_.P053.IncomingRootProductCoordinates _root_.P053.IncomingNativeCoordinateChange

def rootCentre (circle : Circle) : incomingRootTubeDomain circle :=
  ⟨(circle,0),(incomingRootTubeDomain_iff circle _).mpr
    ⟨by simpa only [norm_zero] using tubeRadius_pos unknotRepresentative,
      incomingCircleRootDomain_center circle⟩⟩

theorem rootCentre_value (n : ℕ) (hn : 0 < n) (circle : Circle) :
    ((incomingRootSphereDiffeomorph n hn circle) (rootCentre circle)).val =
      unknotRepresentative circle := by
  apply Subtype.ext
  rw [incomingRootSphereDiffeomorph_value]
  change incomingRootSphereVector n hn circle circle
    (Complex.orthonormalBasisOneI.repr.symm 0) = ambientPosition unknotRepresentative circle
  rw [map_zero]
  exact incomingRootSphereVector_axis n hn circle circle

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)

include hS in
theorem axis_coverage (ia : IncomingChartIndex × ℝ) (z : Model 4)
    (hz : z ∈ P053IncomingRegularTensor.deepDomain ia)
    (haxis : z ∉ P053IncomingRegularTensor.regularLocus ia) :
    ∃ (c : Completion.Surface d.disk) (b : normalBase)
      (L : FullLift S.completion (S.atlas.charts c).chart false n b) (circle : Circle),
      z ∈ (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia).source ∧
      normalProjection
        (coordinateChange n hn circle S.completion (S.atlas.charts c).chart b L ia z) = 0 := by
  classical
  have hy : ((incomingCylinderChartE4 ia).symm z).1 ∈ range unknotRepresentative :=
    Classical.not_not.mp haxis
  obtain ⟨circle,hcircle⟩ := hy
  have ht : (1 : ℝ) < ((incomingCylinderChartE4 ia).symm z).2 := hz.2
  have hpos : (0 : ℝ) < ((incomingCylinderChartE4 ia).symm z).2 := zero_lt_one.trans ht
  let t : Completion.PositiveTime :=
    ⟨((incomingCylinderChartE4 ia).symm z).2,hpos⟩
  let c := BoundaryConnectionRestriction.endSurfacePoint (d := d.disk) false t circle
  let L : FullLift S.completion (S.atlas.charts c).chart false n (circle,t) :=
    actualFullLift S hS false t ht circle
  let q : incomingRootSphereImage circle × Completion.PositiveTime :=
    ((incomingRootSphereDiffeomorph n hn circle) (rootCentre circle),t)
  have hqroot : nativeSource n hn circle q = ((circle,0),t) := by
    change (((incomingRootSphereDiffeomorph n hn circle).symm
      ((incomingRootSphereDiffeomorph n hn circle) (rootCentre circle))).val,t) = _
    rw [Diffeomorph.symm_apply_apply]
    rfl
  have hq : q ∈ nativeLiftDomain n hn circle S.completion (S.atlas.charts c).chart
      (circle,t) L := by
    change nativeSource n hn circle q ∈ L.chart.source
    rw [hqroot]
    exact L.axis_mem
  have hinc : q ∈ (boundaryInclusion n hn circle).source := by
    simp only [boundaryInclusion,_root_.P053.OpenSubtypeDiffeomorph.product_source,
      _root_.P053.OpenSubtypeDiffeomorph.inclusion_source,mem_prod,mem_univ,and_self]
  have hread : boundaryInclusion n hn circle q = (incomingCylinderChartE4 ia).symm z := by
    apply Prod.ext
    · exact (rootCentre_value n hn circle).trans hcircle
    · rfl
  have hparameter : parameter n hn circle ia z = q := by
    change (boundaryInclusion n hn circle).symm ((incomingCylinderChartE4 ia).symm z) = q
    rw [← hread]
    exact (boundaryInclusion n hn circle).left_inv hinc
  have hsource : z ∈ (coordinateChange n hn circle S.completion
      (S.atlas.charts c).chart (circle,t) L ia).source := by
    refine ⟨hz.1,?_,?_⟩
    · change (incomingCylinderChartE4 ia).symm z ∈ (boundaryInclusion n hn circle).target
      rw [← hread]
      exact (boundaryInclusion n hn circle).map_source hinc
    · change parameter n hn circle ia z ∈
        (nativeLiftChart n hn circle S.completion (S.atlas.charts c).chart (circle,t) L).source
      rw [hparameter,nativeLiftChart_source]
      exact hq
  refine ⟨c,(circle,t),L,circle,hsource,?_⟩
  apply norm_eq_zero.mp
  change ‖normalProjection (L.chart (nativeSource n hn circle (parameter n hn circle ia z)))‖ = 0
  rw [hparameter,L.normal_norm _ hq,hqroot]
  exact norm_zero

#print axioms rootCentre_value
#print axioms axis_coverage
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingProductAxis
