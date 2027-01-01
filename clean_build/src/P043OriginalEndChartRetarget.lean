import P043OriginalEndReferenceTransport

/-! Retarget the all-time native end lift to any actual original normal
chart containing the requested axis point. This supplies the inverse
direction in that original chart, without selecting a different carrier. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P043OriginalEndReferenceTransport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261125.P003 BoundaryActualFullLift
open BoundaryConnectionRestriction BoundaryNativeEndChart BoundaryNativeEndFullChart
open BoundaryFullNativeCover
open BoundaryActualNormalIsometry (axisBasePoint)
open KnotHolonomy.P043OriginalFullEndLift
open KnotHolonomy.ContractRevision20261117.SourceForward0306 P037BandMaps
universe u v w w'
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  {S : ASDSetup.Raw.{u} d n omega}
  {Y : Type v} [TopologicalSpace Y]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w'} [TopologicalSpace H] [ChartedSpace H Y]
  {I : ModelWithCorners ℝ E H} {pi : Y → UnitS3} {side : Bool}
  {s : Completion.Surface d} (L : ReferenceLift S I pi side s)
  (hS : S.GeometryConditions)

theorem translated_center (y : Y) (r : Completion.PositiveTime) (hr : 1<r.val)
    (c : Circle) (hp : (y,r.val)∈L.chart.source)
    (hy : pi y=endKnot (K:=K) side c) (t : Completion.PositiveTime)
    {s' : Completion.Surface d}
    (F' : FullLift S.completion (S.atlas.charts s').chart side n (c,t)) :
    (y,t.val)∈(translated L (referenceFullLift L hS y r hr c hp hy) F'
      (t.val-r.val)).chart.source := by
  let F := referenceFullLift L hS y r hr c hp hy
  let a := t.val-r.val
  have hshift : productTranslate I (-a) (y,t.val)=(y,r.val) := by
    apply Prod.ext
    · rfl
    · change -(t.val-r.val)+t.val=r.val
      ring
  have haxis : F.chart (axisBasePoint (c,r))=L.chart (y,r.val) :=
    referenceFullLift_axis L hS y r hr c hp hy
  have htarget : L.chart (y,r.val)∈F.chart.target := by
    rw [←haxis]
    exact F.chart.map_source F.axis_mem
  have htube : toTube L F (y,r.val)=axisBasePoint (c,r) := by
    change F.chart.symm (L.chart (y,r.val))=_
    rw [←haxis]
    exact F.chart.left_inv F.axis_mem
  have htime : a+r.val=t.val := by dsimp [a];ring
  have hpos : 0<a+r.val := by rw [htime];exact t.property
  have hnew := shift_axis a c r t htime
  change (y,t.val)∈(translateReference L F F' a).source
  refine ⟨mem_univ _,?_⟩
  change productTranslate I (-a) (y,t.val)∈
    ((toTube L F).trans ((P043OriginalFullEndLift.shift a).trans F'.chart)).source
  rw [hshift]
  refine ⟨⟨hp,htarget⟩,?_,?_⟩
  · change toTube L F (y,r.val)∈(P043OriginalFullEndLift.shift a).source
    rw [htube]
    exact (shift_source_iff a _).mpr hpos
  · change P043OriginalFullEndLift.shift a (toTube L F (y,r.val))∈F'.chart.source
    rw [htube,hnew]
    exact F'.axis_mem

def atChartTime (y : Y) (r : Completion.PositiveTime) (hr : 1<r.val)
    (c : Circle) (hp : (y,r.val)∈L.chart.source)
    (hy : pi y=endKnot (K:=K) side c) (t : Completion.PositiveTime) (ht : 1<t.val)
    (s' : Completion.Surface d)
    (hTarget : fullEndTubePoint (d:=d) side (axisBasePoint (c,t))∈
      (S.atlas.charts s').chart.chart.target) : ReferenceLift S I pi side s' :=
  translated L (referenceFullLift L hS y r hr c hp hy)
    (atOriginalChart S hS s' side t ht c hTarget) (t.val-r.val)

theorem atChartTime_center (y : Y) (r : Completion.PositiveTime) (hr : 1<r.val)
    (c : Circle) (hp : (y,r.val)∈L.chart.source)
    (hy : pi y=endKnot (K:=K) side c) (t : Completion.PositiveTime) (ht : 1<t.val)
    (s' : Completion.Surface d)
    (hTarget : fullEndTubePoint (d:=d) side (axisBasePoint (c,t))∈
      (S.atlas.charts s').chart.chart.target) :
    (y,t.val)∈(atChartTime L hS y r hr c hp hy t ht s' hTarget).chart.source :=
  translated_center L hS y r hr c hp hy t (atOriginalChart S hS s' side t ht c hTarget)

theorem atChartTime_value (y : Y) (r : Completion.PositiveTime) (hr : 1<r.val)
    (c : Circle) (hp : (y,r.val)∈L.chart.source)
    (hy : pi y=endKnot (K:=K) side c) (t : Completion.PositiveTime) (ht : 1<t.val)
    (s' : Completion.Surface d)
    (hTarget : fullEndTubePoint (d:=d) side (axisBasePoint (c,t))∈
      (S.atlas.charts s').chart.chart.target)
    (z : Model 4) (hz : z∈uniformizingSource S.completion n (S.atlas.charts s').chart)
    (hz0 : normalProjection z=0)
    (he : uniformizingMap S.completion n (S.atlas.charts s').chart z=
      fullEndTubePoint (d:=d) side (axisBasePoint (c,t))) :
    (atChartTime L hS y r hr c hp hy t ht s' hTarget).chart (y,t.val)=z := by
  let F' := atOriginalChart S hS s' side t ht c hTarget
  let L' := atChartTime L hS y r hr c hp hy t ht s' hTarget
  have hc := atChartTime_center L hS y r hr c hp hy t ht s' hTarget
  have hzero := reference_axis_zero L' y t c hc hy
  have hphys : uniformizingMap S.completion n (S.atlas.charts s').chart (L'.chart (y,t.val))=
      fullEndTubePoint (d:=d) side (axisBasePoint (c,t)) := by
    rw [L'.physical _ hc]
    simp only [fullEndTubePoint,axisBasePoint,KnotHolonomy.Family.KnotTubeMap.tubeMap_zero,hy]
  exact (axis_coordinate_eq F' _ (L'.maps hc) hzero hphys).symm.trans
    (axis_coordinate_eq F' z hz hz0 he)

#print axioms translated_center
#print axioms atChartTime_value
end KnotHolonomy.P043OriginalEndReferenceTransport
