import SC25CubeSupportGeometry
import SC25CanonicalCollar

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set CategoryTheory DifferentialGeometry.Topology Manifold
open scoped Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local instance : T2Space (GC01.ActualAuxiliaryDouble x d n hn) :=
  GC01.actualAuxiliaryDouble_hausdorff x d n hn

abbrev originalFilledChart (p : SC01.Filled x d n) : PartialEquiv (SC01.Filled x d n) E4 := by
  letI := capFilledChartedSpace x d n hn
  exact extChartAt (𝓡∂4) p

def centeredDoubleInteriorChart (p : SC01.Filled x d n) :
    OpenPartialHomeomorph (GC01.ActualAuxiliaryDouble x d n hn) E4 :=
  PD05.recenteredLocalChart
    (PD05.convertChartModel GC01.tangentNormalSplit4.symm
      (GC01.actualDoubleInteriorChart x d n hn true p))
    (GC01.inclusion (GC01.actualBoundary x d n hn) true p)

theorem centeredDoubleInteriorChart_source (p : SC01.Filled x d n) :
    (centeredDoubleInteriorChart x d n hn p).source =
      (GC01.actualDoubleInteriorChart x d n hn true p).source := by
  simp [centeredDoubleInteriorChart,PD05.recenteredLocalChart,PD05.convertChartModel]

theorem centeredDoubleInteriorChart_forward (p : SC01.Filled x d n)
    (hp : p ∉ GC01.actualBoundary x d n hn) (y : SC01.Filled x d n)
    (hy : letI := capFilledChartedSpace x d n hn
      y ∈ (chartAt (EuclideanHalfSpace 4) p).source)
    (hby : y ∉ GC01.actualBoundary x d n hn) :
    centeredDoubleInteriorChart x d n hn p
      (GC01.inclusion (GC01.actualBoundary x d n hn) true y) =
        originalFilledChart x d n hn p y - originalFilledChart x d n hn p p := by
  letI := capFilledChartedSpace x d n hn
  change GC01.tangentNormalSplit4.symm
      (GC01.actualDoubleInteriorChart x d n hn true p
        (GC01.inclusion (GC01.actualBoundary x d n hn) true y)) -
    GC01.tangentNormalSplit4.symm
      (GC01.actualDoubleInteriorChart x d n hn true p
        (GC01.inclusion (GC01.actualBoundary x d n hn) true p)) = _
  rw [GC01.actualDoubleInteriorChart_forward x d n hn true p y ⟨hy,hby⟩,
    GC01.actualDoubleInteriorChart_forward x d n hn true p p ⟨mem_chart_source _ p,hp⟩,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

def doubleChartBox (p : SC01.Filled x d n) (r : ℝ) :
    Set (GC01.ActualAuxiliaryDouble x d n hn) :=
  GC01.inclusion (GC01.actualBoundary x d n hn) true ''
    chartBox x d n hn p (centeredCubeLower (originalFilledChart x d n hn p p) r)
      (centeredCubeUpper (originalFilledChart x d n hn p p) r)

theorem doubleChartBox_source (p : SC01.Filled x d n) (r : ℝ)
    (ht : coordinateBox (centeredCubeLower (originalFilledChart x d n hn p p) r)
      (centeredCubeUpper (originalFilledChart x d n hn p p) r) ⊆ (originalFilledChart x d n hn p).target)
    (hb : chartBox x d n hn p (centeredCubeLower (originalFilledChart x d n hn p p) r)
      (centeredCubeUpper (originalFilledChart x d n hn p p) r) ⊆ (GC01.actualBoundary x d n hn)ᶜ) :
    doubleChartBox x d n hn p r ⊆ (centeredDoubleInteriorChart x d n hn p).source := by
  letI := capFilledChartedSpace x d n hn
  rw [centeredDoubleInteriorChart_source,GC01.actualDoubleInteriorChart_source]
  rintro q ⟨y,hy,rfl⟩
  refine ⟨y,⟨?_,hb hy⟩,rfl⟩
  rcases hy with ⟨z,hz,rfl⟩
  rw [← extChartAt_source (𝓡∂4) p]
  exact (originalFilledChart x d n hn p).map_target (ht hz)

theorem doubleChartBox_compact (p : SC01.Filled x d n) (r : ℝ)
    (ht : coordinateBox (centeredCubeLower (originalFilledChart x d n hn p p) r)
      (centeredCubeUpper (originalFilledChart x d n hn p p) r) ⊆ (originalFilledChart x d n hn p).target) :
    IsCompact (doubleChartBox x d n hn p r) :=
  (chartBox_compact x d n hn p _ _ ht).image
    (GC01.inclusion_continuous (GC01.actualBoundary x d n hn) true)

theorem doubleChartBox_coordinates (p : SC01.Filled x d n)
    (hp : p ∉ GC01.actualBoundary x d n hn) (r : ℝ)
    (ht : coordinateBox (centeredCubeLower (originalFilledChart x d n hn p p) r)
      (centeredCubeUpper (originalFilledChart x d n hn p p) r) ⊆ (originalFilledChart x d n hn p).target)
    (hb : chartBox x d n hn p (centeredCubeLower (originalFilledChart x d n hn p p) r)
      (centeredCubeUpper (originalFilledChart x d n hn p p) r) ⊆ (GC01.actualBoundary x d n hn)ᶜ) :
    (centeredDoubleInteriorChart x d n hn p) '' doubleChartBox x d n hn p r =
      coordinateBox (centeredCubeLower 0 r) (centeredCubeUpper 0 r) := by
  letI := capFilledChartedSpace x d n hn
  let e := originalFilledChart x d n hn p
  let c := e p
  ext z
  constructor
  · rintro ⟨q,⟨y,hy,rfl⟩,rfl⟩
    have hys : y ∈ e.source := by
      rcases hy with ⟨w,hw,rfl⟩
      exact e.map_target (ht hw)
    have hyc := (chartBox_mem_iff x d n hn p _ _ ht y hys).mp hy
    have hychart : y ∈ (chartAt (EuclideanHalfSpace 4) p).source := by
      rw [← extChartAt_source (𝓡∂4) p]
      exact hys
    rw [centeredDoubleInteriorChart_forward x d n hn p hp y hychart (hb hy)]
    intro i
    have hi := hyc i
    change c i - r ≤ e y i ∧ e y i ≤ c i + r at hi
    change 0 - r ≤ e y i - c i ∧ e y i - c i ≤ 0 + r
    constructor <;> linarith
  · intro hz
    have hw : c+z ∈ coordinateBox (centeredCubeLower c r) (centeredCubeUpper c r) := by
      intro i
      have hi := hz i
      change 0-r ≤ z i ∧ z i ≤ 0+r at hi
      change c i-r ≤ c i+z i ∧ c i+z i ≤ c i+r
      constructor <;> linarith
    let y := e.symm (c+z)
    have hy : y ∈ chartBox x d n hn p (centeredCubeLower c r) (centeredCubeUpper c r) :=
      ⟨c+z,hw,rfl⟩
    have hys : y ∈ (chartAt (EuclideanHalfSpace 4) p).source := by
      rw [← extChartAt_source (𝓡∂4) p]
      exact e.map_target (ht hw)
    refine ⟨GC01.inclusion (GC01.actualBoundary x d n hn) true y,⟨y,hy,rfl⟩,?_⟩
    rw [centeredDoubleInteriorChart_forward x d n hn p hp y hys (hb hy)]
    change e (e.symm (c+z)) - c = z
    rw [e.right_inv (ht hw),add_sub_cancel_left]

theorem doubleChartBox_pointRestriction_injective (p : SC01.Filled x d n)
    (hp : p ∉ GC01.actualBoundary x d n hn) (r : ℝ) (hr : 0 ≤ r)
    (ht : coordinateBox (centeredCubeLower (originalFilledChart x d n hn p p) r)
      (centeredCubeUpper (originalFilledChart x d n hn p p) r) ⊆ (originalFilledChart x d n hn p).target)
    (hb : chartBox x d n hn p (centeredCubeLower (originalFilledChart x d n hn p p) r)
      (centeredCubeUpper (originalFilledChart x d n hn p p) r) ⊆ (GC01.actualBoundary x d n hn)ᶜ)
    (q : doubleChartBox x d n hn p r) :
    Function.Injective (PD05.supportRestriction 4
      (show ({q.val} : Set (GC01.ActualAuxiliaryDouble x d n hn)) ⊆ doubleChartBox x d n hn p r from
        singleton_subset_iff.mpr q.property)) := by
  apply PD06.actualChart_eachPointRestrictionInjective
    (centeredDoubleInteriorChart x d n hn p)
    (doubleChartBox_source x d n hn p r ht hb)
    (doubleChartBox_compact x d n hn p r ht) ?_ 4 q
  rw [doubleChartBox_coordinates x d n hn p hp r ht hb]
  exact (coordinateBox_convex _ _).starConvex (center_mem_coordinateCube 0 r hr)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
