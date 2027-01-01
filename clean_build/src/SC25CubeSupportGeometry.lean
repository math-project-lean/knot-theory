import SC25CubeNeighborhood
import SC25SupportCubeHomology
import SC25SupportRepresentative

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Filter Topology CategoryTheory Manifold
open scoped Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace
open SC20Actual

theorem coordinateCube_mono (c : E4) (r R : ℝ) (h : r ≤ R) :
    coordinateBox (centeredCubeLower c r) (centeredCubeUpper c r) ⊆
      coordinateBox (centeredCubeLower c R) (centeredCubeUpper c R) := by
  intro z hz i
  have hzi := hz i
  change c i - r ≤ z i ∧ z i ≤ c i + r at hzi
  change c i - R ≤ z i ∧ z i ≤ c i + R
  constructor <;> linarith

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem centeredChartCube_mapsTo (p : SC01.Filled x d n) (c : E4) (r : ℝ) (hr : 0 < r)
    (ht : letI := capFilledChartedSpace x d n hn
      coordinateBox (centeredCubeLower c r) (centeredCubeUpper c r) ⊆
        (extChartAt (𝓡∂4) p).target) :
    letI := capFilledChartedSpace x d n hn
    MapsTo (fun y => centeredCubeOrigin c r + ((2*r) • coordinatesToE4) y)
      (Icc 0 1) (extChartAt (𝓡∂4) p).target := by
  letI := capFilledChartedSpace x d n hn
  intro y hy
  apply ht
  rw [← centeredCube_image c r hr]
  exact ⟨y,hy,rfl⟩

theorem centeredChartCube_wall_avoids (p : SC01.Filled x d n) (c : E4) (r : ℝ) (hr : 0 < r)
    (ht : letI := capFilledChartedSpace x d n hn
      coordinateBox (centeredCubeLower c r) (centeredCubeUpper c r) ⊆
        (extChartAt (𝓡∂4) p).target) :
    MapsTo (⇑(chartCubeMap x d n hn p (centeredCubeOrigin c r) ((2*r) • coordinatesToE4)
      (centeredChartCube_mapsTo x d n hn p c r hr ht))) PD06.wall
        (chartBox x d n hn p (centeredCubeLower c (r/2)) (centeredCubeUpper c (r/2)))ᶜ := by
  letI := capFilledChartedSpace x d n hn
  let e := extChartAt (𝓡∂4) p
  let hm := centeredChartCube_mapsTo x d n hn p c r hr ht
  intro y hy hK
  obtain ⟨i,hi⟩ := hy
  have htarget := hm (unitClamp_mem 4 (fun i => (y.ofLp i + 1)/2))
  change centeredCubeOrigin c r + ((2*r) • coordinatesToE4) (centeredUnitClamp y) ∈ e.target at htarget
  have hs : chartCubeMap x d n hn p (centeredCubeOrigin c r)
      ((2*r) • coordinatesToE4) hm y ∈ e.source := e.map_target htarget
  have hinner := (chartBox_mem_iff x d n hn p
    (centeredCubeLower c (r/2)) (centeredCubeUpper c (r/2))
    (fun z hz => ht (coordinateCube_mono c (r/2) r (by linarith) hz)) _ hs).mp hK
  change e (e.symm (centeredCubeOrigin c r +
    ((2*r) • coordinatesToE4) (centeredUnitClamp y))) ∈ _ at hinner
  rw [e.right_inv htarget] at hinner
  have hcoord := hinner i
  rcases hi with hi|hi
  · change c i - r/2 ≤ c i - r + (2*r) * (min 1 (max 0 ((y.ofLp i + 1)/2))) ∧
      c i - r + (2*r) * (min 1 (max 0 ((y.ofLp i + 1)/2))) ≤ c i + r/2 at hcoord
    rw [hi] at hcoord
    norm_num at hcoord
    linarith [hcoord.1]
  · change c i - r/2 ≤ c i - r + (2*r) * (min 1 (max 0 ((y.ofLp i + 1)/2))) ∧
      c i - r + (2*r) * (min 1 (max 0 ((y.ofLp i + 1)/2))) ≤ c i + r/2 at hcoord
    rw [hi] at hcoord
    norm_num at hcoord
    linarith [hcoord.2]

theorem innerChartBox_quasiIso (p : SC01.Filled x d n) (c : E4) (r : ℝ) (hr : 0 < r)
    (ht : letI := capFilledChartedSpace x d n hn
      coordinateBox (centeredCubeLower c r) (centeredCubeUpper c r) ⊆
        (extChartAt (𝓡∂4) p).target) :
    QuasiIso (SSetPair.chainComplexMap
      (nativeSupportComparison x d n hn
        (chartBox x d n hn p (centeredCubeLower c (r/2)) (centeredCubeUpper c (r/2)))ᶜ)
      rationalCoeff) := by
  let V := interior (coordinateBox (centeredCubeLower c r) (centeredCubeUpper c r))
  have hc : c ∈ V := mem_interior_iff_mem_nhds.mpr (coordinateCube_mem_nhds c r hr)
  exact nativeSupportComparison_chartBox_quasiIso x d n hn p V isOpen_interior
    (coordinateBox_convex _ _).interior ⟨c,hc⟩
    (fun z hz => ht (interior_subset hz)) _ _
    (coordinateCube_subset_interior c (r/2) r (by positivity) (by linarith))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
