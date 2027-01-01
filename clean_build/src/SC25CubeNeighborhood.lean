import SC25SmallCoordinateCube
import SC25CubeTraceComparison

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Filter Topology Manifold
open scoped Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SC01 SC09

theorem coordinateBox_convex (a b : Fin 4 → ℝ) : Convex ℝ (coordinateBox a b) := by
  intro z hz w hw s t hs ht hst i
  change a i ≤ s * z i + t * w i ∧ s * z i + t * w i ≤ b i
  have hl := add_le_add (mul_le_mul_of_nonneg_left (hz i).1 hs)
    (mul_le_mul_of_nonneg_left (hw i).1 ht)
  have hu := add_le_add (mul_le_mul_of_nonneg_left (hz i).2 hs)
    (mul_le_mul_of_nonneg_left (hw i).2 ht)
  rw [← add_mul,hst,one_mul] at hl
  rw [← add_mul,hst,one_mul] at hu
  exact ⟨hl,hu⟩

theorem coordinateCube_subset_interior (c : E4) (r R : ℝ) (hr : 0 ≤ r) (hR : r < R) :
    coordinateBox (centeredCubeLower c r) (centeredCubeUpper c r) ⊆
      interior (coordinateBox (centeredCubeLower c R) (centeredCubeUpper c R)) := by
  intro z hz
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (coordinateCube_mem_nhds z ((R-r)/2) (by linarith))
  intro w hw i
  have hzi := hz i
  have hwi := hw i
  change c i - r ≤ z i ∧ z i ≤ c i + r at hzi
  change z i - (R-r)/2 ≤ w i ∧ w i ≤ z i + (R-r)/2 at hwi
  change c i - R ≤ w i ∧ w i ≤ c i + R
  constructor <;> linarith

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem chartBox_center_mem_nhds (p : SC01.Filled x d n) (r : ℝ) (hr : 0 < r) :
    letI := capFilledChartedSpace x d n hn
    let c := extChartAt (𝓡∂4) p p
    chartBox x d n hn p (centeredCubeLower c r) (centeredCubeUpper c r) ∈ 𝓝 p := by
  letI := capFilledChartedSpace x d n hn
  let e := extChartAt (𝓡∂4) p
  let c := e p
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hs : e.source ∈ 𝓝 p := (isOpen_extChartAt_source p).mem_nhds hp
  have hb : e ⁻¹' coordinateBox (centeredCubeLower c r) (centeredCubeUpper c r) ∈ 𝓝 p :=
    (continuousAt_extChartAt p).preimage_mem_nhds (coordinateCube_mem_nhds c r hr)
  apply mem_of_superset (Filter.inter_mem hs hb)
  intro y hy
  exact ⟨e y,hy.2,e.left_inv hy.1⟩

/-- Around an actual interior point there is a whole positive coordinate
cube inside the original chart with its original calibration constant.
The cube avoids the original boundary. -/
theorem exists_calibrated_coordinateCube (p : SC01.Filled x d n)
    (hp : p ∉ GC01.actualBoundary x d n hn) :
    letI := capFilledChartedSpace x d n hn
    let e := extChartAt (𝓡∂4) p
    let c := e p
    ∃ r : ℝ, 0 < r ∧
      coordinateBox (centeredCubeLower c r) (centeredCubeUpper c r) ⊆ e.target ∧
      (∀ z ∈ coordinateBox (centeredCubeLower c r) (centeredCubeUpper c r),
        filledSign x d n p z = filledSign x d n p c) ∧
      chartBox x d n hn p (centeredCubeLower c r) (centeredCubeUpper c r) ⊆
        (GC01.actualBoundary x d n hn)ᶜ := by
  letI := capFilledChartedSpace x d n hn
  let e := extChartAt (𝓡∂4) p
  let c := e p
  have ht : e.target ∈ 𝓝 c := interior_chart_target_nhds x d n hn p hp
  have hc : c ∈ e.target := mem_extChartAt_target p
  have hcal := filledSign_germ x d n hn p c hc
  rw [nhdsWithin_eq_nhds.mpr ht] at hcal
  have hcpos : 0 < c.ofLp 0 :=
    (GC01.actualChart_interior_iff_normal_positive x d n hn p p (mem_chart_source _ p)).mp hp
  have hpos : {z : E4 | 0 < z.ofLp 0} ∈ 𝓝 c :=
    (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).mem_nhds hcpos
  obtain ⟨r,hr,hsub⟩ := exists_coordinateCube_subset c
    (e.target ∩ {z | filledSign x d n p z = filledSign x d n p c} ∩ {z : E4 | 0 < z.ofLp 0})
    (Filter.inter_mem (Filter.inter_mem ht hcal) hpos)
  refine ⟨r,hr,fun z hz => (hsub hz).1.1,fun z hz => (hsub hz).1.2,?_⟩
  rintro y ⟨z,hz,rfl⟩
  have hs : e.symm z ∈ (chartAt (EuclideanHalfSpace 4) p).source := by
    rw [← extChartAt_source (𝓡∂4) p]
    exact e.map_target (hsub hz).1.1
  apply (GC01.actualChart_interior_iff_normal_positive x d n hn p (e.symm z) hs).mpr
  change 0 < (e (e.symm z)).ofLp 0
  rw [e.right_inv (hsub hz).1.1]
  exact (hsub hz).2

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
