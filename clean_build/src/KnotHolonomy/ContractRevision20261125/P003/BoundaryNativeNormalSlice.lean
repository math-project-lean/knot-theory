import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndMetricPullback
import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeRadialTensor

/-!
Literal normal-plane slices of the actual four-dimensional native end chart.
Their Euclidean derivatives and cone energies are derived from the genuine
manifold differential and the original metric conditions.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeNormalSlice
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open BoundaryNativeEndChart BoundaryNativeEndFullChart BoundaryNativeEndMetricPullback
open BoundaryNativeRadialTensor

variable {K : Representative} {d : ImmersedDisk K}

def normalSliceInput (c : Circle) (t : Completion.PositiveTime) (z : E2) :
    fullEndSource := ((c, z), t)

theorem normalSliceInput_smooth (c : Circle) (t : Completion.PositiveTime) :
    ContMDiff 𝓘(ℝ, E2) fullEndModel ∞ (normalSliceInput c t) :=
  (contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const

theorem normalSliceInput_mfderiv (c : Circle) (t : Completion.PositiveTime) (z v : E2) :
    mfderiv 𝓘(ℝ, E2) fullEndModel (normalSliceInput c t) z v = ((0, v), 0) := by
  change mfderiv 𝓘(ℝ, E2) fullEndModel (fun w => ((c, w), t)) z v = _
  erw [mfderiv_prodMk (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    mdifferentiableAt_const,
    mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id,
    mfderiv_const, mfderiv_const, mfderiv_id]
  rfl

def normalSlice (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (c : Circle) (t : Completion.PositiveTime) : E2 → Model 4 :=
  fun z => endChartCoordinates G C side t (c, z)

def normalSliceDomain (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (c : Circle) (t : Completion.PositiveTime) : Set E2 :=
  {z | (c, z) ∈ endChartDomain G C side t}

theorem normalSliceDomain_isOpen (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (c : Circle)
    (t : Completion.PositiveTime) : IsOpen (normalSliceDomain G C side c t) :=
  (endChartDomain_isOpen G C side t).preimage (continuous_const.prodMk continuous_id)

theorem normalSlice_eq_fullChart (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (c : Circle)
    (t : Completion.PositiveTime) :
    normalSlice G C side c t = fullEndChartDiffeomorph G C side ∘ normalSliceInput c t := by
  funext z
  exact (fullEndChartDiffeomorph_apply G C side ((c, z), t)).symm

theorem normalSlice_contDiffOn (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (c : Circle)
    (t : Completion.PositiveTime) :
    ContDiffOn ℝ ∞ (normalSlice G C side c t) (normalSliceDomain G C side c t) := by
  have h : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, Model 4) ∞
      (normalSlice G C side c t) (normalSliceDomain G C side c t) :=
    (endChartCoordinates_smooth G C side t).comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ hz => hz)
  exact h.contDiffOn

theorem normalSlice_fderiv (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (c : Circle)
    (t : Completion.PositiveTime) {z : E2} (hz : z ∈ normalSliceDomain G C side c t)
    (v : E2) :
    fderiv ℝ (normalSlice G C side c t) z v =
      chartCoordinateDifferential G C side ((c, z), t) ((0, v), 0) := by
  have hx : ((c, z), t) ∈ (fullEndChartDiffeomorph G C side).source :=
    (fullEndChart_source_iff G C side ((c, z), t)).2 hz
  have hc := mvfderiv_comp (f := normalSliceInput c t)
    (g := fun p => fullEndChartDiffeomorph G C side p) z
    ((fullEndChartDiffeomorph G C side).mdifferentiableAt (by simp) hx)
    ((normalSliceInput_smooth c t).mdifferentiableAt (by simp))
  have hv := congrArg (fun L : TangentSpace 𝓘(ℝ, E2) z →L[ℝ] Model 4 =>
    L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) hc
  rw [mvfderiv_eq_fderiv] at hv
  simp only [ContinuousLinearMap.comp_apply] at hv
  change fderiv ℝ (fullEndChartDiffeomorph G C side ∘ normalSliceInput c t) z v =
    chartCoordinateDifferential G C side ((c, z), t)
      (mfderiv 𝓘(ℝ, E2) fullEndModel (normalSliceInput c t) z v) at hv
  rw [normalSliceInput_mfderiv] at hv
  rw [normalSlice_eq_fullChart]
  exact hv

theorem normalSlice_axis_iff (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (c : Circle)
    (t : Completion.PositiveTime) {z : E2} (hz : z ∈ normalSliceDomain G C side c t) :
    (normalSlice G C side c t z 2 = 0 ∧ normalSlice G C side c t z 3 = 0) ↔ z = 0 :=
  endChartCoordinates_axis_iff G C side t hz

/-- The actual original metric gives the exact normal-plane energy of this
specific slice. The only domain restrictions are its actual chart and the
original inner cone region. -/
theorem normalSlice_metric (G : Completion.Geometry d) (D : ASDGeometry.MetricData G)
    {n : ℕ} (hD : ASDGeometry.MetricConditions G n D)
    (a : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (ht : 1 < t.val) {z : E2}
    (hz : z ∈ normalSliceDomain G (D.normalCharts a) side c t) (hn : z ≠ 0)
    (hr : ‖z‖ ≤ innerRadius (ASDGeometry.endKnot (K := K) side)) (v w : E2) :
    ASDGeometry.coneTensor n (D.surfaceMetrics a) (D.normalConnections a)
      (normalSlice G (D.normalCharts a) side c t z)
      (fderiv ℝ (normalSlice G (D.normalCharts a) side c t) z v)
      (fderiv ℝ (normalSlice G (D.normalCharts a) side c t) z w) =
      NormalCone.metric (n : ℝ) z v w := by
  let x : nativeTubeSourceOpen (ASDGeometry.endKnot (K := K) side) :=
    ⟨(c, z), ⟨hz.1, hn⟩⟩
  have h := actual_full_native_metric_pullback G D hD a side t ht x hr hz.2
    ((0, v), 0) ((0, w), 0)
  rw [normalSlice_fderiv G (D.normalCharts a) side c t hz v,
    normalSlice_fderiv G (D.normalCharts a) side c t hz w]
  exact h.trans (by
    rw [tubeProductConeTensor_apply]
    simp only [map_zero, mul_zero, zero_add]
    rfl)

theorem normalSlice_radial_energy (G : Completion.Geometry d)
    (D : ASDGeometry.MetricData G) {n : ℕ} (hD : ASDGeometry.MetricConditions G n D)
    (a : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (ht : 1 < t.val) {r : ℝ} (hr : 0 < r) (z : E2) (hz : z ≠ 0)
    (hd : r • z ∈ normalSliceDomain G (D.normalCharts a) side c t)
    (hinner : ‖r • z‖ ≤ innerRadius (ASDGeometry.endKnot (K := K) side)) :
    ASDGeometry.coneTensor n (D.surfaceMetrics a) (D.normalConnections a)
      (normalSlice G (D.normalCharts a) side c t (r • z))
      (fderiv ℝ (normalSlice G (D.normalCharts a) side c t) (r • z) z)
      (fderiv ℝ (normalSlice G (D.normalCharts a) side c t) (r • z) z) = ‖z‖^2 := by
  rw [normalSlice_metric G D hD a side c t ht hd (smul_ne_zero hr.ne' hz) hinner,
    normal_metric_radial_ray (n : ℝ) hr z]

#print axioms normalSlice_fderiv
#print axioms normalSlice_metric
#print axioms normalSlice_radial_energy

end KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeNormalSlice
