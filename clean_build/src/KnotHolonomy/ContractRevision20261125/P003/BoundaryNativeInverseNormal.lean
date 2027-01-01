import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndMetricPullback
import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeRadialTensor

/-! Actual inverse-chart normal coordinates, including their Euclidean
derivative and the original native cone-energy comparison. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeInverseNormal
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

def nativeNormalProjection (p : fullEndSource) : E2 := p.1.2

theorem nativeNormalProjection_smooth :
    ContMDiff fullEndModel 𝓘(ℝ, E2) ∞ nativeNormalProjection :=
  contMDiff_snd.comp contMDiff_fst

theorem nativeNormalProjection_mvfderiv (p : fullEndSource)
    (u : TangentSpace fullEndModel p) :
    mvfderiv fullEndModel nativeNormalProjection p u = u.1.2 := by
  have hf : MDifferentiableAt fullEndModel sourceModel
      (Prod.fst : fullEndSource → Source) p := mdifferentiableAt_fst
  have hs : MDifferentiableAt sourceModel 𝓘(ℝ, E2)
      (Prod.snd : Source → E2) p.1 := mdifferentiableAt_snd
  have hc := mfderiv_comp p hs hf
  rw [mfderiv_snd, mfderiv_fst] at hc
  change mfderiv fullEndModel 𝓘(ℝ, E2) nativeNormalProjection p u = _
  erw [hc]
  rfl

def inverseNormal (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) : Model 4 → E2 :=
  nativeNormalProjection ∘ (fullEndChartDiffeomorph G C side).symm

def inverseCoordinateDifferential (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (z w : Model 4) :
    TangentSpace fullEndModel ((fullEndChartDiffeomorph G C side).symm z) :=
  mfderiv 𝓘(ℝ, Model 4) fullEndModel (fullEndChartDiffeomorph G C side).symm z
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)

theorem inverseNormal_contDiffOn (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) :
    ContDiffOn ℝ ∞ (inverseNormal G C side) (fullEndChartDiffeomorph G C side).target := by
  have h := nativeNormalProjection_smooth.comp_contMDiffOn
    (fullEndChartDiffeomorph G C side).symm.contMDiffOn
  exact h.contDiffOn

theorem inverseNormal_fderiv (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) {z : Model 4}
    (hz : z ∈ (fullEndChartDiffeomorph G C side).target) (w : Model 4) :
    fderiv ℝ (inverseNormal G C side) z w =
      (inverseCoordinateDifferential G C side z w).1.2 := by
  have hP := nativeNormalProjection_smooth.mdifferentiableAt (by simp)
    (x := (fullEndChartDiffeomorph G C side).symm z)
  have hI := (fullEndChartDiffeomorph G C side).symm.mdifferentiableAt (by simp) hz
  have hc := mvfderiv_comp z hP hI
  have hv := congrArg (fun L : TangentSpace 𝓘(ℝ, Model 4) z →L[ℝ] E2 =>
    L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)) hc
  rw [mvfderiv_eq_fderiv] at hv
  simp only [ContinuousLinearMap.comp_apply] at hv
  change fderiv ℝ (inverseNormal G C side) z w =
    mvfderiv fullEndModel nativeNormalProjection _
      (inverseCoordinateDifferential G C side z w) at hv
  rw [nativeNormalProjection_mvfderiv] at hv
  exact hv

theorem inverseCoordinateDifferential_right (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) {z : Model 4}
    (hz : z ∈ (fullEndChartDiffeomorph G C side).target) (w : Model 4) :
    chartCoordinateDifferential G C side ((fullEndChartDiffeomorph G C side).symm z)
      (inverseCoordinateDifferential G C side z w) = w := by
  let F := fullEndChartDiffeomorph G C side
  have hx : F.symm z ∈ F.source := F.toOpenPartialHomeomorph.map_target hz
  have he : (F ∘ F.symm) =ᶠ[𝓝 z] id := by
    filter_upwards [F.open_target.mem_nhds hz] with q hq
    exact F.toOpenPartialHomeomorph.right_inv hq
  have hc := mvfderiv_comp z (F.mdifferentiableAt (by simp) hx)
    (F.symm.mdifferentiableAt (by simp) hz)
  have hv := congrArg (fun L : TangentSpace 𝓘(ℝ, Model 4) z →L[ℝ] Model 4 =>
    L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)) hc
  rw [mvfderiv_eq_fderiv, he.fderiv_eq, fderiv_id] at hv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv
  exact hv.symm

theorem inverseChart_coordinates (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) {z : Model 4}
    (hz : z ∈ (fullEndChartDiffeomorph G C side).target) :
    endChartCoordinates G C side ((fullEndChartDiffeomorph G C side).symm z).2
      ((fullEndChartDiffeomorph G C side).symm z).1 = z :=
  (fullEndChartDiffeomorph G C side).toOpenPartialHomeomorph.right_inv hz

theorem inverseNormal_axis_iff (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) {z : Model 4}
    (hz : z ∈ (fullEndChartDiffeomorph G C side).target) :
    inverseNormal G C side z = 0 ↔ z 2 = 0 ∧ z 3 = 0 := by
  let F := fullEndChartDiffeomorph G C side
  let p := F.symm z
  have hp : p ∈ F.source := F.toOpenPartialHomeomorph.map_target hz
  have hd : p.1 ∈ endChartDomain G C side p.2 :=
    (fullEndChart_source_iff G C side p).1 hp
  have ha := endChartCoordinates_axis_iff G C side p.2 hd
  rw [inverseChart_coordinates G C side hz] at ha
  exact ha.symm

/-- The inverse of the genuine four-dimensional chart has the inverse
metric identity for the SAME original cone and product-cone tensors. -/
theorem inverse_metric (G : Completion.Geometry d) (D : ASDGeometry.MetricData G)
    {n : ℕ} (hD : ASDGeometry.MetricConditions G n D)
    (a : Completion.Surface d) (side : Bool) {z : Model 4}
    (hz : z ∈ (fullEndChartDiffeomorph G (D.normalCharts a) side).target)
    (ht : 1 < ((fullEndChartDiffeomorph G (D.normalCharts a) side).symm z).2.val)
    (hr : ‖inverseNormal G (D.normalCharts a) side z‖ ≤
      innerRadius (ASDGeometry.endKnot (K := K) side))
    (hn : inverseNormal G (D.normalCharts a) side z ≠ 0) (v w : Model 4) :
    fullNativeConeTensor (ASDGeometry.endKnot (K := K) side) (n : ℝ)
      ((fullEndChartDiffeomorph G (D.normalCharts a) side).symm z)
      (inverseCoordinateDifferential G (D.normalCharts a) side z v)
      (inverseCoordinateDifferential G (D.normalCharts a) side z w) =
    ASDGeometry.coneTensor n (D.surfaceMetrics a) (D.normalConnections a) z v w := by
  let C := D.normalCharts a
  let F := fullEndChartDiffeomorph G C side
  let p := F.symm z
  have hp : p ∈ F.source := F.toOpenPartialHomeomorph.map_target hz
  have hd := (fullEndChart_source_iff G C side p).1 hp
  let x : nativeTubeSourceOpen (ASDGeometry.endKnot (K := K) side) :=
    ⟨p.1, ⟨hd.1, hn⟩⟩
  let V := inverseCoordinateDifferential G C side z v
  let W := inverseCoordinateDifferential G C side z w
  have h := actual_full_native_metric_pullback G D hD a side p.2 ht x hr hd.2 V W
  change ASDGeometry.coneTensor n (D.surfaceMetrics a) (D.normalConnections a)
      (endChartCoordinates G C side p.2 p.1)
      (chartCoordinateDifferential G C side p V)
      (chartCoordinateDifferential G C side p W) =
    fullNativeConeTensor (ASDGeometry.endKnot (K := K) side) (n : ℝ) p V W at h
  rw [inverseChart_coordinates G C side hz,
    inverseCoordinateDifferential_right G C side hz v,
    inverseCoordinateDifferential_right G C side hz w] at h
  exact h.symm

/-- General-vector inverse radial control. It follows from the actual
inverse differential, the original metric identity, and native dr²≤g. -/
theorem inverseNormal_radial_energy_le (G : Completion.Geometry d)
    (D : ASDGeometry.MetricData G) {n : ℕ} (hD : ASDGeometry.MetricConditions G n D)
    (a : Completion.Surface d) (side : Bool) {z : Model 4}
    (hz : z ∈ (fullEndChartDiffeomorph G (D.normalCharts a) side).target)
    (ht : 1 < ((fullEndChartDiffeomorph G (D.normalCharts a) side).symm z).2.val)
    (hr : ‖inverseNormal G (D.normalCharts a) side z‖ ≤
      innerRadius (ASDGeometry.endKnot (K := K) side))
    (hn : inverseNormal G (D.normalCharts a) side z ≠ 0) (w : Model 4) :
    (NormalCone.radialForm (inverseNormal G (D.normalCharts a) side z)
      (fderiv ℝ (inverseNormal G (D.normalCharts a) side) z w))^2 ≤
      ASDGeometry.coneTensor n (D.surfaceMetrics a) (D.normalConnections a) z w w := by
  rw [inverseNormal_fderiv G (D.normalCharts a) side hz w]
  exact (native_radial_sq_le (ASDGeometry.endKnot (K := K) side) (n : ℝ)
    ((fullEndChartDiffeomorph G (D.normalCharts a) side).symm z)
    (inverseCoordinateDifferential G (D.normalCharts a) side z w)).trans_eq
      (inverse_metric G D hD a side hz ht hr hn w w)

#print axioms inverseNormal_fderiv
#print axioms inverseCoordinateDifferential_right
#print axioms inverseNormal_axis_iff
#print axioms inverse_metric
#print axioms inverseNormal_radial_energy_le

end KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeInverseNormal
