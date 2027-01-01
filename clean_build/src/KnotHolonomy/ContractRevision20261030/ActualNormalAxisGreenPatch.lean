import KnotHolonomy.ContractRevision20261030.ActualNormalOrbifoldScalarTest

/-! A full normal H1 patch at the original axis contains the complete
lift of an actual ambient neighborhood.  The proof uses the original
radius-preserving map, not a replacement power map or a selected sheet. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261030.ActualNormalAxisGreenPatch
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverSections
open KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarPartition
open KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTests
open KnotHolonomy.ContractRevision20261029.NativeNormalOffAxisTest
open KnotHolonomy.ContractRevision20261029.SmoothPartialChartTest
open KnotHolonomy.ContractRevision20261030.ActualNormalOrbifoldScalarTest

theorem actualNormalUniformizingCoordinates_sub_axis (nu : ℕ) (z z0 : Model 4)
    (hz0 : normalProjection z0 = 0) :
    normalUniformizingCoordinates nu (z-z0) = normalUniformizingCoordinates nu z-z0 := by
  have ht : tangentialProjection z0 = z0 := by
    simpa only [hz0, map_zero, add_zero] using actualNormalCoordinate_decomposition z0
  simp only [normalUniformizingCoordinates, map_sub, hz0, sub_zero, ht]
  abel

theorem actualNormalUniformizingCoordinates_dist_axis (nu : ℕ) (z z0 : Model 4)
    (hz0 : normalProjection z0 = 0) :
    dist (normalUniformizingCoordinates nu z) z0 = dist z z0 := by
  rw [dist_eq_norm, ← actualNormalUniformizingCoordinates_sub_axis nu z z0 hz0,
    actualNormalUniformizingCoordinates_norm, dist_eq_norm]

variable {K : Representative} {disk : ImmersedDisk K}

theorem exists_actualNormalAxisAmbientPatch (G : Completion.Geometry disk)
    (nu : ℕ) (C : AdaptedNormalChart G) (z0 : Model 4)
    (hz0 : z0 ∈ uniformizingSource G nu C) (haxis : normalProjection z0 = 0)
    (V : Set (Model 4)) (hV : IsOpen V) (hzV : z0 ∈ V) :
    ∃ W : Set (Completion.Ambient disk), IsOpen W ∧
      uniformizingMap G nu C z0 ∈ W ∧ W ⊆ C.chart.target ∧
      ∀ z ∈ uniformizingSource G nu C, uniformizingMap G nu C z ∈ W → z ∈ V := by
  have hfix := normalUniformizingCoordinates_eq_self_of_axis nu z0 haxis
  have hzC : z0 ∈ C.chart.source := by
    change normalUniformizingCoordinates nu z0 ∈ C.chart.source at hz0
    rwa [hfix] at hz0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hV.inter C.chart.open_source) z0 ⟨hzV,hzC⟩
  refine ⟨C.chart '' Metric.ball z0 r,
    C.chart.isOpen_image_of_subset_source Metric.isOpen_ball (fun z hz => (hball hz).2), ?_, ?_, ?_⟩
  · change C.chart (normalUniformizingCoordinates nu z0) ∈ _
    rw [hfix]
    exact ⟨z0, Metric.mem_ball_self hr, rfl⟩
  · rintro q ⟨z,hz,rfl⟩
    exact C.chart.map_source (hball hz).2
  · intro z hz hW
    obtain ⟨y,hy,he⟩ := hW
    have hNy : normalUniformizingCoordinates nu z = y :=
      C.chart.injOn hz (hball hy).2 he.symm
    apply (hball (show z ∈ Metric.ball z0 r from ?_)).1
    rw [Metric.mem_ball, ← actualNormalUniformizingCoordinates_dist_axis nu z z0 haxis, hNy]
    exact hy

universe u
variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk nu omega)
  (s : Completion.Surface disk)

theorem actualNormalOrbifoldScalarTest_support_ambient
    (f : Completion.Ambient disk → ℝ) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (S.atlas.charts s).chart.chart.target)
    (z : Model 4) (hz : z ∈ tsupport (actualNormalOrbifoldScalarTest S s f)) :
    z ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart ∧
      uniformizingMap S.completion nu (S.atlas.charts s).chart z ∈ tsupport f := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hp := normalTestPullback_tsupport_subset nu
    (normalAmbientScalarTest S.completion (S.atlas.charts s).chart f) hz
  obtain ⟨q,hq,he⟩ := partialChartTest_tsupport_subset
    (S.atlas.charts s).chart.chart f hc hs hp
  refine ⟨?_, ?_⟩
  · change normalUniformizingCoordinates nu z ∈ (S.atlas.charts s).chart.chart.source
    rw [← he]
    exact (S.atlas.charts s).chart.chart.map_target (hs hq)
  · change (S.atlas.charts s).chart.chart (normalUniformizingCoordinates nu z) ∈ tsupport f
    rw [← he, (S.atlas.charts s).chart.chart.right_inv (hs hq)]
    exact hq

theorem actualNormalOrbifoldScalarTest_support_patch
    (V : Set (Model 4)) (W : Set (Completion.Ambient disk))
    (hW : W ⊆ (S.atlas.charts s).chart.chart.target)
    (hWV : ∀ z ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart,
      uniformizingMap S.completion nu (S.atlas.charts s).chart z ∈ W → z ∈ V)
    (f : Completion.Ambient disk → ℝ) (hc : HasCompactSupport f) (hs : tsupport f ⊆ W) :
    tsupport (actualNormalOrbifoldScalarTest S s f) ⊆ V := by
  intro z hz
  obtain ⟨hzU,hzf⟩ := actualNormalOrbifoldScalarTest_support_ambient S s f hc (hs.trans hW) z hz
  exact hWV z hzU (hs hzf)

#print axioms exists_actualNormalAxisAmbientPatch
#print axioms actualNormalOrbifoldScalarTest_support_patch
end KnotHolonomy.ContractRevision20261030.ActualNormalAxisGreenPatch
end
