import KnotHolonomy.ContractRevision20261021.OrbifoldScalarBumps
import KnotHolonomy.ContractRevision20261020.PositiveWeightActualTime

/-!
An actual global scalar on the SAME ambient orbifold, positive on its deleted
complement but zero at a specified surface point. The construction is confined
to any chosen open neighborhood of that point and is exactly one elsewhere.
All full-cover smoothness is proved using the original radius-preserving
uniformizing map and overlap laws. No positive-axis admission is inserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.OriginalWeightAxisFactor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness
open KnotHolonomy.ContractRevision20261029
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarBumps
universe u

def axisCutoffProfile (c : Model 4) (innerSq outerSq : ℝ) (z : Model 4) : ℝ :=
  actualAxisBump c innerSq outerSq z / (1 + ‖ASDGeometry.normalProjection z‖ ^ 2)

theorem axisCutoffProfile_smooth (c : Model 4) (innerSq outerSq : ℝ) :
    ContDiff ℝ ∞ (axisCutoffProfile c innerSq outerSq) := by
  apply (actualAxisBump_contDiff c innerSq outerSq).div
    (contDiff_const.add (ASDGeometry.normalProjection.contDiff.norm_sq (𝕜 := ℝ)))
  intro z
  positivity

theorem axisCutoffProfile_uniformizing (nu : ℕ) (c : Model 4)
    (innerSq outerSq : ℝ) (z : Model 4) :
    axisCutoffProfile c innerSq outerSq (ASDGeometry.normalUniformizingCoordinates nu z) =
      axisCutoffProfile c innerSq outerSq z := by
  simp only [axisCutoffProfile,actualAxisBump_uniformizing,actualNormalProjection_uniformizing,
    KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap_norm]

theorem axisCutoffProfile_tsupport_subset (c : Model 4) (innerSq outerSq : ℝ) :
    tsupport (axisCutoffProfile c innerSq outerSq) ⊆
      tsupport (actualAxisBump c innerSq outerSq) := by
  apply closure_mono
  intro z hz hb
  exact hz (by simp only [axisCutoffProfile,hb,zero_div])

theorem axisCutoffProfile_bounds (c : Model 4) (innerSq outerSq : ℝ) (z : Model 4) :
    0 ≤ axisCutoffProfile c innerSq outerSq z ∧ axisCutoffProfile c innerSq outerSq z ≤ 1 := by
  have hd : 0 < 1 + ‖ASDGeometry.normalProjection z‖ ^ 2 := by positivity
  constructor
  · exact div_nonneg (actualAxisBump_nonneg _ _ _ _) hd.le
  · apply (div_le_one hd).mpr
    exact (actualAxisBump_le_one _ _ _ _).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem axisCutoffProfile_lt_one_off_axis (c : Model 4) (innerSq outerSq : ℝ)
    (z : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) :
    axisCutoffProfile c innerSq outerSq z < 1 := by
  apply (div_lt_one (by positivity : 0 < 1 + ‖ASDGeometry.normalProjection z‖ ^ 2)).mpr
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hle := actualAxisBump_le_one c innerSq outerSq z
  linarith

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

def globalAxisFactor (C : ASDGeometry.AdaptedNormalChart G)
    (c : Model 4) (innerSq outerSq : ℝ) (q : Completion.Ambient d) : ℝ :=
  1 - chartZeroExtension G C (axisCutoffProfile c innerSq outerSq) q

theorem globalAxisFactor_complement_bounds
    (C : ASDGeometry.AdaptedNormalChart G) (c : Model 4) (innerSq outerSq : ℝ)
    (q : ASDGeometry.Complement G) :
    0 < globalAxisFactor G C c innerSq outerSq q.val ∧
      globalAxisFactor G C c innerSq outerSq q.val ≤ 1 := by
  classical
  by_cases hq : q.val ∈ C.chart.target
  · have hn : ASDGeometry.normalProjection (C.chart.symm q.val) ≠ 0 := by
      intro hz
      have hs := (C.surface_iff _ (C.chart.map_target hq)).mpr
        ((normalProjection_eq_zero_iff _).mp hz)
      rw [C.chart.right_inv hq] at hs
      exact q.property hs
    have hb := axisCutoffProfile_bounds c innerSq outerSq (C.chart.symm q.val)
    have hl := axisCutoffProfile_lt_one_off_axis c innerSq outerSq (C.chart.symm q.val) hn
    simp only [globalAxisFactor,chartZeroExtension,if_pos hq]
    exact ⟨sub_pos.mpr hl,sub_le_self _ hb.1⟩
  · simp only [globalAxisFactor,chartZeroExtension,if_neg hq,sub_zero]
    exact ⟨zero_lt_one,le_rfl⟩

variable {G} (E : ASDSectors.FramedSU2Bundle.{u} d G)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

theorem globalAxisFactor_regular
    (t : Completion.Surface d) (c : Model 4) (hc : ASDGeometry.normalProjection c = 0)
    (innerSq R : ℝ) (hR : 0 ≤ R) (hio : innerSq < R ^ 2)
    (hball : Metric.closedBall c R ⊆ (atlas.charts t).chart.chart.source) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (globalAxisFactor G (atlas.charts t).chart c innerSq (R ^ 2)) ∧
    ASDDomains.OrbifoldScalar E atlas
      (fun q => globalAxisFactor G (atlas.charts t).chart c innerSq (R ^ 2) q.val) ∧
    tsupport (chartZeroExtension G (atlas.charts t).chart (axisCutoffProfile c innerSq (R ^ 2))) ⊆
      (atlas.charts t).chart.chart '' Metric.closedBall c R := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hs := (axisCutoffProfile_tsupport_subset c innerSq (R^2)).trans
    (actualAxisBump_tsupport_subset_closedBall c hc innerSq R hR hio)
  have hk := (isCompact_closedBall c R).of_isClosed_subset (isClosed_tsupport _) hs
  have ht := hs.trans hball
  refine ⟨contMDiff_const.sub (chartZeroExtension_contMDiff G _ _
    (axisCutoffProfile_smooth c innerSq (R^2)) hk ht),?_,
    (chartZeroExtension_tsupport_subset G _ _ hk ht).trans (image_mono hs)⟩
  apply orbifoldScalar_of_canonical_lifts E atlas
  intro s
  apply contDiffOn_const.sub
  apply chartZeroExtension_all_lifts_contDiffOn E atlas t _ hk ht _ s
  apply (axisCutoffProfile_smooth c innerSq (R^2)).contDiffOn.congr
  intro z _
  exact axisCutoffProfile_uniformizing nu c innerSq (R^2) z

/-- Both the radius and the support are constructed in the requested open set.
This is an actual global scalar, with the same original full-cover admission. -/
theorem exists_globalAxisFactor (t : Completion.Surface d)
    (U : Set (Completion.Ambient d)) (hU : IsOpen U)
    (hp : Completion.surfaceMap d t ∈ U) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ f : Completion.Ambient d → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f ∧
      ASDDomains.OrbifoldScalar E atlas (fun q => f q.val) ∧
      (∀ q : ASDGeometry.Complement G, 0 < f q.val ∧ f q.val ≤ 1) ∧
      f (Completion.surfaceMap d t) = 0 ∧
      (∀ q ∉ U, f q = 1) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let C := (atlas.charts t).chart
  let p := Completion.surfaceMap d t
  let c := C.chart.symm p
  have hpt : p ∈ C.chart.target := atlas.covers_surface t
  have hcs : c ∈ C.chart.source := C.chart.map_target hpt
  have hCp : C.chart c = p := C.chart.right_inv hpt
  have hCcont : ContinuousAt C.chart c :=
    C.chart.continuousOn.continuousAt (C.chart.open_source.mem_nhds hcs)
  have hnhds : C.chart.source ∩ C.chart ⁻¹' U ∈ 𝓝 c :=
    inter_mem (C.chart.open_source.mem_nhds hcs)
      (hCcont.preimage_mem_nhds (by simpa only [hCp] using hU.mem_nhds hp))
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have houter : Metric.closedBall c (R/2) ⊆ C.chart.source ∩ C.chart ⁻¹' U :=
    (Metric.closedBall_subset_ball (by linarith : R/2 < R)).trans hball
  have hc : ASDGeometry.normalProjection c = 0 := actualSurfaceChartCenter_axis E atlas t
  have hio : (R/4)^2 < (R/2)^2 := by nlinarith [sq_pos_of_pos hR]
  have hr : 0 ≤ R/2 := by linarith
  let f := globalAxisFactor G C c ((R/4)^2) ((R/2)^2)
  obtain ⟨hs,ho,ht⟩ := globalAxisFactor_regular E atlas t c hc ((R/4)^2) (R/2) hr hio
    (houter.trans inter_subset_left)
  refine ⟨f,hs,ho,globalAxisFactor_complement_bounds G C c ((R/4)^2) ((R/2)^2),?_,?_⟩
  · change 1 - chartZeroExtension G C (axisCutoffProfile c ((R/4)^2) ((R/2)^2)) p = 0
    rw [← hCp,chartZeroExtension_in_chart G C _ hcs]
    have hb : actualAxisBump c ((R/4)^2) ((R/2)^2) c = 1 := by
      apply actualAxisBump_eq_one c hio
      rw [actualAxisSquaredDistance_eq_norm_sub_sq c c hc]
      simp only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
    simp only [axisCutoffProfile,hb,hc,norm_zero,zero_pow (by decide : 2 ≠ 0),
      add_zero,div_one,sub_self]
  · intro q hq
    have hn : q ∉ tsupport (chartZeroExtension G C (axisCutoffProfile c ((R/4)^2) ((R/2)^2))) := by
      intro hh
      obtain ⟨z,hz,rfl⟩ := ht hh
      exact hq (houter hz).2
    change 1 - chartZeroExtension G C (axisCutoffProfile c ((R/4)^2) ((R/2)^2)) q = 1
    rw [image_eq_zero_of_notMem_tsupport hn,sub_zero]

#print axioms axisCutoffProfile_smooth
#print axioms axisCutoffProfile_uniformizing
#print axioms globalAxisFactor_complement_bounds
#print axioms globalAxisFactor_regular
#print axioms exists_globalAxisFactor
end KnotHolonomy.ContractRevision20261029.OriginalWeightAxisFactor
