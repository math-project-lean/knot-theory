import KnotHolonomy.ContractRevision20261020.NativeNormalCoverSections
import KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness
import Mathlib.Geometry.Manifold.BumpFunction

/-!
Explicit scalar localization for the SAME actual orbifold. A compactly
supported radial bump in an adapted chart is extended by zero in the actual
ambient manifold. Its full-cover smoothness is transported to every other
supplied chart by the original smooth overlap above the same base point.

The radius-preserving normal map is only used continuously at its axis.
No differentiability of that map at the axis, new atlas condition, partition
of unity, tensor density, or analytic conclusion is assumed here.
-/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261021.OrbifoldScalarBumps
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverSections
open KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- Zero extension in the literal original partial chart. -/
def chartZeroExtension (C : ASDGeometry.AdaptedNormalChart G)
    (f : Model 4 → ℝ) (q : Completion.Ambient d) : ℝ := by
  classical
  exact if q ∈ C.chart.target then f (C.chart.symm q) else 0

theorem chartZeroExtension_in_chart (C : ASDGeometry.AdaptedNormalChart G)
    (f : Model 4 → ℝ) {z : Model 4} (hz : z ∈ C.chart.source) :
    chartZeroExtension G C f (C.chart z) = f z := by
  simp only [chartZeroExtension, if_pos (C.chart.map_source hz), C.chart.left_inv hz]

theorem chartZeroExtension_tsupport_subset
    (C : ASDGeometry.AdaptedNormalChart G) (f : Model 4 → ℝ)
    (hc : IsCompact (tsupport f)) (hsub : tsupport f ⊆ C.chart.source) :
    tsupport (chartZeroExtension G C f) ⊆ C.chart '' tsupport f := by
  letI := G.ambientT2
  apply closure_minimal
  · intro q hq
    by_cases ht : q ∈ C.chart.target
    · refine ⟨C.chart.symm q, ?_, C.chart.right_inv ht⟩
      apply subset_tsupport f
      simpa only [Function.mem_support, chartZeroExtension, if_pos ht] using hq
    · exfalso
      exact hq (by simp only [chartZeroExtension, if_neg ht])
  · exact (hc.image_of_continuousOn (C.chart.continuousOn.mono hsub)).isClosed

theorem chartZeroExtension_hasCompactSupport
    (C : ASDGeometry.AdaptedNormalChart G) (f : Model 4 → ℝ)
    (hc : IsCompact (tsupport f)) (hsub : tsupport f ⊆ C.chart.source) :
    HasCompactSupport (chartZeroExtension G C f) := by
  letI := G.ambientT2
  exact (hc.image_of_continuousOn (C.chart.continuousOn.mono hsub)).of_isClosed_subset
    (isClosed_tsupport _) (chartZeroExtension_tsupport_subset G C f hc hsub)

theorem chartZeroExtension_contMDiff
    (C : ASDGeometry.AdaptedNormalChart G) (f : Model 4 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : IsCompact (tsupport f))
    (hsub : tsupport f ⊆ C.chart.source) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (chartZeroExtension G C f) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply contMDiff_of_tsupport
  intro q hq
  obtain ⟨z, hz, rfl⟩ := chartZeroExtension_tsupport_subset G C f hc hsub hq
  have ht := C.chart.map_source (hsub hz)
  apply (hf.contDiffAt.contMDiffAt.comp (C.chart z)
    (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds ht))).congr_of_eventuallyEq
  filter_upwards [C.chart.open_target.mem_nhds ht] with y hy
  simp only [chartZeroExtension, if_pos hy, Function.comp_apply]

theorem actualAxisSquaredDistance_eq_norm_sub_sq
    (c z : Model 4) (hc : ASDGeometry.normalProjection c = 0) :
    actualAxisSquaredDistance c z = ‖z - c‖ ^ 2 := by
  have ht : ASDGeometry.tangentialProjection c = c := by
    have h := actualNormalCoordinate_decomposition c
    simpa only [hc, map_zero, add_zero] using h
  simpa only [actualAxisSquaredDistance, map_sub, ht, hc, sub_zero] using
    (actualNormalCoordinate_norm_sq (z - c)).symm

theorem actualAxisBump_tsupport_subset_closedBall
    (c : Model 4) (hc : ASDGeometry.normalProjection c = 0)
    (innerSq R : ℝ) (hR : 0 ≤ R) (hio : innerSq < R ^ 2) :
    tsupport (actualAxisBump c innerSq (R ^ 2)) ⊆ Metric.closedBall c R := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra h
  have hlt : R < ‖z - c‖ := lt_of_not_ge h
  apply hz
  apply actualAxisBump_eq_zero c hio
  rw [actualAxisSquaredDistance_eq_norm_sub_sq c z hc]
  nlinarith [norm_nonneg (z - c)]

theorem actualAxisBump_hasCompactSupport
    (c : Model 4) (hc : ASDGeometry.normalProjection c = 0)
    (innerSq R : ℝ) (hR : 0 ≤ R) (hio : innerSq < R ^ 2) :
    HasCompactSupport (actualAxisBump c innerSq (R ^ 2)) :=
  (isCompact_closedBall c R).of_isClosed_subset (isClosed_tsupport _)
    (actualAxisBump_tsupport_subset_closedBall c hc innerSq R hR hio)

variable {G} (E : ASDSectors.FramedSU2Bundle.{u} d G)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

/-- A local regularity statement about an explicitly constructed scalar,
not an extra Raw input. Full-cover germs transfer along the supplied overlap. -/
theorem chartZeroExtension_all_lifts_contDiffOn
    (t : Completion.Surface d) (f : Model 4 → ℝ)
    (hc : IsCompact (tsupport f))
    (hsub : tsupport f ⊆ (atlas.charts t).chart.chart.source)
    (hlift : ContDiffOn ℝ ∞
      (fun z => f (ASDGeometry.normalUniformizingCoordinates nu z))
      (ASDGeometry.uniformizingSource G nu (atlas.charts t).chart))
    (s : Completion.Surface d) :
    ContDiffOn ℝ ∞
      (fun z => chartZeroExtension G (atlas.charts t).chart f
        (ASDGeometry.uniformizingMap G nu (atlas.charts s).chart z))
      (ASDGeometry.uniformizingSource G nu (atlas.charts s).chart) := by
  have hown : ContDiffOn ℝ ∞
      (fun z => chartZeroExtension G (atlas.charts t).chart f
        (ASDGeometry.uniformizingMap G nu (atlas.charts t).chart z))
      (ASDGeometry.uniformizingSource G nu (atlas.charts t).chart) := by
    apply hlift.congr
    intro z hz
    exact chartZeroExtension_in_chart G (atlas.charts t).chart f hz
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  let p := ASDGeometry.uniformizingMap G nu (atlas.charts s).chart z
  by_cases hp : p ∈ (atlas.charts t).chart.chart.target
  · let y := (atlas.charts t).chart.chart.symm p
    let w := actualNormalCoverSection nu y
    have hw : w ∈ ASDGeometry.uniformizingSource G nu (atlas.charts t).chart := by
      change ASDGeometry.normalUniformizingCoordinates nu w ∈
        (atlas.charts t).chart.chart.source
      rw [actualNormalCoverSection_covers nu (atlas.charts t).positive_order]
      exact (atlas.charts t).chart.chart.map_target hp
    have hbase : p = ASDGeometry.uniformizingMap G nu (atlas.charts t).chart w := by
      change p = (atlas.charts t).chart.chart
        (ASDGeometry.normalUniformizingCoordinates nu w)
      rw [actualNormalCoverSection_covers nu (atlas.charts t).positive_order]
      exact ((atlas.charts t).chart.chart.right_inv hp).symm
    exact ambientScalarLift_contDiffAt_of_overlap E atlas
      (chartZeroExtension G (atlas.charts t).chart f) s t z w hz hw hbase
      (hown.contDiffAt ((atlas.charts t).uniformizing_open.mem_nhds hw))
  · have hn : p ∉ tsupport (chartZeroExtension G (atlas.charts t).chart f) := by
      intro h
      obtain ⟨y, hy, hbase⟩ := chartZeroExtension_tsupport_subset G
        (atlas.charts t).chart f hc hsub h
      apply hp
      rw [← hbase]
      exact (atlas.charts t).chart.chart.map_source (hsub hy)
    have hzero := notMem_tsupport_iff_eventuallyEq.mp hn
    have hcont : ContinuousAt (ASDGeometry.uniformizingMap G nu (atlas.charts s).chart) z :=
      ((atlas.charts s).chart.chart.continuousOn.continuousAt
        ((atlas.charts s).chart.chart.open_source.mem_nhds hz)).comp
        (ASDGeometry.normalUniformizingCoordinates_continuous nu).continuousAt
    exact contDiffAt_const.congr_of_eventuallyEq (hzero.comp_tendsto hcont)

theorem orbifoldScalar_of_canonical_lifts
    (rho : Completion.Ambient d → ℝ)
    (h : ∀ s : Completion.Surface d, ContDiffOn ℝ ∞
      (fun z => rho (ASDGeometry.uniformizingMap G nu (atlas.charts s).chart z))
      (ASDGeometry.uniformizingSource G nu (atlas.charts s).chart)) :
    ASDDomains.OrbifoldScalar E atlas (fun q => rho q.val) := by
  intro s
  refine ⟨_, h s, ?_, ?_⟩
  · intro z
    rfl
  · intro k z hz
    exact congrArg rho ((atlas.charts s).deck_base k z hz)

theorem actualAmbientAxisBump_orbifoldScalar
    (t : Completion.Surface d) (c : Model 4)
    (hc : ASDGeometry.normalProjection c = 0)
    (innerSq R : ℝ) (hR : 0 ≤ R) (hio : innerSq < R ^ 2)
    (hball : Metric.closedBall c R ⊆ (atlas.charts t).chart.chart.source) :
    ASDDomains.OrbifoldScalar E atlas
      (fun q => actualAmbientAxisBump G (atlas.charts t).chart c innerSq (R ^ 2) q.val) := by
  apply orbifoldScalar_of_canonical_lifts E atlas
  intro s
  refine chartZeroExtension_all_lifts_contDiffOn E atlas t
    (actualAxisBump c innerSq (R ^ 2))
    (actualAxisBump_hasCompactSupport c hc innerSq R hR hio)
    ((actualAxisBump_tsupport_subset_closedBall c hc innerSq R hR hio).trans hball) ?_ s
  apply (actualAxisBump_contDiff c innerSq (R ^ 2)).contDiffOn.congr
  intro z _
  exact actualAxisBump_uniformizing nu c innerSq (R ^ 2) z

/-- A concrete actual ambient smooth, compactly supported, orbifold-smooth
radial bump. All cover smoothness is proved for this same scalar. -/
theorem actualAmbientAxisBump_regular
    (t : Completion.Surface d) (c : Model 4)
    (hc : ASDGeometry.normalProjection c = 0)
    (innerSq R : ℝ) (hR : 0 ≤ R) (hio : innerSq < R ^ 2)
    (hball : Metric.closedBall c R ⊆ (atlas.charts t).chart.chart.source) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let rho := actualAmbientAxisBump G (atlas.charts t).chart c innerSq (R ^ 2)
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ rho ∧ HasCompactSupport rho ∧
      tsupport rho ⊆ (atlas.charts t).chart.chart '' Metric.closedBall c R ∧
      ASDDomains.OrbifoldScalar E atlas (fun q => rho q.val) ∧
      (∀ q, rho q ∈ Icc 0 1) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hs := actualAxisBump_tsupport_subset_closedBall c hc innerSq R hR hio
  have hk := actualAxisBump_hasCompactSupport c hc innerSq R hR hio
  have ht := hs.trans hball
  refine ⟨chartZeroExtension_contMDiff G _ _ (actualAxisBump_contDiff c innerSq (R ^ 2)) hk ht,
    chartZeroExtension_hasCompactSupport G _ _ hk ht,
    (chartZeroExtension_tsupport_subset G _ _ hk ht).trans (image_mono hs),
    actualAmbientAxisBump_orbifoldScalar E atlas t c hc innerSq R hR hio hball, ?_⟩
  intro q
  by_cases hq : q ∈ (atlas.charts t).chart.chart.target
  · simp only [actualAmbientAxisBump, if_pos hq, mem_Icc]
    exact ⟨actualAxisBump_nonneg _ _ _ _, actualAxisBump_le_one _ _ _ _⟩
  · simp only [actualAmbientAxisBump, if_neg hq, mem_Icc]
    exact ⟨le_rfl, zero_le_one⟩

theorem actualSurfaceChartCenter_axis (t : Completion.Surface d) :
    ASDGeometry.normalProjection
      ((atlas.charts t).chart.chart.symm (Completion.surfaceMap d t)) = 0 := by
  apply (normalProjection_eq_zero_iff _).mpr
  apply ((atlas.charts t).chart.surface_iff _
    ((atlas.charts t).chart.chart.map_target (atlas.covers_surface t))).mp
  rw [(atlas.charts t).chart.chart.right_inv (atlas.covers_surface t)]
  exact mem_range_self t

/-- A single actual scalar is simultaneously smooth on the physical ambient
manifold, smooth on EVERY original full normal cover, compactly supported in
the requested neighborhood, and equal to one near the same surface point.
The radii and support conditions are constructed, not extra input conditions. -/
theorem exists_actualSurfaceOrbifoldBump (t : Completion.Surface d)
    (U : Set (Completion.Ambient d)) (hU : IsOpen U)
    (hp : Completion.surfaceMap d t ∈ U) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ rho : Completion.Ambient d → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ rho ∧ HasCompactSupport rho ∧
      tsupport rho ⊆ U ∧
      ASDDomains.OrbifoldScalar E atlas (fun q => rho q.val) ∧
      (∀ᶠ q in 𝓝 (Completion.surfaceMap d t), rho q = 1) ∧
      (∀ q, rho q ∈ Icc 0 1) := by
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
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have houter : Metric.closedBall c (R / 2) ⊆ C.chart.source ∩ C.chart ⁻¹' U :=
    (Metric.closedBall_subset_ball (by linarith : R / 2 < R)).trans hball
  have hsource : Metric.closedBall c (R / 2) ⊆ C.chart.source :=
    houter.trans inter_subset_left
  have hc : ASDGeometry.normalProjection c = 0 := actualSurfaceChartCenter_axis E atlas t
  have hr : 0 ≤ R / 2 := by linarith
  have hio : (R / 4) ^ 2 < (R / 2) ^ 2 := by nlinarith [sq_pos_of_pos hR]
  let rho := actualAmbientAxisBump G C c ((R / 4) ^ 2) ((R / 2) ^ 2)
  obtain ⟨hsmooth, hcompact, hsupport, horb, hrange⟩ :=
    actualAmbientAxisBump_regular E atlas t c hc ((R / 4) ^ 2) (R / 2) hr hio hsource
  refine ⟨rho, hsmooth, hcompact, ?_, horb, ?_, hrange⟩
  · intro q hq
    obtain ⟨z, hz, rfl⟩ := hsupport hq
    exact (houter hz).2
  · have hcoord : ContinuousAt C.chart.symm p :=
      C.chart.symm.continuousOn.continuousAt (C.chart.open_target.mem_nhds hpt)
    have hnear : ∀ᶠ q in 𝓝 p, C.chart.symm q ∈ Metric.ball c (R / 4) :=
      hcoord.preimage_mem_nhds (Metric.ball_mem_nhds c (by linarith : 0 < R / 4))
    filter_upwards [C.chart.open_target.mem_nhds hpt, hnear] with q hq hclose
    dsimp only [rho]
    rw [actualAmbientAxisBump, if_pos hq]
    apply actualAxisBump_eq_one c hio
    rw [actualAxisSquaredDistance_eq_norm_sub_sq c _ hc]
    have hd : ‖C.chart.symm q - c‖ < R / 4 := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hclose
    nlinarith [norm_nonneg (C.chart.symm q - c)]

/-- Away from the actual divisor an ambient smooth scalar with support
disjoint from that divisor has the literal canonical full-cover lift.
At the axis the lift is locally zero, rather than a claimed smooth
composition with the nonsmooth radius-preserving base map. -/
theorem orbifoldScalar_of_support_away_surface
    (rho : Completion.Ambient d → ℝ)
    (hrho : letI := G.ambientCharts
      letI := G.ambientManifold
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ rho)
    (hsupport : Disjoint (tsupport rho) (range (Completion.surfaceMap d))) :
    ASDDomains.OrbifoldScalar E atlas (fun q => rho q.val) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply orbifoldScalar_of_canonical_lifts E atlas
  intro s z hz
  apply ContDiffAt.contDiffWithinAt
  by_cases hn : ASDGeometry.normalProjection z = 0
  · have hbase : ASDGeometry.uniformizingMap G nu (atlas.charts s).chart z ∈
        range (Completion.surfaceMap d) :=
      (actualUniformizingMap_surface_iff G nu (atlas.charts s).chart z hz).mpr hn
    have hout : ASDGeometry.uniformizingMap G nu (atlas.charts s).chart z ∉
        tsupport rho := by
      intro h
      exact Set.disjoint_left.mp hsupport h hbase
    have hzero := notMem_tsupport_iff_eventuallyEq.mp hout
    have hcont : ContinuousAt (ASDGeometry.uniformizingMap G nu (atlas.charts s).chart) z :=
      ((atlas.charts s).chart.chart.continuousOn.continuousAt
        ((atlas.charts s).chart.chart.open_source.mem_nhds hz)).comp
        (ASDGeometry.normalUniformizingCoordinates_continuous nu).continuousAt
    exact contDiffAt_const.congr_of_eventuallyEq (hzero.comp_tendsto hcont)
  · exact (hrho.contMDiffAt.comp z
      (ASDGeometry.uniformizingMap_contMDiffAt G nu (atlas.charts s).chart hz hn)).contDiffAt

theorem exists_actualOffSurfaceOrbifoldBump (p : Completion.Ambient d)
    (hoff : p ∉ range (Completion.surfaceMap d))
    (U : Set (Completion.Ambient d)) (hU : IsOpen U) (hp : p ∈ U) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ rho : Completion.Ambient d → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ rho ∧ HasCompactSupport rho ∧
      tsupport rho ⊆ U ∧
      ASDDomains.OrbifoldScalar E atlas (fun q => rho q.val) ∧
      (∀ᶠ q in 𝓝 p, rho q = 1) ∧
      (∀ q, rho q ∈ Icc 0 1) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  have hnhds : U ∩ (range (Completion.surfaceMap d))ᶜ ∈ 𝓝 p :=
    (hU.inter G.surfaceClosed.isOpen_compl).mem_nhds ⟨hp, hoff⟩
  obtain ⟨f, _, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) p).mem_iff.mp hnhds
  refine ⟨f, f.contMDiff, f.hasCompactSupport, hf.trans inter_subset_left,
    orbifoldScalar_of_support_away_surface E atlas f f.contMDiff ?_,
    f.eventuallyEq_one, fun q => f.mem_Icc⟩
  exact Set.disjoint_left.mpr fun q hq hqs => (hf hq).2 hqs

/-- Local smooth scalar supply at EVERY point of the same ambient space.
This includes surface points, without an atlas selection or a new analytic
premise. It is the local ingredient for a subsequent locally finite cover. -/
theorem exists_actualOrbifoldBump (p : Completion.Ambient d)
    (U : Set (Completion.Ambient d)) (hU : IsOpen U) (hp : p ∈ U) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ rho : Completion.Ambient d → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ rho ∧ HasCompactSupport rho ∧
      tsupport rho ⊆ U ∧
      ASDDomains.OrbifoldScalar E atlas (fun q => rho q.val) ∧
      (∀ᶠ q in 𝓝 p, rho q = 1) ∧
      (∀ q, rho q ∈ Icc 0 1) := by
  by_cases h : p ∈ range (Completion.surfaceMap d)
  · obtain ⟨t, rfl⟩ := h
    exact exists_actualSurfaceOrbifoldBump E atlas t U hU hp
  · exact exists_actualOffSurfaceOrbifoldBump E atlas p h U hU hp

#print axioms chartZeroExtension_tsupport_subset
#print axioms chartZeroExtension_contMDiff
#print axioms actualAxisSquaredDistance_eq_norm_sub_sq
#print axioms actualAxisBump_tsupport_subset_closedBall
#print axioms chartZeroExtension_all_lifts_contDiffOn
#print axioms actualAmbientAxisBump_orbifoldScalar
#print axioms actualAmbientAxisBump_regular
#print axioms exists_actualSurfaceOrbifoldBump
#print axioms orbifoldScalar_of_support_away_surface
#print axioms exists_actualOffSurfaceOrbifoldBump
#print axioms exists_actualOrbifoldBump

end KnotHolonomy.ContractRevision20261021.OrbifoldScalarBumps
