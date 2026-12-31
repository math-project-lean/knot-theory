import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
import KnotHolonomy.FullContracts20261013.ASDClosedGraph
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open Set Function MeasureTheory Manifold Bundle Filter
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm (actualNormalizedCoverDensity)
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Bundle InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure
universe u
open private tangential_apply normalInclusion_apply normalProjection_apply from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone (coverMap coverMap_norm)

def ExpectedOriginalB2837AxisCenteredPhysicalCoverMeasure : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    let μ := S.measure;
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk) (c : Model 4),
      ASDGeometry.normalProjection c = 0 →
      let C := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let φ : D → P := ASDAdjoint.coverPoint ν C;
      let i : D → Model 4 := Subtype.val;
      let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s);
      let μc := (volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (ρ z));
      let μd := Measure.comap i μc;
      let μcRaw := (volume : Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal ((ν : ℝ) * ρ z));
      let μdRaw := Measure.comap i μcRaw;
      let V : Set P := {q | q.val ∈ C.chart.target};
      let B : Set ℝ → Set (Model 4) := fun A => {z | dist z c ∈ A};
      let Bd : Set ℝ → Set D := fun A => i ⁻¹' B A;
      let Bp : Set ℝ → Set P := fun A =>
        {q | q.val ∈ C.chart.target ∧ dist (C.chart.symm q.val) c ∈ A};
      (∀ z : Model 4, dist (ASDGeometry.normalUniformizingCoordinates ν z) c = dist z c) ∧
      μcRaw = (ν : ℝ≥0∞) • μc ∧ μdRaw = (ν : ℝ≥0∞) • μd ∧
      (∀ r : ℝ, μc (B {r}) = 0 ∧ μd (Bd {r}) = 0 ∧ μ (Bp {r}) = 0) ∧
      ∀ A : Set ℝ, MeasurableSet A →
        MeasurableSet (Bd A) ∧ MeasurableSet (Bp A) ∧
        φ ⁻¹' Bp A = Bd A ∧
        Measure.map i (μd.restrict (Bd A)) = μc.restrict (U ∩ B A) ∧
        Measure.map φ (μd.restrict (Bd A)) = μ.restrict (Bp A) ∧
        Measure.map φ (μdRaw.restrict (Bd A)) = (ν : ℝ≥0∞) • μ.restrict (Bp A) ∧
        ∀ (F Fref : ASDClosedGraph.TwoForm S.bundle),
          let κ : P → ℝ := fun q =>
            ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F q -
            ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric Fref q;
          IntegrableOn κ V μ →
          (∫ z in Bd A, κ (φ z) ∂μd) = ∫ q in Bp A, κ q ∂μ ∧
          (∫ z in Bd A, κ (φ z) ∂μdRaw) = (ν : ℝ) * ∫ q in Bp A, κ q ∂μ

/-- The normal radius identity survives translation by a genuine fixed-axis center. -/
private theorem centered_radius (ν : ℕ) (c z : Model 4)
    (hc : ASDGeometry.normalProjection c = 0) :
    dist (ASDGeometry.normalUniformizingCoordinates ν z) c = dist z c := by
  let v := ASDGeometry.normalProjection z
  let w := coverMap ν v
  have h2 : c 2 = 0 := by
    rw [← (normalProjection_apply c).1, hc]
    rfl
  have h3 : c 3 = 0 := by
    rw [← (normalProjection_apply c).2, hc]
    rfl
  have hv0 : v 0 = z 2 := (normalProjection_apply z).1
  have hv1 : v 1 = z 3 := (normalProjection_apply z).2
  have hw : ‖w‖ = ‖v‖ := coverMap_norm ν v
  have hnormal : (w 0)^2 + (w 1)^2 = (z 2)^2 + (z 3)^2 := by
    have hsq := congrArg (fun t : ℝ => t^2) hw
    simpa only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hv0, hv1] using hsq
  have hq :
      ASDGeometry.normalUniformizingCoordinates ν z 0 = z 0 ∧
      ASDGeometry.normalUniformizingCoordinates ν z 1 = z 1 ∧
      ASDGeometry.normalUniformizingCoordinates ν z 2 = w 0 ∧
      ASDGeometry.normalUniformizingCoordinates ν z 3 = w 1 := by
    change (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion w) 0 = z 0 ∧
      (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion w) 1 = z 1 ∧
      (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion w) 2 = w 0 ∧
      (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion w) 3 = w 1
    simp only [PiLp.add_apply, (tangential_apply z).1, (tangential_apply z).2.1,
      (tangential_apply z).2.2.1, (tangential_apply z).2.2.2,
      (normalInclusion_apply w).1, (normalInclusion_apply w).2.1,
      (normalInclusion_apply w).2.2.1, (normalInclusion_apply w).2.2.2,
      add_zero, zero_add, and_self]
  have hs : (dist (ASDGeometry.normalUniformizingCoordinates ν z) c)^2 = (dist z c)^2 := by
    simp only [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
      PiLp.sub_apply, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, h2, h3, sub_zero]
    linarith only [hnormal]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hs

set_option linter.style.haveILetI false in
/-- On the actual adapted chart, centered windows descend before integration. -/
theorem the_original_axis_centered_windows_keep_their_actual_physical_cover_measure :
    ExpectedOriginalB2837AxisCenteredPhysicalCoverMeasure.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro μ hG s c hc C U D φ i ρ μc μd μcRaw μdRaw V B Bd Bp
  obtain ⟨hOff, _, hAxisNull, _, _, hCover, _⟩ :=
    OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality.the_original_scalar_axis_tests_keep_their_actual_cover_self_duality
      S hG s
  have hφ : MeasurePreserving φ μd (μ.restrict V) := hCover
  have hOffLocal : D = U \ {z | ASDGeometry.normalProjection z = 0} := hOff
  have hD : MeasurableSet D := (original_off_axis_source_isOpen G ν C).measurableSet
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hD
  have hU : μc.restrict D = μc.restrict U := by
    apply Measure.restrict_congr_set
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hAxisNull] with z hz
    change (z ∈ D) = (z ∈ U)
    rw [hOffLocal]
    simp [hz]
  have hFullMap : Measure.map i μd = μc.restrict U :=
    (map_comap_subtype_coe hD μc).trans hU
  have hVopen : IsOpen V :=
    C.chart.open_target.preimage (continuous_subtype_val : Continuous (Subtype.val : P → _))
  have hInv : ContinuousOn (fun q : P => C.chart.symm q.val) V :=
    C.chart.symm.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hq => hq)
  have hM (A : Set ℝ) (hA : MeasurableSet A) : MeasurableSet (Bp A) := by
    let f : V → ℝ := fun q => dist (C.chart.symm q.val.val) c
    have hci : Continuous (fun q : V => C.chart.symm q.val.val) :=
      continuousOn_iff_continuous_domRestrict.mp hInv
    have hcf : Continuous f := hci.dist continuous_const
    have hf : Measurable f := hcf.measurable
    have he : MeasurableEmbedding (Subtype.val : V → P) :=
      MeasurableEmbedding.subtype_coe hVopen.measurableSet
    have hs : (Subtype.val : V → P) '' (f ⁻¹' A) = Bp A := by
      ext q
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.property, hz⟩
      · intro h
        exact ⟨⟨q, h.1⟩, h.2, rfl⟩
    rw [← hs]
    exact he.measurableSet_image.mpr (hf hA)
  have hBpSub (A : Set ℝ) : Bp A ⊆ V := fun _ h => h.1
  have hB (A : Set ℝ) (hA : MeasurableSet A) : MeasurableSet (B A) :=
    (continuous_id.dist continuous_const).measurable hA
  have hPull (A : Set ℝ) : φ ⁻¹' Bp A = Bd A := by
    ext z
    have hz : ASDGeometry.normalUniformizingCoordinates ν z.val ∈ C.chart.source := z.property.1
    change (C.chart (ASDGeometry.normalUniformizingCoordinates ν z.val) ∈ C.chart.target ∧
      dist (C.chart.symm (C.chart (ASDGeometry.normalUniformizingCoordinates ν z.val))) c ∈ A) ↔
      dist z.val c ∈ A
    rw [C.chart.left_inv hz, centered_radius ν c z.val hc]
    exact and_iff_right (C.chart.map_source hz)
  have hRawC : μcRaw = (ν : ℝ≥0∞) • μc := by
    change (volume : Measure (Model 4)).withDensity
      (fun z => ENNReal.ofReal ((ν : ℝ) * ρ z)) =
      (ν : ℝ≥0∞) • (volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (ρ z))
    rw [← withDensity_smul' (ν : ℝ≥0∞) (fun z : Model 4 => ENNReal.ofReal (ρ z))
      (ENNReal.natCast_ne_top ν)]
    congr 1
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg ν),
      ENNReal.ofReal_natCast]
  have hRawD : μdRaw = (ν : ℝ≥0∞) • μd := by
    change Measure.comap i μcRaw = (ν : ℝ≥0∞) • Measure.comap i μc
    rw [hRawC, Measure.comap_smul]
  have hDown (A : Set ℝ) (hA : MeasurableSet A) :
      Measure.map φ (μd.restrict (Bd A)) = μ.restrict (Bp A) := by
    rw [← hPull A, ← Measure.restrict_map hφ.measurable (hM A hA), hφ.map_eq,
      Measure.restrict_restrict_of_subset (hBpSub A)]
  refine ⟨fun z => centered_radius ν c z hc, hRawC, hRawD, ?_, ?_⟩
  · intro r
    have hB0 : B {r} = Metric.sphere c r := rfl
    have hVol : (volume : Measure (Model 4)) (B {r}) = 0 := by
      rw [hB0]
      exact Measure.addHaar_sphere volume c r
    have hμ0 : μc (B {r}) = 0 := withDensity_absolutelyContinuous _ _ hVol
    have hμd0 : μd (Bd {r}) = 0 := by
      change μd (i ⁻¹' B {r}) = 0
      rw [← hi.map_apply μd (B {r}), hFullMap, Measure.restrict_apply (hB _ (measurableSet_singleton r))]
      exact measure_mono_null inter_subset_left hμ0
    refine ⟨hμ0, hμd0, ?_⟩
    have hEq := hDown {r} (measurableSet_singleton r)
    rw [Measure.restrict_eq_zero.mpr hμd0, Measure.map_zero] at hEq
    exact Measure.restrict_eq_zero.mp hEq.symm
  · intro A hA
    have hRestr : Measure.map i (μd.restrict (Bd A)) = μc.restrict (U ∩ B A) := by
      change Measure.map i (μd.restrict (i ⁻¹' B A)) = _
      rw [← Measure.restrict_map hi.measurable (hB A hA), hFullMap,
        Measure.restrict_restrict (hB A hA), Set.inter_comm]
    have hMap := hDown A hA
    have hMapRaw : Measure.map φ (μdRaw.restrict (Bd A)) = (ν : ℝ≥0∞) • μ.restrict (Bp A) := by
      rw [hRawD, Measure.restrict_smul, Measure.map_smul _ hφ.measurable.aemeasurable, hMap]
    refine ⟨hi.measurable (hB A hA), hM A hA, hPull A, hRestr, hMap, hMapRaw, ?_⟩
    intro F Fref κ hκ
    have hm : AEStronglyMeasurable κ (Measure.map φ (μd.restrict (Bd A))) := by
      rw [hMap]
      exact (hκ.mono_set (hBpSub A)).aestronglyMeasurable
    have he := integral_map hφ.measurable.aemeasurable hm
    rw [hMap] at he
    change (∫ q in Bp A, κ q ∂μ) = ∫ z in Bd A, κ (φ z) ∂μd at he
    refine ⟨he.symm, ?_⟩
    change (∫ z, κ (φ z) ∂(μdRaw.restrict (Bd A))) = _
    rw [hRawD, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_natCast,
      smul_eq_mul]
    exact congrArg (fun a : ℝ => (ν : ℝ) * a) he.symm

end KnotHolonomy.ProofExecution20261113.OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure
