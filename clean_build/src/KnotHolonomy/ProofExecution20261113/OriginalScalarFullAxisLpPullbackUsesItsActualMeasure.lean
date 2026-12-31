import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm (actualNormalizedCoverDensity)
open scoped _root_.Topology Manifold ContDiff ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarFullAxisLpPullbackUsesItsActualMeasure
universe u v

set_option linter.unusedVariables false in
def ExpectedWholeB2318 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let μ := S.measure;
  let E := Model 4;
  ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart;
    let U := ASDGeometry.uniformizingSource G ν C;
    let D := ASDAdjoint.OffAxisSource (G := G) ν C;
    let φ : D → P := ASDAdjoint.coverPoint ν C;
    let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s);
    let μc := (volume : Measure E).withDensity (fun z => ENNReal.ofReal (ρ z));
    let μd := Measure.comap (fun z : D => z.val) μc;
    let V : Set P := {q | q.val ∈ C.chart.target};
    ∀ (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F],
      (μc.restrict (D : Set E)) = μc.restrict U ∧
      ∃ A : Lp F 2 μ →L[ℝ] Lp F 2 (μc.restrict U),
        ‖A‖ ≤ 1 ∧
        (∀ f, ‖A f‖ = ENNReal.toReal (eLpNorm (fun q : P => f q) 2 (μ.restrict V))) ∧
        (∀ f, (fun z : D => A f z.val) =ᵐ[μd] fun z : D => f (φ z)) ∧
        ∀ f (B : Set P), (∀ᵐ q ∂(μ.restrict V), q ∉ B → f q = 0) →
          ∀ᵐ z ∂μd, φ z ∉ B → A f z.val = 0


open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
  (original_off_axis_source_isOpen)

/-- Restriction to the physical chart followed by the actual cover pullback
gives the full-axis readout with the same restricted norm and support. -/
theorem the_same_original_scalar_full_axis_lp_pullback_uses_its_actual_measure :
    ExpectedWholeB2318.{u,v} := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro μ E hG s C U D φ ρ μc μd V F _ _
  obtain ⟨hOff, _, hNull, _, _, hChartMeasure, _⟩ :=
    OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality.the_original_scalar_axis_tests_keep_their_actual_cover_self_duality
      S hG s
  let axis : Set E := {z | ASDGeometry.normalProjection z = 0}
  have hOffAxis : D = U \ axis := hOff
  have hAxisNull : μc axis = 0 := hNull
  have hφ : MeasurePreserving φ μd (μ.restrict V) := hChartMeasure
  have hRestrict : μc.restrict D = μc.restrict U := by
    apply Measure.restrict_congr_set
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hAxisNull] with z hz
    change (z ∈ D) = (z ∈ U)
    rw [hOffAxis]
    simp [hz]
  let i : D → E := Subtype.val
  have hD : MeasurableSet D := (original_off_axis_source_isOpen G ν C).measurableSet
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hD
  have hMap : Measure.map i μd = μc.restrict U :=
    (map_comap_subtype_coe hD μc).trans hRestrict
  have hCoverAE {p : E → Prop} :
      (∀ᵐ z ∂(μc.restrict U), p z) ↔ ∀ᵐ z ∂μd, p (i z) := by
    rw [← hMap]
    exact hi.ae_map_iff
  have hPhysicalAE {p : P → Prop} (hp : ∀ᵐ q ∂μ, p q) : ∀ᵐ z ∂μd, p (φ z) :=
    hφ.quasiMeasurePreserving.ae (ae_mono Measure.restrict_le_self hp)
  let pull (f : Lp F 2 μ) (z : E) : F :=
    if hz : z ∈ D then f (φ ⟨z, hz⟩) else 0
  have hPullValue (f : Lp F 2 μ) (z : D) : pull f (i z) = f (φ z) := by
    change (if hz : z.val ∈ D then f (φ ⟨z.val, hz⟩) else 0) = _
    rw [dite_eq_left z.property]
  have hPullComp (f : Lp F 2 μ) : pull f ∘ i = (fun q : P => f q) ∘ φ :=
    funext (hPullValue f)
  have hInput (f : Lp F 2 μ) : MemLp (fun q : P => f q) 2 (μ.restrict V) :=
    MemLp.mono_measure Measure.restrict_le_self (Lp.memLp f)
  have hMem (f : Lp F 2 μ) : MemLp (pull f) 2 (μc.restrict U) := by
    rw [← hMap]
    apply hi.memLp_map_measure_iff.mpr
    rw [hPullComp]
    exact (hInput f).comp_measurePreserving hφ
  have hSeminorm (f : Lp F 2 μ) :
      eLpNorm (pull f) 2 (μc.restrict U) = eLpNorm (fun q : P => f q) 2 (μ.restrict V) := by
    rw [← hMap, hi.eLpNorm_map_measure, hPullComp]
    exact eLpNorm_comp_measurePreserving (hInput f).aestronglyMeasurable hφ
  let W (f : Lp F 2 μ) : Lp F 2 (μc.restrict U) := (hMem f).toLp (pull f)
  have hRead (f : Lp F 2 μ) :
      (fun z : D => W f z.val) =ᵐ[μd] fun z : D => f (φ z) := by
    have hRepresentative : (fun z : E => W f z) =ᵐ[μc.restrict U] pull f :=
      (hMem f).coeFn_toLp
    filter_upwards [hCoverAE.mp hRepresentative] with z hz
    exact hz.trans (hPullValue f z)
  let L : Lp F 2 μ →ₗ[ℝ] Lp F 2 (μc.restrict U) :=
    { toFun := W
      map_add' := by
        intro f g
        change W (f + g) = W f + W g
        dsimp only [W]
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        apply hCoverAE.mpr
        filter_upwards [hPhysicalAE (Lp.coeFn_add f g)] with z hz
        change pull (f + g) (i z) = pull f (i z) + pull g (i z)
        simpa only [hPullValue, Pi.add_apply] using hz
      map_smul' := by
        intro c f
        change W (c • f) = c • W f
        dsimp only [W]
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        apply hCoverAE.mpr
        filter_upwards [hPhysicalAE (Lp.coeFn_smul c f)] with z hz
        change pull (c • f) (i z) = c • pull f (i z)
        simpa only [hPullValue, Pi.smul_apply] using hz }
  have hNorm (f : Lp F 2 μ) :
      ‖W f‖ = ENNReal.toReal (eLpNorm (fun q : P => f q) 2 (μ.restrict V)) :=
    (Lp.norm_toLp _ (hMem f)).trans (congrArg ENNReal.toReal (hSeminorm f))
  have hBound (f : Lp F 2 μ) : ‖L f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul, Lp.norm_def f]
    change ‖W f‖ ≤ _
    rw [hNorm]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
      (eLpNorm_mono_measure (fun q : P => f q) Measure.restrict_le_self)
  refine ⟨hRestrict, L.mkContinuous 1 hBound, L.mkContinuous_norm_le zero_le_one hBound,
    hNorm, hRead, ?_⟩
  intro f B hB
  filter_upwards [hRead f, hφ.quasiMeasurePreserving.ae hB] with z hz hSupport hOutside
  exact hz.trans (hSupport hOutside)

end KnotHolonomy.ProofExecution20261113.OriginalScalarFullAxisLpPullbackUsesItsActualMeasure
