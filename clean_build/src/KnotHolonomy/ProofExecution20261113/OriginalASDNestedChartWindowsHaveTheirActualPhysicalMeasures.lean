import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientHasOneCountableOrbifoldPartition
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualRegularNormalizedCores
import KnotHolonomy.ProofExecution20261113.OriginalASDMaximalWeakGaugeGivesItsActualAxisNormalizedCores
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalChartJetsControlTheirActualPhysicalPositiveNorm

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNestedChartWindowsHaveTheirActualPhysicalMeasures
universe u

private def expectedType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  letI : MeasurableSpace M := borel M;
  letI := Classical.propDecidable;
  let Z := Model 4;
  let P := Completion.Ambient disk;
  let g := S.metricData.metric;
  let μ := S.measure;
  let val := (Subtype.val : M → P);
  let B := fun r : ℝ => Metric.ball (0 : Z) r;
  let K := fun r : ℝ => Metric.closedBall (0 : Z) r;
  let Window := fun (D D₀ : Set Z) (base : Z → P) (q : Z → M) (d0 : Z → ℝ) (R r : ℝ) =>
    IsOpen D ∧ IsOpen D₀ ∧ D₀ ⊆ D ∧ ContinuousOn base D ∧ ContinuousOn q D₀ ∧
    (∀ z ∈ D₀, val (q z) = base z) ∧
    0 < r ∧ r < 2*r ∧ 2*r < 3*r ∧ 3*r < 4*r ∧ 4*r < R ∧
    K (4*r) ⊆ D ∧
    ∃ ρ : Z → ℝ,
      Measurable ρ ∧ ContDiffOn ℝ ∞ ρ D ∧ (∀ z ∈ D, 0 < ρ z ∧ ρ z = d0 z) ∧
      let νρ := (volume : Measure Z).withDensity (fun z => ENNReal.ofReal (ρ z));
      ∀ t : ℝ, 0 < t → t ≤ 4*r →
        let W := base '' B t;
        let Ω := val ⁻¹' W;
        let phys := νρ.restrict (B t);
        IsOpen W ∧ IsOpen Ω ∧ IsCompact (base '' K t) ∧
        (∀ z ∈ D, base z ∈ W ↔ z ∈ B t) ∧
        (∀ z ∈ D, base z ∈ base '' K t ↔ z ∈ K t) ∧
        phys = ((volume : Measure Z).restrict (B t)).withDensity (fun z => ENNReal.ofReal (d0 z)) ∧
        phys Set.univ < (⊤ : ℝ≥0∞) ∧ AEMeasurable q phys ∧
        (∀ᵐ z ∂phys, z ∈ D₀ ∧ z ∈ B t) ∧
        Measure.map q phys = μ.restrict Ω;
  0 < ν → S.GeometryConditions →
  (∀ (a : M) (R r : ℝ),
    let c := extChartAt (𝓡 4) a;
    let coord := fun z : Z => c a + z;
    let D := coord ⁻¹' CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) a;
    let q := fun z : Z => c.symm (coord z);
    let d0 := fun z : Z => PhysicalChartL2Comparison.chartDensity G g a (coord z);
    0 < R → R < Real.pi → K R ⊆ D → 0 < r → r < R/5 →
      Window D D (val ∘ q) q d0 R r) ∧
  ∀ (s : Completion.Surface disk) (R r : ℝ),
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let c := C.chart.chart.symm (Completion.surfaceMap disk s);
    let coord := fun z : Z => c + z;
    let D := coord ⁻¹' U;
    let D₀ := coord ⁻¹' U₀;
    let Φ := ASDGeometry.uniformizingMap G ν C.chart;
    let d0 := fun z : Z =>
      OriginalASDDataToCoulombQuotient.originalConeVolumeDensity ν (S.metricData.surfaceMetrics s) (c+z);
    0 < R → R < Real.pi → K R ⊆ D → 0 < r → r < R/5 →
    ∃ (q₀ : M), q₀.val ∈ (Φ ∘ coord) '' B r ∧
      (∀ k : ℤ, ASDAdjoint.deckCoordinates ν k c = c) ∧
      (volume : Measure Z) (D \ D₀) = 0 ∧
      let q := fun z : Z =>
        if h : c + z ∈ U₀ then ASDAdjoint.coverPoint ν C.chart ⟨c+z,h⟩ else q₀;
      Window D D₀ (Φ ∘ coord) q d0 R r

open OriginalASDDataToCoulombQuotient

private theorem measurable_indicator_of_continuousOn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [Zero Y] {D : Set X} (hD : IsOpen D) {f : X → Y} (hf : ContinuousOn f D) :
    Measurable (D.indicator f) := by
  classical
  intro s hs
  have h1 : MeasurableSet (D ∩ f ⁻¹' s) := by
    have hpre : MeasurableSet {x : D | f x.val ∈ s} := hs.preimage hf.domRestrict.measurable
    have hset : D ∩ f ⁻¹' s = Subtype.val '' {x : D | f x.val ∈ s} := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.property, hx⟩
    rw [hset]
    exact hD.measurableSet.subtype_image hpre
  have heq : (D.indicator f) ⁻¹' s =
      (D ∩ f ⁻¹' s) ∪ (Dᶜ ∩ if (0 : Y) ∈ s then Set.univ else ∅) := by
    ext x
    by_cases hx : x ∈ D
    · simp [hx]
    · by_cases h0 : (0 : Y) ∈ s <;> simp [hx, h0]
  rw [heq]
  refine h1.union (hD.measurableSet.compl.inter ?_)
  split_ifs
  · exact MeasurableSet.univ
  · exact MeasurableSet.empty

private theorem restricted_withDensity_finite_of_continuousOn_closedBall
    {t : ℝ} (ht : 0 < t) {f : Model 4 → ℝ}
    (hf : ContinuousOn f (Metric.closedBall (0 : Model 4) t)) :
    (((volume : Measure (Model 4)).restrict (Metric.ball (0 : Model 4) t)).withDensity
      (fun z => ENNReal.ofReal (f z))) Set.univ < (⊤ : ℝ≥0∞) := by
  obtain ⟨x₀, _, hmax⟩ := (isCompact_closedBall (0 : Model 4) t).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self ht.le⟩ hf
  have hM : ∀ z ∈ Metric.ball (0 : Model 4) t, ENNReal.ofReal (f z) ≤ ENNReal.ofReal (f x₀) :=
    fun z hz => ENNReal.ofReal_le_ofReal (hmax (Metric.ball_subset_closedBall hz))
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    (∫⁻ z in Metric.ball (0 : Model 4) t, ENNReal.ofReal (f z))
      ≤ ∫⁻ _z in Metric.ball (0 : Model 4) t, ENNReal.ofReal (f x₀) :=
        setLIntegral_mono' Metric.isOpen_ball.measurableSet hM
    _ = ENNReal.ofReal (f x₀) * volume (Metric.ball (0 : Model 4) t) := by
        rw [setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((measure_mono Metric.ball_subset_closedBall).trans_lt
          (isCompact_closedBall (0 : Model 4) t).measure_lt_top)

private theorem original_cone_volume_density_contDiff
    (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2)) :
    ContDiff ℝ ∞ (originalConeVolumeDensity ν b) := by
  have hdet : ContDiff ℝ ∞ (fun x : Model 2 => (originalSurfaceMetricGram b x).det) := by
    have h00 := original_surface_metric_gram_entry_smooth b 0 0
    have h11 := original_surface_metric_gram_entry_smooth b 1 1
    have h01 := original_surface_metric_gram_entry_smooth b 0 1
    have h10 := original_surface_metric_gram_entry_smooth b 1 0
    have heq : (fun x : Model 2 => (originalSurfaceMetricGram b x).det) =
        fun x => originalSurfaceMetricGram b x 0 0 * originalSurfaceMetricGram b x 1 1 -
          originalSurfaceMetricGram b x 0 1 * originalSurfaceMetricGram b x 1 0 := by
      funext x
      exact Matrix.det_fin_two _
    rw [heq]
    exact (h00.mul h11).sub (h01.mul h10)
  have hsqrt : ContDiff ℝ ∞ (fun x : Model 2 => Real.sqrt (originalSurfaceMetricGram b x).det) :=
    hdet.sqrt fun x => (original_surface_metric_gram_posDef b x).det_pos.ne'
  exact contDiff_const.mul (hsqrt.comp original_base_coordinates_contDiff)

private theorem exists_shifted_coord_two_ne_zero (c : Model 4) {r : ℝ} (hr : 0 < r) :
    ∃ z : Model 4, z ∈ Metric.ball (0 : Model 4) r ∧ (c + z) 2 ≠ 0 := by
  let e₂ : Model 4 := EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
  have he₂norm : ‖e₂‖ = 1 := by
    simp [e₂]
  have he₂val : e₂ 2 = 1 := by
    simp [e₂]
  let z₁ : Model 4 := (r / 2 : ℝ) • e₂
  let z₂ : Model 4 := (-(r / 2) : ℝ) • e₂
  have hz₁B : z₁ ∈ Metric.ball (0 : Model 4) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, he₂norm, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hz₂B : z₂ ∈ Metric.ball (0 : Model 4) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, he₂norm, mul_one,
      norm_neg, Real.norm_of_nonneg (by linarith)]
    linarith
  by_cases h1 : (c + z₁) 2 ≠ 0
  · exact ⟨z₁, hz₁B, h1⟩
  · refine ⟨z₂, hz₂B, ?_⟩
    push Not at h1
    intro h2
    have hv1 : c 2 + r / 2 = 0 := by
      simpa only [PiLp.add_apply, z₁, PiLp.smul_apply, smul_eq_mul, he₂val, mul_one] using h1
    have hv2 : c 2 + -(r / 2) = 0 := by
      simpa only [PiLp.add_apply, z₂, PiLp.smul_apply, smul_eq_mul, he₂val, mul_one] using h2
    linarith

set_option linter.style.haveILetI false in
set_option maxHeartbeats 2400000 in
theorem the_same_original_ordinary_and_axis_windows_have_their_nested_physical_measures :
    expectedType.{u} := by
  classical
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI := Classical.propDecidable
  intro Z P g μ val B Kc Window hν hGeom
  have hAGY93 :=
    OriginalASDLocalChartJetsControlTheirActualPhysicalPositiveNorm.the_same_regular_and_axis_jet_slots_control_the_original_physical_norm
      S hν hGeom
  have hvalOpen : Topology.IsOpenEmbedding val := G.complementOpen.isOpen.isOpenEmbedding_subtypeVal
  constructor
  · intro a R r c coord D q d0 hR hRpi hKR hr hr5
    have hCoordCont : Continuous coord := continuous_const.add continuous_id
    have hCoordSmooth : ContDiff ℝ ∞ coord := contDiff_const.add contDiff_id
    have hDomOpen : IsOpen (CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) a) :=
      (continuousOn_extChartAt_symm a).isOpen_inter_preimage
        (isOpen_extChartAt_target a) (trivializationAt X Y a).open_baseSet
    have hDopen : IsOpen D := hDomOpen.preimage hCoordCont
    have hContQ : ContinuousOn q D :=
      (continuousOn_extChartAt_symm a).comp hCoordCont.continuousOn (fun _ hz => hz.1)
    have hContBase : ContinuousOn (val ∘ q) D := continuous_subtype_val.comp_continuousOn hContQ
    have hK4D : Kc (4 * r) ⊆ D :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans hKR
    have hInjBase : Set.InjOn (val ∘ q) D := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have hqEq : q z₁ = q z₂ := Subtype.val_injective hEq
      have hcEq : coord z₁ = coord z₂ := by
        calc
          coord z₁ = c (q z₁) := (c.right_inv hz₁.1).symm
          _ = c (q z₂) := congrArg c hqEq
          _ = coord z₂ := c.right_inv hz₂.1
      exact add_left_cancel hcEq
    have hd0Smooth : ContDiffOn ℝ ∞ d0 D := by
      have hd : ContDiffOn ℝ ∞ (PhysicalChartL2Comparison.chartDensity G g a) c.target := by
        rw [PhysicalChartL2Comparison.chartDensity_full_value]
        exact AdjointCoordinateDensity.density_contDiffOn g a
      exact hd.comp hCoordSmooth.contDiffOn (fun _ hz => hz.1)
    let ρ : Z → ℝ := D.indicator d0
    have hρMeas : Measurable ρ := measurable_indicator_of_continuousOn hDopen hd0Smooth.continuousOn
    have hρEqD : ∀ z ∈ D, ρ z = d0 z := fun z hz => Set.indicator_of_mem hz d0
    have hρSmooth : ContDiffOn ℝ ∞ ρ D := hd0Smooth.congr hρEqD
    have hρProps : ∀ z ∈ D, 0 < ρ z ∧ ρ z = d0 z := by
      intro z hz
      refine ⟨?_, hρEqD z hz⟩
      rw [hρEqD z hz]
      change 0 < PhysicalChartL2Comparison.chartDensity G g a (coord z)
      rw [PhysicalChartL2Comparison.chartDensity_full_value]
      exact AdjointCoordinateDensity.density_pos g a (coord z) hz.1
    refine ⟨hDopen, hDopen, Subset.rfl, hContBase, hContQ, fun _ _ => rfl,
      hr, by linarith, by linarith, by linarith, by linarith, hK4D,
      ρ, hρMeas, hρSmooth, hρProps, ?_⟩
    intro νρ t ht ht4 W Ω phys
    have hKtD : Kc t ⊆ D := (Metric.closedBall_subset_closedBall ht4).trans hK4D
    have hBtD : B t ⊆ D := Metric.ball_subset_closedBall.trans hKtD
    have hReg93 := hAGY93.1 a t ht hKtD
    have hqBopen : IsOpen (q '' B t) := hReg93.1
    have hWopen : IsOpen W := by
      have hWimg : W = val '' (q '' B t) := Set.image_comp val q (B t)
      rw [hWimg]
      exact hvalOpen.isOpenMap _ hqBopen
    have hΩopen : IsOpen Ω := hWopen.preimage continuous_subtype_val
    have hΩeq : Ω = q '' B t := by
      change val ⁻¹' ((val ∘ q) '' B t) = q '' B t
      rw [Set.image_comp, Set.preimage_image_eq _ Subtype.val_injective]
    have hCompact : IsCompact ((val ∘ q) '' Kc t) :=
      (isCompact_closedBall 0 t).image_of_continuousOn (hContBase.mono hKtD)
    have hSatB : ∀ z ∈ D, (val ∘ q) z ∈ W ↔ z ∈ B t := by
      intro z hz
      constructor
      · rintro ⟨w, hw, hEq⟩
        exact (hInjBase (hBtD hw) hz hEq) ▸ hw
      · exact fun hzB => ⟨z, hzB, rfl⟩
    have hSatK : ∀ z ∈ D, (val ∘ q) z ∈ (val ∘ q) '' Kc t ↔ z ∈ Kc t := by
      intro z hz
      constructor
      · rintro ⟨w, hw, hEq⟩
        exact (hInjBase (hKtD hw) hz hEq) ▸ hw
      · exact fun hzK => ⟨z, hzK, rfl⟩
    have hphysEq : phys =
        ((volume : Measure Z).restrict (B t)).withDensity (fun z => ENNReal.ofReal (d0 z)) := by
      change ((volume : Measure Z).withDensity (fun z => ENNReal.ofReal (ρ z))).restrict (B t) = _
      rw [MeasureTheory.restrict_withDensity Metric.isOpen_ball.measurableSet]
      apply MeasureTheory.withDensity_congr_ae
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
      exact congrArg ENNReal.ofReal (hρEqD z (hBtD hz))
    have hFin : phys Set.univ < (⊤ : ℝ≥0∞) := by
      rw [hphysEq]
      exact restricted_withDensity_finite_of_continuousOn_closedBall ht
        (hd0Smooth.continuousOn.mono hKtD)
    have hMeasQ : AEMeasurable q phys := by
      rw [hphysEq]
      exact hReg93.2.1
    have hAE : ∀ᵐ z ∂phys, z ∈ D ∧ z ∈ B t := by
      rw [hphysEq]
      filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
        (ae_restrict_mem Metric.isOpen_ball.measurableSet)] with z hz
      exact ⟨hBtD hz, hz⟩
    have hMap : Measure.map q phys = μ.restrict Ω := by
      rw [hphysEq, hΩeq]
      exact hReg93.2.2.1
    exact ⟨hWopen, hΩopen, hCompact, hSatB, hSatK, hphysEq, hFin, hMeasQ, hAE, hMap⟩
  · intro s R r C U U₀ c coord D D₀ Φ d0 hR hRpi hKR hr hr5
    have hCoordCont : Continuous coord := continuous_const.add continuous_id
    have hCoordSmooth : ContDiff ℝ ∞ coord := contDiff_const.add contDiff_id
    have hUniformizer :=
      OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient.the_actual_radius_preserving_normal_uniformizer_is_the_same_open_integer_deck_quotient
        ν hν
    have hFCont : Continuous (ASDGeometry.normalUniformizingCoordinates ν) := hUniformizer.1
    have hFOpen : IsOpenMap (ASDGeometry.normalUniformizingCoordinates ν) := hUniformizer.2.2.1
    have hFOrbit : ∀ z y : Z,
        ASDGeometry.normalUniformizingCoordinates ν y = ASDGeometry.normalUniformizingCoordinates ν z ↔
          ∃ j : ℤ, y = ASDAdjoint.deckCoordinates ν j z := hUniformizer.2.2.2.1
    have hDeckInfo :=
      OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck
        S s
    obtain ⟨Γ, _, _, hj, hΓ, _⟩ := hDeckInfo.2.2.2
    have hFixed (k : ℤ) : ASDAdjoint.deckCoordinates ν k c = c := by
      obtain ⟨γ, hγ, _⟩ := hj k
      exact (hγ c).symm.trans (hΓ γ).1
    have hDeckDist (k : ℤ) (y : Z) : dist (ASDAdjoint.deckCoordinates ν k y) c = dist y c := by
      obtain ⟨γ, hγ, _⟩ := hj k
      calc
        dist (ASDAdjoint.deckCoordinates ν k y) c = dist (γ.val.1 y) (γ.val.1 c) :=
          congrArg₂ dist (hγ y).symm (hΓ γ).1.symm
        _ = dist y c := γ.val.1.isometry.dist_eq y c
    have hDistFiber (y₁ y₂ : Z) (h1 : y₁ ∈ U) (h2 : y₂ ∈ U) (hEq : Φ y₁ = Φ y₂) :
        dist y₁ c = dist y₂ c := by
      have hFeq : ASDGeometry.normalUniformizingCoordinates ν y₁ =
          ASDGeometry.normalUniformizingCoordinates ν y₂ :=
        C.chart.chart.injOn h1 h2 hEq
      obtain ⟨k, hk⟩ := (hFOrbit y₂ y₁).mp hFeq
      rw [hk, hDeckDist]
    have hDist (z : Z) : dist (coord z) c = dist z 0 := by
      simp [coord]
    have hMemBall (t : ℝ) (z : Z) : coord z ∈ Metric.ball c t ↔ z ∈ B t := by
      simp only [Metric.mem_ball, B, hDist]
    have hMemClosed (t : ℝ) (z : Z) : coord z ∈ Metric.closedBall c t ↔ z ∈ Kc t := by
      simp only [Metric.mem_closedBall, Kc, hDist]
    have hImgBall (t : ℝ) : coord '' B t = Metric.ball c t := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact (hMemBall t z).mpr hz
      · intro hy
        refine ⟨y - c, ?_, by simp [coord]⟩
        rw [← hMemBall]
        simpa only [coord, add_sub_cancel] using hy
    have hDopen : IsOpen D := (ASDGeometry.uniformizingSource_isOpen G ν C.chart).preimage hCoordCont
    have hD₀open : IsOpen D₀ := (original_off_axis_source_isOpen G ν C.chart).preimage hCoordCont
    have hD₀D : D₀ ⊆ D := fun _ hz => hz.1
    have hNull : (volume : Measure Z) (D \ D₀) = 0 := by
      have hMP := measurePreserving_add_left (volume : Measure Z) c
      have hAxisClosed : IsClosed {y : Z | ASDGeometry.normalProjection y = 0} :=
        isClosed_eq ASDGeometry.normalProjection.continuous continuous_const
      have hAxisZero : (volume : Measure Z) (coord ⁻¹' {y : Z | ASDGeometry.normalProjection y = 0}) = 0 := by
        rw [hMP.measure_preimage hAxisClosed.measurableSet.nullMeasurableSet]
        exact original_normal_axis_volume_zero
      refine measure_mono_null ?_ hAxisZero
      intro z hz
      change ASDGeometry.normalProjection (coord z) = 0
      by_contra hne
      apply hz.2
      change coord z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
      rw [original_off_axis_source_eq ν C.chart]
      exact ⟨hz.1, hne⟩
    obtain ⟨z₀, hz₀B, hz₀ne⟩ := exists_shifted_coord_two_ne_zero c hr
    have hz₀U : c + z₀ ∈ U := by
      have hz₀K : z₀ ∈ Kc R :=
        Metric.ball_subset_closedBall ((Metric.ball_subset_ball (by linarith)) hz₀B)
      exact hKR hz₀K
    have hz₀U₀ : c + z₀ ∈ U₀ := by
      change c + z₀ ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
      rw [original_off_axis_source_eq ν C.chart]
      refine ⟨hz₀U, fun h0 => hz₀ne ((original_normal_projection_zero_iff (c + z₀)).mp h0).1⟩
    let q₀ : M := ASDAdjoint.coverPoint ν C.chart ⟨c + z₀, hz₀U₀⟩
    have hq₀Mem : q₀.val ∈ (Φ ∘ coord) '' B r := ⟨z₀, hz₀B, rfl⟩
    refine ⟨q₀, hq₀Mem, hFixed, hNull, ?_⟩
    intro q
    have hContBase : ContinuousOn (Φ ∘ coord) D :=
      C.chart.chart.continuousOn.comp (hFCont.comp hCoordCont).continuousOn (fun _ hz => hz)
    have hContQ : ContinuousOn q D₀ := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      apply continuous_induced_rng.mpr
      change Continuous (fun z : D₀ => (q z.val).val)
      have hVal : (fun z : D₀ => (q z.val).val) = fun z : D₀ => (Φ ∘ coord) z.val := by
        funext z
        have hzU₀ : c + z.val ∈ U₀ := z.property
        change (if h : c + z.val ∈ U₀ then ASDAdjoint.coverPoint ν C.chart ⟨c + z.val, h⟩ else q₀).val = _
        rw [dite_eq_left hzU₀]
        rfl
      rw [hVal]
      exact continuousOn_iff_continuous_domRestrict.mp (hContBase.mono hD₀D)
    have hValQ : ∀ z ∈ D₀, val (q z) = (Φ ∘ coord) z := by
      intro z hz
      have hzU₀ : c + z ∈ U₀ := hz
      change (if h : c + z ∈ U₀ then ASDAdjoint.coverPoint ν C.chart ⟨c + z, h⟩ else q₀).val = _
      rw [dite_eq_left hzU₀]
      rfl
    have hK4D : Kc (4 * r) ⊆ D :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans hKR
    have hd0Smooth : ContDiff ℝ ∞ d0 :=
      (original_cone_volume_density_contDiff ν (S.metricData.surfaceMetrics s)).comp hCoordSmooth
    have hd0Meas : Measurable d0 :=
      ((original_cone_volume_density_continuous ν (S.metricData.surfaceMetrics s)).comp hCoordCont).measurable
    have hd0Pos : ∀ z ∈ D, 0 < d0 z ∧ d0 z = d0 z := fun z _ =>
      ⟨original_cone_volume_density_pos hν (S.metricData.surfaceMetrics s) (c + z), rfl⟩
    refine ⟨hDopen, hD₀open, hD₀D, hContBase, hContQ, hValQ,
      hr, by linarith, by linarith, by linarith, by linarith, hK4D,
      d0, hd0Meas, hd0Smooth.contDiffOn, hd0Pos, ?_⟩
    intro νρ t ht ht4 W Ω phys
    have hKtD : Kc t ⊆ D := (Metric.closedBall_subset_closedBall ht4).trans hK4D
    have hBtD : B t ⊆ D := Metric.ball_subset_closedBall.trans hKtD
    have hBallCU : Metric.closedBall c t ⊆ U := by
      intro y hy
      have hz : y - c ∈ Kc t := by
        rw [← hMemClosed]
        simpa only [coord, add_sub_cancel] using hy
      have hzU : c + (y - c) ∈ U := hKtD hz
      simpa only [add_sub_cancel] using hzU
    have hBallOU : Metric.ball c t ⊆ U := Metric.ball_subset_closedBall.trans hBallCU
    have hWimg : W = Φ '' Metric.ball c t := by
      change (Φ ∘ coord) '' B t = _
      rw [Set.image_comp, hImgBall t]
    have hWopen : IsOpen W := by
      rw [hWimg]
      change IsOpen ((C.chart.chart ∘ ASDGeometry.normalUniformizingCoordinates ν) '' Metric.ball c t)
      rw [Set.image_comp]
      exact C.chart.chart.isOpen_image_of_subset_source (hFOpen _ Metric.isOpen_ball) (by
        rintro _ ⟨y, hy, rfl⟩
        exact hBallOU hy)
    have hΩopen : IsOpen Ω := hWopen.preimage continuous_subtype_val
    have hCompact : IsCompact ((Φ ∘ coord) '' Kc t) :=
      (isCompact_closedBall 0 t).image_of_continuousOn (hContBase.mono hKtD)
    have hWsatU : ∀ y ∈ U, Φ y ∈ W ↔ y ∈ Metric.ball c t := by
      intro y hy
      rw [hWimg]
      constructor
      · rintro ⟨w, hw, hEq⟩
        exact Metric.mem_ball.mpr ((hDistFiber y w hy (hBallOU hw) hEq.symm).trans_lt
          (Metric.mem_ball.mp hw))
      · exact fun hyB => ⟨y, hyB, rfl⟩
    have hSatB : ∀ z ∈ D, (Φ ∘ coord) z ∈ W ↔ z ∈ B t := by
      intro z hz
      exact (hWsatU (coord z) hz).trans (hMemBall t z)
    have hSatK : ∀ z ∈ D, (Φ ∘ coord) z ∈ (Φ ∘ coord) '' Kc t ↔ z ∈ Kc t := by
      intro z hz
      constructor
      · rintro ⟨w, hw, hEq⟩
        have hdistEq := hDistFiber (coord z) (coord w) hz (hKtD hw) hEq.symm
        rw [hDist, hDist] at hdistEq
        exact Metric.mem_closedBall.mpr (hdistEq.trans_le (Metric.mem_closedBall.mp hw))
      · exact fun hzK => ⟨z, hzK, rfl⟩
    have hphysEq : phys =
        ((volume : Measure Z).restrict (B t)).withDensity (fun z => ENNReal.ofReal (d0 z)) :=
      MeasureTheory.restrict_withDensity Metric.isOpen_ball.measurableSet _
    have hFin : phys Set.univ < (⊤ : ℝ≥0∞) := by
      rw [hphysEq]
      exact restricted_withDensity_finite_of_continuousOn_closedBall ht
        hd0Smooth.continuous.continuousOn
    have hAx93 := hAGY93.2 s q₀ t ht hBallCU W hWopen hWimg hWsatU
    have hMeasQ : AEMeasurable q phys := by
      rw [hphysEq]
      exact hAx93.2.1
    have hAE : ∀ᵐ z ∂phys, z ∈ D₀ ∧ z ∈ B t := by
      have hNotDiff : ∀ᵐ z : Z ∂volume, z ∉ D \ D₀ := measure_eq_zero_iff_ae_notMem.mp hNull
      rw [hphysEq]
      filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
        (ae_restrict_mem Metric.isOpen_ball.measurableSet),
        (withDensity_absolutelyContinuous _ _).ae_le
          (ae_restrict_of_ae hNotDiff)] with z hzB hzNotDiff
      refine ⟨?_, hzB⟩
      by_contra hnot
      exact hzNotDiff ⟨hBtD hzB, hnot⟩
    have hMap : Measure.map q phys = μ.restrict Ω := by
      rw [hphysEq]
      exact hAx93.2.2.1
    exact ⟨hWopen, hΩopen, hCompact, hSatB, hSatK, hphysEq, hFin, hMeasQ, hAE, hMap⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDNestedChartWindowsHaveTheirActualPhysicalMeasures
