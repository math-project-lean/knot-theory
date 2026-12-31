import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.EndGaugeClosureSequences
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactAnchorScalarCoulomb
import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
import KnotHolonomy.ProofExecution20261113.OriginalSobolevGaugeActionAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Topology.Constructions
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalSobolev
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverTensorJets

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

universe u v

section OriginalPartialChartMeasurableImage
universe w w'
variable {X : Type w} {Y : Type w'} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

theorem original_partial_equiv_measurable_image
    (e : PartialEquiv X Y) (htarget : IsOpen e.target)
    (hinv : ContinuousOn e.symm e.target)
    (s : Set X) (hs : MeasurableSet s) (hsub : s ⊆ e.source) :
    MeasurableSet (e '' s) := by
  have hm : Measurable (fun y : e.target => e.symm y.val) := hinv.domRestrict.measurable
  have hpre : MeasurableSet {y : e.target | e.symm y.val ∈ s} := hs.preimage hm
  have he : e '' s = Subtype.val '' {y : e.target | e.symm y.val ∈ s} := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨e x,e.map_source (hsub hx)⟩,?_,rfl⟩
      change e.symm (e x) ∈ s
      rw [e.left_inv (hsub hx)]
      exact hx
    · rintro ⟨z,hz,rfl⟩
      exact ⟨e.symm z.val,hz,e.right_inv z.property⟩
  rw [he]
  exact htarget.measurableSet.subtype_image hpre

#print axioms original_partial_equiv_measurable_image
end OriginalPartialChartMeasurableImage

section OriginalSmoothModelMapMetricDensity
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]

def originalModelMapMetricGram (g : SmoothMetric (n := 4) M) (f : Model 4 → M) (z : Model 4) :
    Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  g.tensor (f z)
    (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm
      (EuclideanSpace.basisFun (Fin 4) ℝ i)))
    (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm
      (EuclideanSpace.basisFun (Fin 4) ℝ j)))

set_option maxHeartbeats 600000 in
theorem original_bilinear_gram_of_frame_change {V : Type v} [TopologicalSpace V]
    [AddCommGroup V] [Module ℝ V] (T : V →L[ℝ] V →L[ℝ] ℝ)
    (ea eb : Fin 4 → V) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hframe : ∀ i, eb i = ∑ k, A k i • ea k) :
    Matrix.of (fun i j => T (eb i) (eb j)) =
      A.transpose * Matrix.of (fun i j => T (ea i) (ea j)) * A := by
  classical
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply]
  simp only [hframe,map_sum,map_smul,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

set_option maxHeartbeats 900000 in
theorem original_model_map_derivative_through_preferred_chart
    (f : Model 4 → M) (U : Set (Model 4)) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ f U)
    (a : M) (ha : ∀ z ∈ U, f z ∈ (extChartAt (𝓡 4) a).source)
    (z : Model 4) (hz : z ∈ U) (v : TangentSpace 𝓘(ℝ,Model 4) z) :
    mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f z v =
      mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm ((extChartAt (𝓡 4) a) (f z))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) ((extChartAt (𝓡 4) a) (f z))).symm
          (fderiv ℝ ((extChartAt (𝓡 4) a) ∘ f) z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z) v))) := by
  let τ : Model 4 → Model 4 := (extChartAt (𝓡 4) a) ∘ f
  have hs : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ (extChartAt (𝓡 4) a)
      (extChartAt (𝓡 4) a).source := by
    simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := 𝓡 4) (x := a))
  have ht : ContDiffOn ℝ ∞ τ U := (hs.comp hf ha).contDiffOn
  have he : (extChartAt (𝓡 4) a).symm ∘ τ =ᶠ[𝓝 z] f := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (extChartAt (𝓡 4) a).left_inv (ha w hw)
  have htarget : τ z ∈ (extChartAt (𝓡 4) a).target :=
    (extChartAt (𝓡 4) a).map_source (ha z hz)
  have hd1 : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm (τ z) :=
    (mdifferentiableOn_extChartAt_symm (I := 𝓡 4) (x := a) _ htarget).mdifferentiableAt
      ((isOpen_extChartAt_target a).mem_nhds htarget)
  have hd2 : MDifferentiableAt 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4) τ z :=
    ((ht.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)).mdifferentiableAt
  have heq := he.mfderiv_eq (I := 𝓘(ℝ,Model 4)) (I' := 𝓡 4)
  rw [mfderiv_comp z hd1 hd2] at heq
  have hv := congrArg (fun L => L v) heq
  simp only [ContinuousLinearMap.comp_apply,mfderiv_eq_fderiv] at hv
  simpa [τ,tangentSpaceCast,NormedSpace.fromTangentSpace,tangentSpaceCastModel] using hv.symm

set_option maxHeartbeats 1200000 in
theorem original_model_map_metric_gram_transition
    (g : SmoothMetric (n := 4) M) (f : Model 4 → M) (U : Set (Model 4)) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ f U)
    (a : M) (ha : ∀ z ∈ U, f z ∈ (extChartAt (𝓡 4) a).source)
    (z : Model 4) (hz : z ∈ U) :
    let τ := (extChartAt (𝓡 4) a) ∘ f
    let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let A := LinearMap.toMatrix B B (fderiv ℝ τ z).toLinearMap
    originalModelMapMetricGram g f z = A.transpose * CovariantSobolev.chartMetric g a (τ z) * A := by
  let τ := (extChartAt (𝓡 4) a) ∘ f
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let A := LinearMap.toMatrix B B (fderiv ℝ τ z).toLinearMap
  let L := mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm (τ z)
  let c := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (τ z)).symm
  have hframe (i : Fin 4) :
      mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (B i)) =
        ∑ k, A k i • chartFrame a (τ z) k := by
    have hrep := B.sum_repr (fderiv ℝ τ z (B i))
    have hv := congrArg (fun w : Model 4 => L (c w)) hrep
    simp only [map_sum,map_smul] at hv
    have h := original_model_map_derivative_through_preferred_chart f U hU hf a ha z hz
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (B i))
    simpa [chartFrame,τ,B,A,L,c,LinearMap.toMatrix_apply] using h.trans hv.symm
  have hq : (extChartAt (𝓡 4) a).symm (τ z) = f z :=
    (extChartAt (𝓡 4) a).left_inv (ha z hz)
  have hg := original_bilinear_gram_of_frame_change (g.tensor (f z))
    (fun i => chartFrame a (τ z) i)
    (fun i => mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (B i))) A hframe
  have hpref : CovariantSobolev.chartMetric g a (τ z) =
      Matrix.of (fun i j => g.tensor (f z) (chartFrame a (τ z) i) (chartFrame a (τ z) j)) := by
    apply Matrix.ext
    intro i j
    change g.tensor ((extChartAt (𝓡 4) a).symm (τ z)) _ _ = _
    rw [hq]
    rfl
  change originalModelMapMetricGram g f z = A.transpose * CovariantSobolev.chartMetric g a (τ z) * A
  rw [hpref]
  exact hg

theorem original_gram_sqrt_covariance (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    Real.sqrt ((A.transpose * B * A).det) = |A.det| * Real.sqrt B.det := by
  have hd : (A.transpose * B * A).det = A.det^2 * B.det := by
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    ring
  rw [hd,Real.sqrt_mul (sq_nonneg A.det),Real.sqrt_sq_eq_abs]

theorem original_model_map_metric_density_transition
    (g : SmoothMetric (n := 4) M) (f : Model 4 → M) (U : Set (Model 4)) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ f U)
    (a : M) (ha : ∀ z ∈ U, f z ∈ (extChartAt (𝓡 4) a).source)
    (z : Model 4) (hz : z ∈ U) :
    Real.sqrt (originalModelMapMetricGram g f z).det =
      |(fderiv ℝ ((extChartAt (𝓡 4) a) ∘ f) z).det| *
        Real.sqrt (CovariantSobolev.chartMetric g a ((extChartAt (𝓡 4) a) (f z))).det := by
  rw [original_model_map_metric_gram_transition g f U hU hf a ha z hz,original_gram_sqrt_covariance]
  simp only [LinearMap.det_toMatrix]
  rfl

#print axioms original_model_map_metric_density_transition
run_cmd Lean.logInfo "AGY30:ACTUAL_ARBITRARY_SMOOTH_MODEL_MAP_PULLBACK_METRIC_GRAM_AND_SQRT_DENSITY_TRANSFORM_BY_LITERAL_PREFERRED_CHART_JACOBIAN_NOT_MEASURE_IDENTIFICATION_OR_GLOBAL_L2_NOT_PASS"
end OriginalSmoothModelMapMetricDensity

section OriginalSmoothChartMetricVolumePiece

set_option maxHeartbeats 1200000 in
theorem original_metric_volume_preferred_chart_image
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
    ∀ (a : ASDGeometry.Complement G) (A : Set (ASDGeometry.Complement G)),
      MeasurableSet A → A ⊆ (extChartAt (𝓡 4) a).source →
      μ A = ∫⁻ z in (extChartAt (𝓡 4) a) '' A,
        ENNReal.ofReal (Real.sqrt (ASDGeometry.chartMetricGram G g a z).det) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g μ hμ a A hA hsub
  let e := extChartAt (𝓡 4) a
  have hsource : MeasurableSet e.source := (isOpen_extChartAt_source a).measurableSet
  have himage : MeasurableSet (e '' A) := original_partial_equiv_measurable_image e
    (isOpen_extChartAt_target a) (continuousOn_extChartAt_symm a) A hA hsub
  have htarget : e '' A ⊆ e.target := by
    rintro y ⟨x,hx,rfl⟩
    exact e.map_source (hsub hx)
  have he := MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ
  have hae : e ⁻¹' (e '' A) =ᵐ[μ.restrict e.source] A := by
    filter_upwards [ae_restrict_mem hsource] with x hx
    apply propext
    constructor
    · rintro ⟨y,hy,hxy⟩
      have heq : y=x := e.injOn (hsub hy) hx hxy
      exact heq ▸ hy
    · intro hxa
      exact Set.mem_image_of_mem e hxa
  have hmap : Measure.map e (μ.restrict e.source) (e '' A) = μ A := by
    rw [Measure.map_apply_of_aemeasurable he himage,measure_congr hae,
      Measure.restrict_apply hA,Set.inter_eq_left.mpr hsub]
  rw [hμ a,Measure.restrict_apply himage,Set.inter_eq_left.mpr htarget,
    withDensity_apply _ himage] at hmap
  exact hmap.symm

set_option maxHeartbeats 1800000 in
/-- The original metric volume of every Borel piece in a smooth chart
is the integral of that actual chart's pullback Gram density. The piece
lies in one original preferred chart; countable gluing remains separate. -/
theorem original_metric_volume_smooth_chart_piece
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
    ∀ (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G)),
      ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ e e.source →
    ∀ (a : ASDGeometry.Complement G) (U : Set (Model 4)), IsOpen U → U ⊆ e.source →
      (∀ z ∈ U, e z ∈ (extChartAt (𝓡 4) a).source) →
    ∀ (A : Set (Model 4)), MeasurableSet A → A ⊆ U →
      μ (e '' A) = ∫⁻ z in A, ENNReal.ofReal (Real.sqrt (originalModelMapMetricGram g e z).det) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g μ hμ e he a U hU hUe hpref A hA hAU
  let τ : Model 4 → Model 4 := (extChartAt (𝓡 4) a) ∘ e
  have himage : MeasurableSet (e '' A) := original_partial_equiv_measurable_image e.toPartialEquiv
    e.open_target e.continuousOn_symm A hA (hAU.trans hUe)
  have hAsource : e '' A ⊆ (extChartAt (𝓡 4) a).source := by
    rintro q ⟨z,hz,rfl⟩
    exact hpref z (hAU hz)
  have hvol := original_metric_volume_preferred_chart_image G g μ hμ a (e '' A) himage hAsource
  rw [Set.image_image] at hvol
  have hsmooth : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ (extChartAt (𝓡 4) a)
      (extChartAt (𝓡 4) a).source := by
    simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := 𝓡 4) (x := a))
  have ht : ContDiffOn ℝ ∞ τ U := (hsmooth.comp (he.mono hUe) hpref).contDiffOn
  have hderiv : ∀ z ∈ A, HasFDerivWithinAt τ (fderiv ℝ τ z) A z := by
    intro z hz
    exact ((ht.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds (hAU hz))).hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn τ A := by
    intro x hx y hy hxy
    apply e.injOn (hUe (hAU hx)) (hUe (hAU hy))
    exact (extChartAt (𝓡 4) a).injOn (hpref x (hAU hx)) (hpref y (hAU hy)) hxy
  have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (Model 4)) hA hderiv hinj
    (fun y => ENNReal.ofReal (Real.sqrt (ASDGeometry.chartMetricGram G g a y).det))
  rw [hvol]
  change (∫⁻ y in τ '' A, ENNReal.ofReal (Real.sqrt (ASDGeometry.chartMetricGram G g a y).det)) = _
  rw [hjac]
  apply setLIntegral_congr_fun hA
  intro z hz
  dsimp only
  rw [original_model_map_metric_density_transition g e U hU (he.mono hUe) a hpref z (hAU hz),
    ENNReal.ofReal_mul (abs_nonneg _)]
  rfl

#print axioms original_metric_volume_smooth_chart_piece
run_cmd Lean.logInfo "AGY30:ORIGINAL_METRIC_VOLUME_ON_ACTUAL_SMOOTH_CHART_BOREL_PIECE_EQUALS_LITERAL_PULLBACK_GRAM_DENSITY_INTEGRAL_NOT_COUNTABLE_NORMAL_CHART_GLUE_OR_FULL_AXIS_L2_NOT_PASS"
end OriginalSmoothChartMetricVolumePiece

section OriginalSmoothChartMetricVolumeGlobal

set_option maxHeartbeats 900000 in
theorem original_smooth_chart_pullback_measure_on_borel_piece
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G))
      (μ : ASDGeometry.VolumeMeasure G) (A : Set (Model 4)),
      MeasurableSet A → A ⊆ e.source →
      Measure.map e.symm (μ.restrict e.target) A = μ (e '' A) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro e μ A hA hsub
  have himage : MeasurableSet (e '' A) := original_partial_equiv_measurable_image e.toPartialEquiv
    e.open_target e.continuousOn_symm A hA hsub
  have htarget : e '' A ⊆ e.target := by
    rintro y ⟨z,hz,rfl⟩
    exact e.map_source (hsub hz)
  have hm : AEMeasurable e.symm (μ.restrict e.target) :=
    e.continuousOn_symm.aemeasurable e.open_target.measurableSet
  have hae : e.symm ⁻¹' A =ᵐ[μ.restrict e.target] e '' A := by
    filter_upwards [ae_restrict_mem e.open_target.measurableSet] with q hq
    apply propext
    constructor
    · intro hqa
      exact ⟨e.symm q,hqa,e.right_inv hq⟩
    · rintro ⟨z,hz,heq⟩
      change e.symm q ∈ A
      rw [← heq,e.left_inv (hsub hz)]
      exact hz
  rw [Measure.map_apply_of_aemeasurable hm hA,measure_congr hae,
    Measure.restrict_apply himage,Set.inter_eq_left.mpr htarget]

set_option maxHeartbeats 2000000 in
/-- Every Borel subset of a genuine smooth model chart reads the SAME
original metric volume as the actual pullback Gram density. The proof
glues the preferred-chart piece laws over a countable source cover. -/
theorem original_metric_volume_smooth_chart_borel_image
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
    ∀ (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G)),
      ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ e e.source →
    ∀ (A : Set (Model 4)), MeasurableSet A → A ⊆ e.source →
      μ (e '' A) = ∫⁻ z in A, ENNReal.ofReal (Real.sqrt (originalModelMapMetricGram g e z).det) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g μ hμ e he A hA hAsource
  let ρ := fun z => ENNReal.ofReal (Real.sqrt (originalModelMapMetricGram g e z).det)
  let σ : Measure (Model 4) := Measure.map e.symm (μ.restrict e.target)
  let η : Measure (Model 4) := volume.withDensity ρ
  let U := fun a : ASDGeometry.Complement G => e.source ∩ e ⁻¹' (extChartAt (𝓡 4) a).source
  have hU (a : ASDGeometry.Complement G) : IsOpen (U a) :=
    e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_extChartAt_source a)
  have hcover : e.source ⊆ ⋃ a, U a := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨e z,hz,mem_extChartAt_source (e z)⟩
  obtain ⟨I,hI,hIc⟩ := (HereditarilyLindelofSpace.isLindelof e.source).elim_countable_subcover U hU hcover
  have hUnion : (⋃ a ∈ I, U a) = e.source := by
    apply Set.Subset.antisymm _ hIc
    intro z hz
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hz
    obtain ⟨_,hza⟩ := Set.mem_iUnion.mp ha
    exact hza.1
  have hlocal (a : ASDGeometry.Complement G) : σ.restrict (U a) = η.restrict (U a) := by
    ext T hT
    rw [Measure.restrict_apply hT,Measure.restrict_apply hT]
    have hTU : MeasurableSet (T ∩ U a) := hT.inter (hU a).measurableSet
    have hsub : T ∩ U a ⊆ e.source := fun z hz => hz.2.1
    change Measure.map e.symm (μ.restrict e.target) (T ∩ U a) =
      (volume.withDensity ρ) (T ∩ U a)
    rw [original_smooth_chart_pullback_measure_on_borel_piece G e μ (T ∩ U a) hTU hsub,
      withDensity_apply ρ hTU]
    exact original_metric_volume_smooth_chart_piece G g μ hμ e he a (U a) (hU a)
      inter_subset_left (fun z hz => hz.2) (T ∩ U a) hTU inter_subset_right
  have hglobal : σ.restrict e.source = η.restrict e.source := by
    rw [← hUnion]
    exact (Measure.restrict_biUnion_congr hI).mpr (fun a _ => hlocal a)
  have hvalue := congrArg (fun m : Measure (Model 4) => m A) hglobal
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA,
    Set.inter_eq_left.mpr hAsource] at hvalue
  change Measure.map e.symm (μ.restrict e.target) A = (volume.withDensity ρ) A at hvalue
  rw [original_smooth_chart_pullback_measure_on_borel_piece G e μ A hA hAsource,
    withDensity_apply ρ hA] at hvalue
  exact hvalue

#print axioms original_metric_volume_smooth_chart_borel_image
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_METRIC_VOLUME_ON_EVERY_BOREL_PIECE_OF_ACTUAL_SMOOTH_MODEL_CHART_EQUALS_ACTUAL_PULLBACK_GRAM_DENSITY_BY_COUNTABLE_SOURCE_COVER_NOT_FULL_AXIS_NORMAL_COVER_L2_OR_GLOBAL_CORE_EMBEDDING_NOT_PASS"
end OriginalSmoothChartMetricVolumeGlobal

section OriginalComplementAdaptedChartMeasure

def originalComplementAdaptedChart
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (C : ASDGeometry.AdaptedNormalChart G) (q : ASDGeometry.Complement G) :
    OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G) :=
  C.chart.trans (G.complementOpen.openPartialHomeomorphSubtypeCoe ⟨q⟩).symm

set_option maxHeartbeats 600000 in
theorem original_complement_adapted_chart_source
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (C : ASDGeometry.AdaptedNormalChart G) (q : ASDGeometry.Complement G) :
    (originalComplementAdaptedChart G C q).source =
      C.chart.source ∩ {z | ASDGeometry.normalProjection z ≠ 0} := by
  ext z
  change (z ∈ C.chart.source ∧ C.chart z ∈
    (G.complementOpen.openPartialHomeomorphSubtypeCoe ⟨q⟩).target) ↔ _
  rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
  change (z ∈ C.chart.source ∧ C.chart z ∉ range (Completion.surfaceMap disk)) ↔
    (z ∈ C.chart.source ∧ ASDGeometry.normalProjection z ≠ 0)
  by_cases hz : z ∈ C.chart.source
  · rw [and_iff_right hz,and_iff_right hz,C.surface_iff z hz,
      ← original_normal_projection_zero_iff]
  · simp [hz]

theorem original_complement_adapted_chart_value
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (C : ASDGeometry.AdaptedNormalChart G) (q : ASDGeometry.Complement G)
    (z : Model 4) (hz : z ∈ (originalComplementAdaptedChart G C q).source) :
    ((originalComplementAdaptedChart G C q) z).val = C.chart z := by
  exact (G.complementOpen.openPartialHomeomorphSubtypeCoe ⟨q⟩).right_inv hz.2

set_option maxHeartbeats 600000 in
theorem original_complement_adapted_chart_smooth
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (C : ASDGeometry.AdaptedNormalChart G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ (originalComplementAdaptedChart G C q)
      (originalComplementAdaptedChart G C q).source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let e := originalComplementAdaptedChart G C q
  intro z hz
  have he : (Subtype.val ∘ e : Model 4 → Completion.Ambient disk) =ᶠ[𝓝 z] C.chart := by
    filter_upwards [e.open_source.mem_nhds hz] with w hw
    exact original_complement_adapted_chart_value G C q w hw
  apply ContMDiffAt.contMDiffWithinAt
  apply (ContMDiffAt.subtypeVal_comp_iff G.complementOpen e z).mp
  exact (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hz.1)).congr_of_eventuallyEq he

set_option maxHeartbeats 900000 in
theorem original_complement_adapted_chart_derivative
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (C : ASDGeometry.AdaptedNormalChart G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (z : Model 4) (hz : z ∈ C.chart.source)
      (hn : ASDGeometry.normalProjection z ≠ 0) (v : Model 4),
      mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (originalComplementAdaptedChart G C q) z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) =
      ASDGeometry.normalChartVector G C z hz
        (fun h => hn ((original_normal_projection_zero_iff z).mpr h)) v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z hz hn v
  let e := originalComplementAdaptedChart G C q
  have hze : z ∈ e.source := by
    rw [original_complement_adapted_chart_source]
    exact ⟨hz,hn⟩
  have he : (Subtype.val ∘ e : Model 4 → Completion.Ambient disk) =ᶠ[𝓝 z] C.chart := by
    filter_upwards [e.open_source.mem_nhds hze] with w hw
    exact original_complement_adapted_chart_value G C q w hw
  let inc := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk)
  have hinc : ContMDiffAt (𝓡 4) (𝓡 4) ∞ inc (e z) :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)).contMDiffAt
  have hi := original_open_inclusion_mfderiv_invertible G.complementOpen (e z)
  have hf := (original_complement_adapted_chart_smooth G C q).contMDiffAt
    (e.open_source.mem_nhds hze)
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,Model 4)) (I' := 𝓡 4)
  rw [mfderiv_comp z (hinc.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))] at hd
  have hv : mfderiv (𝓡 4) (𝓡 4) inc (e z)
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) e z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) =
      mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) := by
    simpa [inc,ContinuousLinearMap.comp_apply,tangentSpaceCast] using
      congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) hd
  have hp : e z = ASDGeometry.normalChartPoint G C z hz
      (fun h => hn ((original_normal_projection_zero_iff z).mpr h)) :=
    Subtype.ext he.eq_of_nhds
  have ht (a : Model 4) : ASDGeometry.inclusionDerivativeInverse G (e z) a =
      ASDGeometry.inclusionDerivativeInverse G
        (ASDGeometry.normalChartPoint G C z hz
          (fun h => hn ((original_normal_projection_zero_iff z).mpr h))) a :=
    congrArg (fun p : ASDGeometry.Complement G =>
      (show Model 4 from ASDGeometry.inclusionDerivativeInverse G p a)) hp
  calc
    _ = (mfderiv (𝓡 4) (𝓡 4) inc (e z)).inverse
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) :=
      (hi.inverse_apply_eq.mpr hv.symm).symm
    _ = _ := ht _

set_option maxHeartbeats 900000 in
theorem original_adapted_chart_metric_gram_is_same_cone
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G ν D)
    (s : Completion.Surface disk) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (z : Model 4), z ∈ (originalComplementAdaptedChart G (D.normalCharts s) q).source →
      originalModelMapMetricGram D.metric (originalComplementAdaptedChart G (D.normalCharts s) q) z =
        fun i j => ASDGeometry.coneTensor ν (D.surfaceMetrics s) (D.normalConnections s) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z hze
  have hz := (Set.ext_iff.mp (original_complement_adapted_chart_source G (D.normalCharts s) q) z).mp hze
  let hn := fun h => hz.2 ((original_normal_projection_zero_iff z).mpr h)
  have hp : (originalComplementAdaptedChart G (D.normalCharts s) q) z =
      ASDGeometry.normalChartPoint G (D.normalCharts s) z hz.1 hn :=
    Subtype.ext (original_complement_adapted_chart_value G (D.normalCharts s) q z hze)
  have hg : D.metric.tensor ((originalComplementAdaptedChart G (D.normalCharts s) q) z) =
      D.metric.tensor (ASDGeometry.normalChartPoint G (D.normalCharts s) z hz.1 hn) :=
    congrArg (fun p : ASDGeometry.Complement G =>
      (show Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ from D.metric.tensor p)) hp
  ext i j
  dsimp only [originalModelMapMetricGram]
  rw [hg,original_complement_adapted_chart_derivative G (D.normalCharts s) q z hz.1 hz.2,
    original_complement_adapted_chart_derivative G (D.normalCharts s) q z hz.1 hz.2]
  exact hD.2.2 s z hz.1 hn _ _

set_option maxHeartbeats 900000 in
/-- The SAME original volume in an actual adapted normal chart has the
literal original cone Gram density. No replacement volume is introduced. -/
theorem original_metric_volume_adapted_chart_borel_image
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (ν : ℕ) (D : ASDGeometry.MetricData G), ASDGeometry.ConeNormalForm G ν D →
    ∀ (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G D.metric μ →
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement G) (A : Set (Model 4)),
      MeasurableSet A → A ⊆ (D.normalCharts s).chart.source ∩ {z | ASDGeometry.normalProjection z ≠ 0} →
      μ ((originalComplementAdaptedChart G (D.normalCharts s) q) '' A) =
        ∫⁻ z in A, ENNReal.ofReal (Real.sqrt (Matrix.det (fun i j : Fin 4 =>
          ASDGeometry.coneTensor ν (D.surfaceMetrics s) (D.normalConnections s) z
            (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν D hD μ hμ s q A hA hsub
  have hs : A ⊆ (originalComplementAdaptedChart G (D.normalCharts s) q).source := by
    rwa [original_complement_adapted_chart_source]
  rw [original_metric_volume_smooth_chart_borel_image G D.metric μ hμ
    (originalComplementAdaptedChart G (D.normalCharts s) q)
    (original_complement_adapted_chart_smooth G (D.normalCharts s) q) A hA hs]
  apply setLIntegral_congr_fun hA
  intro z hz
  dsimp only
  exact congrArg (fun B : Matrix (Fin 4) (Fin 4) ℝ => ENNReal.ofReal (Real.sqrt B.det))
    (original_adapted_chart_metric_gram_is_same_cone G ν D hD s q z (hs hz))

#print axioms original_metric_volume_adapted_chart_borel_image
run_cmd Lean.logInfo "AGY30:ACTUAL_ADAPTED_NORMAL_CHART_ORIGINAL_MEASURE_IS_SAME_ORIGINAL_CONE_GRAM_DENSITY_NOT_FULL_AXIS_L2_OR_FINAL_THEOREM_NOT_PASS"
end OriginalComplementAdaptedChartMeasure

section OriginalConeGramDeterminant

def originalSurfaceMetricGram (b : SmoothMetric (n := 2) (Model 2)) (x : Model 2) :
    Matrix (Fin 2) (Fin 2) ℝ := fun i j => b.tensor x
  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.basisFun (Fin 2) ℝ i))
  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.basisFun (Fin 2) ℝ j))

def originalSurfaceMetricBlock (B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![B 0 0,B 0 1,0,0;
     B 1 0,B 1 1,0,0;
     0,0,1,0;
     0,0,0,1]

def originalConeCoframeMatrix (ν : ℕ) (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let r := ASDGeometry.normalRadius z
  let t := (z 2)^2+(z 3)^2
  !![1,0,0,0;
     0,1,0,0;
     0,0,z 2/r,z 3/r;
     r/(ν : ℝ)*a (ASDGeometry.baseCoordinates z) (EuclideanSpace.basisFun (Fin 2) ℝ 0),
       r/(ν : ℝ)*a (ASDGeometry.baseCoordinates z) (EuclideanSpace.basisFun (Fin 2) ℝ 1),
       r/(ν : ℝ)*(-z 3/t),r/(ν : ℝ)*(z 2/t)]

set_option maxHeartbeats 900000 in
theorem original_surface_metric_block_det (B : Matrix (Fin 2) (Fin 2) ℝ) :
    (originalSurfaceMetricBlock B).det = B.det := by
  rw [Matrix.det_succ_row_zero]
  simp [originalSurfaceMetricBlock,Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.det_fin_two,
    Matrix.submatrix_apply,Fin.succAbove]
  <;> ring

set_option maxHeartbeats 900000 in
theorem original_cone_coframe_det (ν : ℕ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) :
    (originalConeCoframeMatrix ν a z).det = (ν : ℝ)⁻¹ := by
  have ht : (z 2)^2+(z 3)^2 ≠ 0 := by
    intro h
    have hh : z 2 = 0 ∧ z 3 = 0 := by constructor <;> nlinarith [sq_nonneg (z 2),sq_nonneg (z 3)]
    exact hz ((original_normal_projection_zero_iff z).mpr hh)
  have hr : ASDGeometry.normalRadius z ≠ 0 := by
    rw [original_normal_radius_eq_norm]
    exact norm_ne_zero_iff.mpr hz
  rw [Matrix.det_succ_row_zero]
  simp [originalConeCoframeMatrix,Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply]
  field_simp [hr,ht]
  <;> ring

set_option maxHeartbeats 1800000 in
theorem original_cone_metric_gram_factorization
    (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    (Matrix.of (fun i j : Fin 4 => ASDGeometry.coneTensor ν b a z
      (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j))) =
      (originalConeCoframeMatrix ν a z).transpose *
        originalSurfaceMetricBlock (originalSurfaceMetricGram b (ASDGeometry.baseCoordinates z)) *
          originalConeCoframeMatrix ν a z := by
  have hbase (i : Fin 4) :
      ASDGeometry.baseCoordinates (EuclideanSpace.single i (1 : ℝ)) =
        if i=0 then EuclideanSpace.single 0 (1 : ℝ)
        else if i=1 then EuclideanSpace.single 1 (1 : ℝ) else 0 := by
    fin_cases i <;> ext j <;> fin_cases j <;>
      simp [ASDGeometry.baseCoordinates,EuclideanSpace.basisFun_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ASDGeometry.coneTensor,hbase,ASDGeometry.radialCoefficient,
      ASDGeometry.angularCoefficient,originalConeCoframeMatrix,originalSurfaceMetricBlock,
      originalSurfaceMetricGram,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,
      EuclideanSpace.basisFun_apply]
  all_goals ring

theorem original_cone_metric_gram_det
    (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    (Matrix.of (fun i j : Fin 4 => ASDGeometry.coneTensor ν b a z
      (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j))).det =
      (ν : ℝ)⁻¹ ^ 2 * (originalSurfaceMetricGram b (ASDGeometry.baseCoordinates z)).det := by
  rw [original_cone_metric_gram_factorization,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_transpose,original_surface_metric_block_det,original_cone_coframe_det ν a z hz]
  ring

theorem original_cone_metric_gram_sqrt_det
    (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    Real.sqrt (Matrix.of (fun i j : Fin 4 => ASDGeometry.coneTensor ν b a z
      (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j))).det =
      (ν : ℝ)⁻¹ * Real.sqrt (originalSurfaceMetricGram b (ASDGeometry.baseCoordinates z)).det := by
  rw [original_cone_metric_gram_det ν b a z hz,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr (Nat.cast_nonneg ν))]

#print axioms original_cone_metric_gram_sqrt_det
run_cmd Lean.logInfo "AGY30:ORIGINAL_4D_CONE_GRAM_EXACT_DENSITY_IS_INVERSE_NU_TIMES_ACTUAL_SURFACE_METRIC_DENSITY_NOT_FULL_AXIS_L2_OR_FINAL_THEOREM_NOT_PASS"
end OriginalConeGramDeterminant

section OriginalConeDensityPositiveCompact
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent

set_option maxHeartbeats 600000 in
theorem original_surface_metric_gram_posDef (b : SmoothMetric (n := 2) (Model 2)) (x : Model 2) :
    (originalSurfaceMetricGram b x).PosDef := by
  let B : Module.Basis (Fin 2) ℝ (PhysicalTangentMetric.PhysicalTangent b x) :=
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearEquiv).map (toNative b x).symm
  have h : originalSurfaceMetricGram b x = Matrix.gram ℝ B := by
    ext i j
    simp [originalSurfaceMetricGram,Matrix.gram,B]
  rw [h]
  exact Matrix.posDef_gram_of_linearIndependent B.linearIndependent

set_option maxHeartbeats 600000 in
theorem original_surface_metric_gram_entry_smooth (b : SmoothMetric (n := 2) (Model 2))
    (i j : Fin 2) : ContDiff ℝ ∞ (fun x => originalSurfaceMetricGram b x i j) := by
  have hfield (w : Model 2) : ContMDiffOn (𝓡 2) (𝓡 2).tangent ∞
      (fun x : Model 2 => (⟨x,(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w⟩ :
        TangentBundle (𝓡 2) (Model 2))) univ := by
    intro x hx
    exact (contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const).contMDiffWithinAt
  have h := LeviCivitaSmooth.metric_pairing_contMDiffOn b univ isOpen_univ
    (fun x => (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (fun x => (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.basisFun (Fin 2) ℝ j))
    (hfield _) (hfield _)
  exact (contMDiffOn_univ.mp h).contDiff

def originalConeVolumeDensity (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2)) (z : Model 4) : ℝ :=
  (ν : ℝ)⁻¹ * Real.sqrt (originalSurfaceMetricGram b (ASDGeometry.baseCoordinates z)).det

theorem original_cone_volume_density_continuous (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2)) :
    Continuous (originalConeVolumeDensity ν b) := by
  have hG : Continuous (originalSurfaceMetricGram b) := continuous_matrix fun i j =>
    (original_surface_metric_gram_entry_smooth b i j).continuous
  exact continuous_const.mul (Real.continuous_sqrt.comp
    (hG.matrix_det.comp original_base_coordinates_contDiff.continuous))

theorem original_cone_volume_density_pos {ν : ℕ} (hν : 0 < ν)
    (b : SmoothMetric (n := 2) (Model 2)) (z : Model 4) :
    0 < originalConeVolumeDensity ν b z := by
  exact mul_pos (inv_pos.mpr (by exact_mod_cast hν))
    (Real.sqrt_pos.2 (original_surface_metric_gram_posDef b (ASDGeometry.baseCoordinates z)).det_pos)

theorem original_cone_volume_density_compact_lower_bound {ν : ℕ} (hν : 0 < ν)
    (b : SmoothMetric (n := 2) (Model 2)) (Q : Set (Model 4)) (hQ : IsCompact Q) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ Q, c ≤ originalConeVolumeDensity ν b z := by
  by_cases hn : Q.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hQ.exists_isMinOn hn (original_cone_volume_density_continuous ν b).continuousOn
    exact ⟨_,original_cone_volume_density_pos hν b z,hmin⟩
  · refine ⟨1,zero_lt_one,?_⟩
    intro z hz
    exact (hn ⟨z,hz⟩).elim

theorem original_cone_volume_density_normal_cover_invariant
    (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2)) (z : Model 4) :
    originalConeVolumeDensity ν b (ASDGeometry.normalUniformizingCoordinates ν z) =
      originalConeVolumeDensity ν b z := by
  exact congrArg (fun x : Model 2 => (ν : ℝ)⁻¹ * Real.sqrt (originalSurfaceMetricGram b x).det)
    (original_normal_uniformizing_base_and_normal ν z).1

set_option maxHeartbeats 900000 in
theorem original_metric_volume_adapted_chart_density
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (ν : ℕ) (D : ASDGeometry.MetricData G), ASDGeometry.ConeNormalForm G ν D →
    ∀ (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G D.metric μ →
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement G) (A : Set (Model 4)),
      MeasurableSet A → A ⊆ (D.normalCharts s).chart.source ∩ {z | ASDGeometry.normalProjection z ≠ 0} →
      μ ((originalComplementAdaptedChart G (D.normalCharts s) q) '' A) =
        ∫⁻ z in A, ENNReal.ofReal (originalConeVolumeDensity ν (D.surfaceMetrics s) z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν D hD μ hμ s q A hA hsub
  rw [original_metric_volume_adapted_chart_borel_image G ν D hD μ hμ s q A hA hsub]
  apply setLIntegral_congr_fun hA
  intro z hz
  dsimp only
  exact congrArg ENNReal.ofReal (original_cone_metric_gram_sqrt_det ν
    (D.surfaceMetrics s) (D.normalConnections s) z (hsub hz).2)

#print axioms original_cone_volume_density_compact_lower_bound
#print axioms original_metric_volume_adapted_chart_density
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_CONE_MEASURE_DENSITY_IS_CONTINUOUS_POSITIVE_THROUGH_AXIS_WITH_COMPACT_LOWER_BOUND_AND_ACTUAL_NORMAL_COVER_INVARIANCE_NOT_FULL_AXIS_L2_OR_FINAL_THEOREM_NOT_PASS"
end OriginalConeDensityPositiveCompact

section OriginalAdaptedChartDensityIntegral

set_option maxHeartbeats 900000 in
theorem original_metric_volume_adapted_chart_pushforward
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (ν : ℕ) (D : ASDGeometry.MetricData G), ASDGeometry.ConeNormalForm G ν D →
    ∀ (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G D.metric μ →
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement G),
      let e := originalComplementAdaptedChart G (D.normalCharts s) q;
      Measure.map e ((volume.withDensity (fun z =>
        ENNReal.ofReal (originalConeVolumeDensity ν (D.surfaceMetrics s) z))).restrict e.source) =
        μ.restrict e.target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ν D hD μ hμ s q
  let e := originalComplementAdaptedChart G (D.normalCharts s) q
  let ρ := fun z => ENNReal.ofReal (originalConeVolumeDensity ν (D.surfaceMetrics s) z)
  let η : Measure (Model 4) := volume.withDensity ρ
  have hsource := e.open_source.measurableSet
  have he : AEMeasurable e (η.restrict e.source) := e.continuousOn.aemeasurable hsource
  ext T hT
  rw [Measure.map_apply_of_aemeasurable he hT,Measure.restrict_apply' hsource,
    Measure.restrict_apply hT]
  let A := e ⁻¹' T ∩ e.source
  have hA : MeasurableSet A := by
    have hpre : MeasurableSet {x : e.source | e x.val ∈ T} :=
      hT.preimage e.continuousOn.domRestrict.measurable
    have hset : A = Subtype.val '' {x : e.source | e x.val ∈ T} := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨x,hx.2⟩,hx.1,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨hx,x.property⟩
    rw [hset]
    exact hsource.subtype_image hpre
  have hAs : A ⊆ (D.normalCharts s).chart.source ∩ {z | ASDGeometry.normalProjection z ≠ 0} := by
    rw [← original_complement_adapted_chart_source G (D.normalCharts s) q]
    exact inter_subset_right
  have hImage : e '' A = T ∩ e.target := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx.1,e.map_source hx.2⟩
    · intro hy
      refine ⟨e.symm y,?_,e.right_inv hy.2⟩
      exact ⟨by simpa only [Set.mem_preimage,e.right_inv hy.2] using hy.1,e.map_target hy.2⟩
  change η A = μ (T ∩ e.target)
  rw [show η A = ∫⁻ z in A, ρ z from withDensity_apply ρ hA]
  have h := original_metric_volume_adapted_chart_density G ν D hD μ hμ s q A hA hAs
  rw [hImage] at h
  exact h.symm

set_option maxHeartbeats 900000 in
theorem original_metric_volume_adapted_chart_lintegral
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (ν : ℕ) (D : ASDGeometry.MetricData G), ASDGeometry.ConeNormalForm G ν D →
    ∀ (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G D.metric μ →
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement G)
      (F : ASDGeometry.Complement G → ℝ≥0∞), AEMeasurable F μ →
      let e := originalComplementAdaptedChart G (D.normalCharts s) q;
      (∫⁻ z in e.source, ENNReal.ofReal (originalConeVolumeDensity ν (D.surfaceMetrics s) z) * F (e z)) =
        ∫⁻ p in e.target, F p ∂μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ν D hD μ hμ s q F hF
  let e := originalComplementAdaptedChart G (D.normalCharts s) q
  let ρ := fun z => ENNReal.ofReal (originalConeVolumeDensity ν (D.surfaceMetrics s) z)
  have hρ : Measurable ρ := (original_cone_volume_density_continuous ν (D.surfaceMetrics s)).measurable.ennreal_ofReal
  have he : AEMeasurable e ((volume.withDensity ρ).restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  have hFmap : AEMeasurable F
      (Measure.map e ((volume.withDensity ρ).restrict e.source)) := by
    rw [original_metric_volume_adapted_chart_pushforward G ν D hD μ hμ s q]
    exact hF.mono_measure Measure.restrict_le_self
  have h := lintegral_map' hFmap he
  rw [original_metric_volume_adapted_chart_pushforward G ν D hD μ hμ s q] at h
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume hρ (fun z => F (e z))
    e.open_source.measurableSet (Eventually.of_forall (fun z => ENNReal.ofReal_lt_top))] at h
  exact h.symm

#print axioms original_metric_volume_adapted_chart_lintegral
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_NORMAL_CHART_PUSHFORWARD_AND_SAME_NATIVE_MEASURABLE_INTEGRAND_WEIGHTED_LEBESGUE_EQUALITY_NOT_FULL_AXIS_L2_OR_FINAL_THEOREM_NOT_PASS"
end OriginalAdaptedChartDensityIntegral

section OriginalFullAxisNativeIntegralComparison

theorem original_normal_axis_volume_zero :
    (volume : Measure (Model 4)) {z | ASDGeometry.normalProjection z = 0} = 0 := by
  have hpre : originalBaseNormalSplit ⁻¹' ((univ : Set (Model 2)) ×ˢ ({0} : Set (Model 2))) =
      {z | ASDGeometry.normalProjection z = 0} := by
    ext z
    simp [original_base_normal_split_value]
  have h := original_base_normal_split_measurePreserving.measure_preimage
    (MeasurableSet.univ.prod (measurableSet_singleton (0 : Model 2))).nullMeasurableSet
  rw [hpre] at h
  simpa only [Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,mul_zero] using h

theorem original_normal_axis_ae_nonzero :
    ∀ᵐ z : Model 4 ∂volume, ASDGeometry.normalProjection z ≠ 0 :=
  measure_eq_zero_iff_ae_notMem.mp original_normal_axis_volume_zero

theorem original_adapted_chart_normal_cover_preimage
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) (q : ASDGeometry.Complement G) :
    ASDGeometry.normalUniformizingCoordinates ν ⁻¹' (originalComplementAdaptedChart G C q).source =
      ASDAdjoint.OffAxisSource (G := G) ν C := by
  rw [original_complement_adapted_chart_source,original_off_axis_source_eq]
  ext z
  change (ASDGeometry.normalUniformizingCoordinates ν z ∈ C.chart.source ∧
    ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates ν z) ≠ 0) ↔
      (ASDGeometry.normalUniformizingCoordinates ν z ∈ C.chart.source ∧ ASDGeometry.normalProjection z ≠ 0)
  simp only [ne_eq,original_normal_projection_zero_iff (ASDGeometry.normalUniformizingCoordinates ν z),
    original_uniformizing_normal_axis_iff]

set_option maxHeartbeats 1200000 in
theorem original_cover_same_native_weighted_lintegral
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (ν : ℕ), 0 < ν →
    ∀ (D : ASDGeometry.MetricData G), ASDGeometry.ConeNormalForm G ν D →
    ∀ (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G D.metric μ →
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement G)
      (F : ASDGeometry.Complement G → ℝ≥0∞), AEMeasurable F μ →
    ∀ (f : Model 4 → ℝ≥0∞),
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (D.normalCharts s),
        f z.val = F (ASDAdjoint.coverPoint ν (D.normalCharts s) z)) →
      (∫⁻ z in ASDGeometry.uniformizingSource G ν (D.normalCharts s),
        ENNReal.ofReal (originalConeVolumeDensity ν (D.surfaceMetrics s) z) * f z) =
        ∫⁻ p in (originalComplementAdaptedChart G (D.normalCharts s) q).target, F p ∂μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ν hν D hD μ hμ s q F hF f hf
  let C := D.normalCharts s
  let e := originalComplementAdaptedChart G C q
  let N := ASDGeometry.normalUniformizingCoordinates ν
  let ρ := fun z => ENNReal.ofReal (originalConeVolumeDensity ν (D.surfaceMetrics s) z)
  let H := fun z => ρ z * F (e z)
  have hρ : Measurable ρ := (original_cone_volume_density_continuous ν (D.surfaceMetrics s)).measurable.ennreal_ofReal
  have heW : AEMeasurable e ((volume.withDensity ρ).restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  have hFmap : AEMeasurable F
      (Measure.map e ((volume.withDensity ρ).restrict e.source)) := by
    rw [original_metric_volume_adapted_chart_pushforward G ν D hD μ hμ s q]
    exact hF.mono_measure Measure.restrict_le_self
  have hFeW : AEMeasurable (fun z => F (e z)) ((volume.withDensity ρ).restrict e.source) :=
    hFmap.comp_aemeasurable' heW
  have hAC : (volume : Measure (Model 4)).restrict e.source ≪
      (volume.withDensity ρ).restrict e.source := by
    rw [restrict_withDensity e.open_source.measurableSet]
    exact withDensity_absolutelyContinuous' hρ.aemeasurable
      (Eventually.of_forall (fun z => ne_of_gt (ENNReal.ofReal_pos.mpr
        (original_cone_volume_density_pos hν (D.surfaceMetrics s) z))))
  have hH : AEMeasurable H ((volume : Measure (Model 4)).restrict e.source) :=
    hρ.aemeasurable.mul (hFeW.mono_ac hAC)
  have hMP := (original_normal_uniformizing_coordinates_measurePreserving (Nat.ne_of_gt hν)).restrict_preimage
    e.open_source.measurableSet
  have hHM : AEMeasurable H
      (Measure.map N ((volume : Measure (Model 4)).restrict (N ⁻¹' e.source))) := by
    rw [hMP.map_eq]
    exact hH
  have hchange := lintegral_map' hHM hMP.measurable.aemeasurable
  rw [hMP.map_eq,original_adapted_chart_normal_cover_preimage G ν C q] at hchange
  have hread : (∫⁻ z in ASDAdjoint.OffAxisSource (G := G) ν C, H (N z)) =
      ∫⁻ z in ASDAdjoint.OffAxisSource (G := G) ν C, ρ z * f z := by
    apply setLIntegral_congr_fun (original_off_axis_source_isOpen G ν C).measurableSet
    intro z hz
    have hn : N z ∈ e.source := by
      exact (Set.ext_iff.mp (original_adapted_chart_normal_cover_preimage G ν C q) z).mpr hz
    have hp : e (N z) = ASDAdjoint.coverPoint ν C ⟨z,hz⟩ :=
      Subtype.ext (original_complement_adapted_chart_value G C q (N z) hn)
    dsimp only [H,ρ]
    rw [original_cone_volume_density_normal_cover_invariant ν (D.surfaceMetrics s) z,hp,hf ⟨z,hz⟩]
  have hsets : ASDGeometry.uniformizingSource G ν C =ᵐ[volume]
      ASDAdjoint.OffAxisSource (G := G) ν C := by
    filter_upwards [original_normal_axis_ae_nonzero] with z hz
    apply propext
    rw [original_off_axis_source_eq]
    change (z ∈ ASDGeometry.uniformizingSource G ν C) ↔
      (z ∈ ASDGeometry.uniformizingSource G ν C ∧ ASDGeometry.normalProjection z ≠ 0)
    exact ⟨fun h => ⟨h,hz⟩,fun h => h.1⟩
  calc
    _ = ∫⁻ z in ASDAdjoint.OffAxisSource (G := G) ν C, ρ z * f z := by
      rw [Measure.restrict_congr_set hsets]
    _ = ∫⁻ z in e.source, H z := hread.symm.trans hchange.symm
    _ = _ := original_metric_volume_adapted_chart_lintegral G ν D hD μ hμ s q F hF

set_option maxHeartbeats 1200000 in
/-- A geometry-only positive constant controls every SAME native
nonnegative Borel integrand on each compact full-axis uniformizing set. -/
theorem original_cover_compact_integral_le_same_native_measure
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (ν : ℕ), 0 < ν →
    ∀ (D : ASDGeometry.MetricData G), ASDGeometry.ConeNormalForm G ν D →
    ∀ (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G D.metric μ →
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement G) (Q : Set (Model 4)),
      IsCompact Q → Q ⊆ ASDGeometry.uniformizingSource G ν (D.normalCharts s) →
      ∃ c : ℝ, 0 < c ∧
      ∀ (F : ASDGeometry.Complement G → ℝ≥0∞), AEMeasurable F μ →
      ∀ (f : Model 4 → ℝ≥0∞),
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (D.normalCharts s),
          f z.val = F (ASDAdjoint.coverPoint ν (D.normalCharts s) z)) →
        ENNReal.ofReal c * (∫⁻ z in Q, f z) ≤ ∫⁻ p, F p ∂μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν hν D hD μ hμ s q Q hQ hQU
  obtain ⟨c,hc,hcb⟩ := original_cone_volume_density_compact_lower_bound hν (D.surfaceMetrics s) Q hQ
  refine ⟨c,hc,?_⟩
  intro F hF f hf
  calc
    _ = ∫⁻ z in Q, ENNReal.ofReal c * f z :=
      (lintegral_const_mul' (ENNReal.ofReal c) f ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ z in Q, ENNReal.ofReal (originalConeVolumeDensity ν (D.surfaceMetrics s) z) * f z := by
      apply setLIntegral_mono' hQ.measurableSet
      intro z hz
      gcongr
      exact hcb z hz
    _ ≤ ∫⁻ z in ASDGeometry.uniformizingSource G ν (D.normalCharts s),
        ENNReal.ofReal (originalConeVolumeDensity ν (D.surfaceMetrics s) z) * f z :=
      lintegral_mono_set hQU
    _ = ∫⁻ p in (originalComplementAdaptedChart G (D.normalCharts s) q).target, F p ∂μ :=
      original_cover_same_native_weighted_lintegral G ν hν D hD μ hμ s q F hF f hf
    _ ≤ ∫⁻ p, F p ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl

#print axioms original_cover_compact_integral_le_same_native_measure
run_cmd Lean.logInfo "AGY30:ORIGINAL_COMPACT_FULL_AXIS_COVER_NONNEGATIVE_INTEGRALS_CONTROLLED_BY_SAME_ORIGINAL_NATIVE_METRIC_MEASURE_WITH_GEOMETRY_CONSTANT_BEFORE_INTEGRAND_NOT_GLOBAL_H4_OR_FINAL_THEOREM_NOT_PASS"
end OriginalFullAxisNativeIntegralComparison

section OriginalFullAxisDominatedIntegral

set_option maxHeartbeats 900000 in
theorem original_cover_compact_dominated_integral_le_same_native_measure
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (ν : ℕ), 0 < ν →
    ∀ (D : ASDGeometry.MetricData G), ASDGeometry.ConeNormalForm G ν D →
    ∀ (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G D.metric μ →
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement G) (Q : Set (Model 4)),
      IsCompact Q → Q ⊆ ASDGeometry.uniformizingSource G ν (D.normalCharts s) →
      ∃ c : ℝ, 0 < c ∧
      ∀ (F : ASDGeometry.Complement G → ℝ≥0∞), AEMeasurable F μ →
      ∀ (f : Model 4 → ℝ≥0∞),
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (D.normalCharts s), z.val ∈ Q →
          f z.val ≤ F (ASDAdjoint.coverPoint ν (D.normalCharts s) z)) →
        ENNReal.ofReal c * (∫⁻ z in Q, f z) ≤ ∫⁻ p, F p ∂μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν hν D hD μ hμ s q Q hQ hQU
  obtain ⟨c,hc,hcb⟩ := original_cover_compact_integral_le_same_native_measure G ν hν D hD μ hμ s q Q hQ hQU
  refine ⟨c,hc,?_⟩
  intro F hF f hf
  classical
  let f0 : Model 4 → ℝ≥0∞ := fun z =>
    if hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (D.normalCharts s)
    then F (ASDAdjoint.coverPoint ν (D.normalCharts s) ⟨z,hz⟩) else 0
  have h0 (z : ASDAdjoint.OffAxisSource (G := G) ν (D.normalCharts s)) :
      f0 z.val = F (ASDAdjoint.coverPoint ν (D.normalCharts s) z) := by
    simp only [f0,dif_pos z.property]
  have hle : (∫⁻ z in Q, f z) ≤ ∫⁻ z in Q, f0 z := by
    apply setLIntegral_mono_ae' hQ.measurableSet
    filter_upwards [original_normal_axis_ae_nonzero] with z hz hzQ
    have hzU := hQU hzQ
    have hzo : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (D.normalCharts s) := by
      rw [original_off_axis_source_eq]
      exact ⟨hzU,hz⟩
    rw [h0 ⟨z,hzo⟩]
    exact hf ⟨z,hzo⟩ hzQ
  calc
    _ ≤ ENNReal.ofReal c * (∫⁻ z in Q, f0 z) := by gcongr
    _ ≤ _ := hcb F hF f0 h0

section NativeL2Square
universe w
variable {P : Type u} [MeasurableSpace P] {V : Type w} [NormedAddCommGroup V]

theorem original_lintegral_ofReal_norm_sq_eq_eLpNorm_sq
    (μ : Measure P) (f : P → V) (hf : AEStronglyMeasurable f μ) :
    (∫⁻ p, ENNReal.ofReal (‖f p‖ ^ 2) ∂μ) = eLpNorm f 2 μ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hf
  simpa [ENNReal.ofReal_pow,ofReal_norm] using h.symm

end NativeL2Square

#print axioms original_cover_compact_dominated_integral_le_same_native_measure
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_AE_NATIVE_INTEGRAND_DOMINATES_ARBITRARY_FULL_AXIS_LIFT_ON_FIXED_COMPACT_SOURCE_WITH_CONSTANT_BEFORE_INTEGRAND_AND_EXACT_NATIVE_L2_SQUARE_NOT_GLOBAL_H4_OR_FINAL_THEOREM_NOT_PASS"
end OriginalFullAxisDominatedIntegral

section SameOriginalRawCoverTensorCFCL2

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1800000 in
/-- The original Raw chooses the full-axis compact L2 constants BEFORE
the tensor. The right side is the SAME actual native CFC readout in S.measure. -/
theorem same_original_raw_cover_tensor_L2_by_native_CFC
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement S.completion)
      (p : ℕ) (Q : Set (Model 4)), IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ (c M : ℝ), 0 < c ∧ 0 < M ∧
      ∀ (T : ASDAdjoint.CovariantTensor S.bundle p),
        AEStronglyMeasurable (fun x => CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric x
            ASDDomains.coefficientBasis (T x)) S.measure →
      ∀ (F : Model 4 → OriginalCoverTensorSpace p),
        (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
          (v : Fin p → Model 4), F z.val v = (S.atlas.charts s).fiberIsometry z
            (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
              (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
        ENNReal.ofReal c * (∫⁻ z in Q, ENNReal.ofReal (‖F z‖ ^ 2)) ≤
          ENNReal.ofReal (M ^ 2) * (eLpNorm (fun x => CFCMetricReadout.originalTensorReadout
            (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric x
              ASDDomains.coefficientBasis (T x)) 2 S.measure) ^ 2 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s q p Q hQ hQU
  obtain ⟨gc,hgc⟩ := same_original_raw_atlas_has_smooth_cover_metric S hS s
  obtain ⟨M,hM,hMb⟩ := original_cover_tensor_norm_le_original_CFC_on_compact S.bundle S.adjoint
    (S.atlas.charts s) S.metricData.metric gc (fun z u v => (hgc z u v).symm) p
    (Module.finrank ℝ ASDAdjoint.AdjointModel) ASDDomains.coefficientBasis Q hQ
  have hQD : Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.metricData.normalCharts s) := by
    simpa only [hS.atlasReduction.1 s] using hQU
  have hdom := original_cover_compact_dominated_integral_le_same_native_measure S.completion ν hS.metric.1
    S.metricData hS.metric.2.1 S.measure hS.volume s q Q hQ hQD
  rw [← hS.atlasReduction.1 s] at hdom
  obtain ⟨c,hc,hcb⟩ := hdom
  refine ⟨c,M,hc,hM,?_⟩
  intro T hT F hF
  let R := fun x => CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric x
      ASDDomains.coefficientBasis (T x)
  have hR : AEStronglyMeasurable R S.measure := hT
  have hNative : AEMeasurable (fun x => ENNReal.ofReal (M ^ 2 * ‖R x‖ ^ 2)) S.measure :=
    (hR.norm.aemeasurable.pow_const 2).const_mul (M ^ 2) |>.ennreal_ofReal
  have hbound := hcb (fun x => ENNReal.ofReal (M ^ 2 * ‖R x‖ ^ 2)) hNative
    (fun z => ENNReal.ofReal (‖F z‖ ^ 2)) (by
      intro z hz
      apply ENNReal.ofReal_le_ofReal
      have hb := hMb T F hF z hz
      have hs := pow_le_pow_left₀ (norm_nonneg (F z.val)) hb 2
      simpa only [mul_pow] using hs)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (M ^ 2 * ‖R x‖ ^ 2) ∂S.measure := hbound
    _ = ENNReal.ofReal (M ^ 2) * (∫⁻ x, ENNReal.ofReal (‖R x‖ ^ 2) ∂S.measure) := by
      simp_rw [ENNReal.ofReal_mul (sq_nonneg M)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by rw [original_lintegral_ofReal_norm_sq_eq_eLpNorm_sq S.measure R hR]

#print axioms same_original_raw_cover_tensor_L2_by_native_CFC
run_cmd Lean.logInfo "AGY30:SAME_RAW_GEOMETRY_BEFORE_TENSOR_SUPPLIES_COMPACT_FULL_AXIS_EXISTING_CML_L2_BOUND_BY_SAME_ACTUAL_NATIVE_CFC_TENSOR_L2_IN_ORIGINAL_MEASURE_NOT_GLOBAL_H4_OR_FINAL_THEOREM_NOT_PASS"
end SameOriginalRawCoverTensorCFCL2

section SameOriginalCoreCoverJetL2FullNorm

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1800000 in
/-- Constants are chosen from the original geometry and the selected
finite covariant order before the original core is selected. -/
theorem same_original_raw_core_cover_jet_L2_by_actual_full_jet_norm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement S.completion)
      (degree j : ℕ) (Q : Set (Model 4)), IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ (c M : ℝ), 0 < c ∧ 0 < M ∧
      ∀ (k : ℕ), j ≤ k →
      ∀ (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k)
        (F : Model 4 → OriginalCoverTensorSpace (CovariantSobolev.tensorRank degree j)),
        (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
          (v : Fin (CovariantSobolev.tensorRank degree j) → Model 4),
          F z.val v = (S.atlas.charts s).fiberIsometry z
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 j
                (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
                  (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
        ENNReal.ofReal c * (∫⁻ z in Q, ENNReal.ofReal (‖F z‖ ^ 2)) ≤
          ENNReal.ofReal (M ^ 2) * (ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas
            S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k a‖) ^ 2 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s q degree j Q hQ hQU
  obtain ⟨c,M,hc,hM,hbound⟩ := same_original_raw_cover_tensor_L2_by_native_CFC S hS s q
    (CovariantSobolev.tensorRank degree j) Q hQ hQU
  refine ⟨c,M,hc,hM,?_⟩
  intro k hj a F hF
  let ij : Fin (k+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  let Tj := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 j
  have hR : AEStronglyMeasurable (fun x => CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric x
        ASDDomains.coefficientBasis (Tj x)) S.measure := by
    change AEStronglyMeasurable (fun x => CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric x
        ASDDomains.coefficientBasis
          (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 j x)) S.measure
    rw [original_smooth_native_jet_readout_is_actual_weighted_jet]
    exact (a.val.property.2 ij).aestronglyMeasurable
  apply (hbound Tj hR F hF).trans
  gcongr
  exact original_core_native_jet_L2_le_actual_full_jet_norm S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint degree k a ij

#print axioms same_original_raw_core_cover_jet_L2_by_actual_full_jet_norm
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_CORE_EVERY_SELECTED_NATIVE_COVARIANT_JET_LIFT_L2_ON_COMPACT_FULL_AXIS_SOURCE_CONTROLLED_BY_SAME_ACTUAL_ORIGINAL_FULL_JET_NORM_GEOMETRY_CONSTANT_BEFORE_CORE_NOT_GLOBAL_H4_OR_FINAL_THEOREM_NOT_PASS"
end SameOriginalCoreCoverJetL2FullNorm

section OriginalWeightedL2SquareToNorm
universe w
variable {P : Type u} [MeasurableSpace P] {V : Type w} [NormedAddCommGroup V]

theorem original_positive_weighted_L2_square_bound
    (μ : Measure P) (f : P → V) (hf : AEStronglyMeasurable f μ)
    (c M : ℝ) (hc : 0 < c) (hM : 0 ≤ M) (N : ℝ≥0∞)
    (h : ENNReal.ofReal c * (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (M ^ 2) * N ^ 2) :
    ENNReal.ofReal (Real.sqrt c) * eLpNorm f 2 μ ≤ ENNReal.ofReal M * N := by
  have hs : (ENNReal.ofReal (Real.sqrt c) * eLpNorm f 2 μ) ^ 2 ≤ (ENNReal.ofReal M * N) ^ 2 := by
    rw [mul_pow,mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg c),Real.sq_sqrt hc.le,
      ← ENNReal.ofReal_pow hM,← original_lintegral_ofReal_norm_sq_eq_eLpNorm_sq μ f hf]
    exact h
  have hs' : (ENNReal.ofReal (Real.sqrt c) * eLpNorm f 2 μ) ^ (2 : ℝ) ≤
      (ENNReal.ofReal M * N) ^ (2 : ℝ) := by simpa only [ENNReal.rpow_two] using hs
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hs'

#print axioms original_positive_weighted_L2_square_bound
end OriginalWeightedL2SquareToNorm

section OriginalPositiveL2SquareFiniteConstant
universe w
variable {P : Type u} [MeasurableSpace P] {V : Type w} [NormedAddCommGroup V]

theorem original_positive_weighted_L2_square_finite_constant
    (μ : Measure P) (f : P → V) (hf : AEStronglyMeasurable f μ)
    (c M : ℝ) (hc : 0 < c) (hM : 0 ≤ M) (N : ℝ≥0∞)
    (h : ENNReal.ofReal c * (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (M ^ 2) * N ^ 2) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (M / Real.sqrt c) * N := by
  have hc' : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  apply (ENNReal.mul_le_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.2 hc')) ENNReal.ofReal_ne_top).mp
  apply (original_positive_weighted_L2_square_bound μ f hf c M hc hM N h).trans_eq
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
  have he : Real.sqrt c * (M / Real.sqrt c) = M := by field_simp [ne_of_gt hc']
  rw [he]

end OriginalPositiveL2SquareFiniteConstant

section SameOriginalCoreCoverJetLpNorm

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1800000 in
theorem same_original_raw_core_cover_jet_eLpNorm_by_actual_full_jet_norm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement S.completion)
      (degree j : ℕ) (Q : Set (Model 4)), IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), j ≤ k →
      ∀ (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k)
        (F : Model 4 → OriginalCoverTensorSpace (CovariantSobolev.tensorRank degree j)),
        ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) →
        (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
          (v : Fin (CovariantSobolev.tensorRank degree j) → Model 4),
          F z.val v = (S.atlas.charts s).fiberIsometry z
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 j
                (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
                  (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
        eLpNorm F 2 (volume.restrict Q) ≤ ENNReal.ofReal C *
          ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas
            S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k a‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s q degree j Q hQ hQU
  obtain ⟨c,M,hc,hM,hbound⟩ := same_original_raw_core_cover_jet_L2_by_actual_full_jet_norm
    S hS s q degree j Q hQ hQU
  refine ⟨M / Real.sqrt c,div_pos hM (Real.sqrt_pos.2 hc),?_⟩
  intro k hj a F hFs hF
  have hm : AEStronglyMeasurable F (volume.restrict Q) :=
    (hFs.continuousOn.mono hQU).aestronglyMeasurable hQ.measurableSet
  exact original_positive_weighted_L2_square_finite_constant (volume.restrict Q) F hm c M hc hM.le
    (ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint degree k a‖) (hbound k hj a F hF)

#print axioms same_original_raw_core_cover_jet_eLpNorm_by_actual_full_jet_norm
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_CORE_NATIVE_COVARIANT_JET_SMOOTH_FULL_AXIS_LIFT_ACTUAL_L2_SEMINORM_BOUNDED_BY_SAME_ORIGINAL_FULL_JET_NORM_ONE_POSITIVE_REAL_GEOMETRY_CONSTANT_BEFORE_CORE_NOT_GLOBAL_H4_OR_FINAL_THEOREM_NOT_PASS"
end SameOriginalCoreCoverJetLpNorm

section SameOriginalCoreFullAxisCutoffPoint

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverModelEndNormedGroup originalCoverModelEndNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorEndNormedGroup originalCoverTensorEndNormedSpace
  originalCoverTensorDerivNormedGroup originalCoverTensorDerivNormedSpace
  originalCoverTensorLowerNormedGroup originalCoverTensorLowerNormedSpace
  originalCoverTensorRecoveryNormedGroup originalCoverTensorRecoveryNormedSpace
  originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2400000 in
/-- A compact full-axis chart cutoff gives a point bound for EVERY
same original core of order at least four. All constants are geometric,
chosen before the core, and the right side is its original full jet norm. -/
theorem same_original_raw_core_full_axis_cutoff_point_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement S.completion)
      (p : ℕ) (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ), 4 ≤ k →
      ∀ (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k)
        (F : Model 4 → OriginalCoverTensorSpace p),
        ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) →
        (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
          (v : Fin p → Model 4), F z.val v = (S.atlas.charts s).fiberIsometry z
            (a.val.val (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
              (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
        ∀ x : Model 4, χ x = 1 → ‖F x‖ₑ ≤ C *
          ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas
            S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k a‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s q p χ hχ hc hs
  let U := ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart
  have hU : IsOpen U := (S.atlas.charts s).uniformizing_open
  obtain ⟨B,gc,hB,hmetric,hfamily⟩ := same_original_raw_supplies_all_native_cover_tensor_jet_families S hS s
  let Γ := originalCoverChristoffelLinear gc
  have hΓ : ContDiffOn ℝ ∞ Γ U := (original_cover_christoffel_linear_smooth gc).contDiffOn
  obtain ⟨L,hL,hLb⟩ := original_cover_compact_uniform_mixed_derivative_estimate p U hU B Γ hB.1 hΓ
    originalModelFourCoordinateDirections χ hχ.contDiffOn 4 (tsupport χ) hc hs
  have hex (j : Fin 5) := same_original_raw_core_cover_jet_eLpNorm_by_actual_full_jet_norm
    S hS s q p j.val (tsupport χ) hc hs
  choose M hM hMb using hex
  let v := (volume (tsupport χ)) ^ (1/2 : ℝ)
  have hv : v ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc.measure_lt_top.ne
  refine ⟨ENNReal.ofReal L * (∑ j : Fin 5, ENNReal.ofReal (M j)) * v,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.mpr (fun j _ => ENNReal.ofReal_ne_top))) hv,?_⟩
  intro k hk a F hFs hF x hx
  let V := OriginalCoverJetSpace p
  let f := originalCoverCovariantTensorJetFamily p F B Γ
  obtain ⟨hfs,hfr⟩ := hfamily p a.val.val a.val.property.1 F hFs hF
  let G := fun y => χ y • F y
  let H := originalFixedDirectionalIterate V (Model 4) originalModelFourCoordinateDirections G 4
  have hGs : ContDiff ℝ ∞ G :=
    original_model_four_supported_scalar_product_smooth U hU χ hχ hs F hFs
  have hH : AEStronglyMeasurable H (volume.restrict (tsupport χ)) :=
    (original_fixed_directional_iterate_smooth V (Model 4) originalModelFourCoordinateDirections G hGs 4).continuous.aestronglyMeasurable
  have hfm (j : Fin 5) : AEStronglyMeasurable (f j.val) (volume.restrict (tsupport χ)) :=
    ((hfs j.val).continuousOn.mono hs).aestronglyMeasurable hc.measurableSet
  have hb : ∀ᵐ z ∂volume.restrict (tsupport χ), ‖H z‖ ≤ L * ∑ j : Fin 5, ‖f j.val z‖ := by
    filter_upwards [ae_restrict_mem hc.measurableSet] with z hz
    exact hLb F hFs z hz
  have hL2 := original_graded_pointwise_bound_supplies_L2_estimate
    (volume.restrict (tsupport χ)) V 4 f hfm H hH L hb
  let N := ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k a‖
  have hjL2 (j : Fin 5) : eLpNorm (f j.val) 2 (volume.restrict (tsupport χ)) ≤ ENNReal.ofReal (M j) * N := by
    apply hMb j k (le_trans (Nat.le_of_lt_succ j.isLt) hk) a (f j.val) (hfs j.val)
    exact hfr j.val
  have hpoint := original_model_four_grid_local_L2_point_bound V G hGs hc.smul_right
    (tsupport χ) (tsupport_smul_subset_left χ F) x
  have hGx : G x = F x := by simp only [G,hx,one_smul]
  rw [hGx] at hpoint
  calc
    _ ≤ eLpNorm H 2 (volume.restrict (tsupport χ)) * v := hpoint
    _ ≤ (ENNReal.ofReal L * ∑ j : Fin 5, eLpNorm (f j.val) 2 (volume.restrict (tsupport χ))) * v := by
      gcongr
    _ ≤ (ENNReal.ofReal L * ∑ j : Fin 5, ENNReal.ofReal (M j) * N) * v := by
      gcongr with j
      exact hjL2 j
    _ = _ := by
      rw [← Finset.sum_mul]
      dsimp only [N]
      ac_rfl

#print axioms same_original_raw_core_full_axis_cutoff_point_bound
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_CORE_ORDER_AT_LEAST4_FULL_AXIS_CUTOFF_POINT_BOUND_BY_SAME_ACTUAL_FULL_JET_NORM_VIA_ACTUAL_NATIVE_MEASURE_JET_L2_AND_FOUR_DIRECTION_FTC_NOT_GLOBAL_BODY_END_H4_OR_FINAL_THEOREM_NOT_PASS"
end SameOriginalCoreFullAxisCutoffPoint

section SameOriginalRawNativeCFCByCoverNorm
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2200000 in
theorem same_original_raw_native_CFC_norm_le_cover_norm_on_compact
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    ∀ (s : Completion.Surface disk) (p : ℕ) (Q : Set (Model 4)), IsCompact Q →
    ∃ M : ℝ, 0 < M ∧
      ∀ (T : ASDAdjoint.CovariantTensor S.bundle p) (F : Model 4 → OriginalCoverTensorSpace p),
        (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
          (v : Fin p → Model 4), F z.val v = (S.atlas.charts s).fiberIsometry z
            (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
              (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
        ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart, z.val ∈ Q →
          ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
            ASDAdjoint.AdjointModel S.metricData.metric (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
              ASDDomains.coefficientBasis (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))‖ ≤
            M * ‖F z.val‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s p Q hQ
  obtain ⟨gc,hgc⟩ := same_original_raw_atlas_has_smooth_cover_metric S hS s
  obtain ⟨A,hA,hAb⟩ := original_full_axis_metric_unit_coordinates_bounded_on_compact gc Q hQ
  have ht := same_original_normal_cover_tangent_equiv S.completion ν S.metricData hS.metric s
  rw [← hS.atlasReduction.1 s] at ht
  let d : ℝ := Fintype.card (Fin p → Fin 4)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  have hd1 : 1 ≤ d := by dsimp [d]; exact_mod_cast (Nat.succ_le_iff.mpr (Fintype.card_pos (α := Fin p → Fin 4)))
  refine ⟨d*A^p,mul_pos hd (pow_pos hA p),?_⟩
  intro T F hF z hz
  obtain ⟨e,he⟩ := ht z
  let q := ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z
  let bE := CFCMetricReadout.originalMetricONB S.metricData.metric q
  let u : Fin 4 → Model 4 := fun i => e.symm (toNative S.metricData.metric q (bE i))
  have huval (i : Fin 4) : ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (u i) =
      toNative S.metricData.metric q (bE i) := by
    rw [← he]
    exact e.apply_symm_apply _
  have hu (i : Fin 4) : ‖u i‖ ≤ A := by
    apply hAb z.val hz (u i)
    rw [← hgc z (u i) (u i),huval i]
    change S.metricData.metric.tensor q (bE i).val (bE i).val ≤ 1
    rw [← PhysicalTangentMetric.PhysicalTangent.norm_sq_eq_g]
    simp only [bE.norm_eq_one,one_pow,le_refl]
  let Tp := physicalTensor S.metricData.metric q (T q)
  have hterm (a : Fin p → Fin 4) : ‖Tp (fun j => bE (a j))‖ ≤ ‖F z.val‖ * A^p := by
    have hread := congrArg (fun y => ‖y‖) (hF z (fun j => u (a j)))
    rw [(S.atlas.charts s).fiberIsometry z |>.norm_map] at hread
    simp_rw [huval] at hread
    have heq : ‖Tp (fun j => bE (a j))‖ = ‖F z.val (fun j => u (a j))‖ := by
      simpa only [Tp,physicalTensor_apply,toNative_apply] using hread.symm
    rw [heq]
    apply ((F z.val).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      (∏ j : Fin p, ‖u (a j)‖) ≤ ∏ _j : Fin p, A :=
        Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hu (a j))
      _ = A^p := by simp
  let R := ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T q)‖
  have hR : R^2 ≤ d * (‖F z.val‖ * A^p)^2 := by
    rw [CFCMetricReadout.originalTensorReadout_norm_sq (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis bE (T q)]
    calc
      (∑ a : Fin p → Fin 4, ‖Tp (fun j => bE (a j))‖^2) ≤
          ∑ _a : Fin p → Fin 4, (‖F z.val‖ * A^p)^2 := by
        apply Finset.sum_le_sum
        intro a _
        exact pow_le_pow_left₀ (norm_nonneg _) (hterm a) 2
      _ = d * (‖F z.val‖ * A^p)^2 := by simp [d]
  have hsq : R^2 ≤ ((d*A^p)*‖F z.val‖)^2 := by
    apply hR.trans
    calc
      d * (‖F z.val‖ * A^p)^2 ≤ d^2 * (‖F z.val‖ * A^p)^2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = ((d*A^p)*‖F z.val‖)^2 := by ring
  have hn : 0 ≤ (d*A^p)*‖F z.val‖ := mul_nonneg (mul_nonneg hd.le (pow_nonneg hA.le p)) (norm_nonneg _)
  change R ≤ (d*A^p)*‖F z.val‖
  nlinarith [norm_nonneg (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T q))]

#print axioms same_original_raw_native_CFC_norm_le_cover_norm_on_compact
run_cmd Lean.logInfo "AGY30:SAME_RAW_ACTUAL_PHYSICAL_CFC_TENSOR_NORM_COMPACT_BOUND_BY_SAME_FULL_AXIS_LIFT_NORM_VIA_ACTUAL_COVER_DIFFERENTIAL_INVERSE_AND_METRIC_UNIT_COORDINATES_NOT_GLOBAL_BODY_END_H4_OR_FINAL_THEOREM_NOT_PASS"
end SameOriginalRawNativeCFCByCoverNorm

section SameOriginalCorePhysicalFullAxisPoint

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1800000 in
/-- The actual orbifold core supplies its own lift. The conclusion reads
only the SAME original physical tensor and the SAME original full jet norm. -/
theorem same_original_raw_core_physical_full_axis_cutoff_point_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement S.completion)
      (p : ℕ) (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ), 4 ≤ k →
      ∀ (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k)
        (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart),
        χ z.val = 1 →
          ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
            ASDAdjoint.AdjointModel S.metricData.metric (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
              ASDDomains.coefficientBasis (a.val.val (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))‖ₑ ≤
            C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas
              S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k a‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s q p χ hχ hc hs
  obtain ⟨M,hM,hMb⟩ := same_original_raw_native_CFC_norm_le_cover_norm_on_compact
    S hS s p (tsupport χ) hc
  obtain ⟨C,hC,hCb⟩ := same_original_raw_core_full_axis_cutoff_point_bound
    S hS s q p χ hχ hc hs
  refine ⟨ENNReal.ofReal M * C,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC,?_⟩
  intro k hk a z hz
  obtain ⟨F,hFs,hF,hdeck⟩ := a.property s
  have hzQ : z.val ∈ tsupport χ := by
    apply subset_closure
    change χ z.val ≠ 0
    rw [hz]
    norm_num
  have hm := hMb a.val.val F hF z hzQ
  have hmE := ENNReal.ofReal_le_ofReal hm
  rw [ENNReal.ofReal_mul hM.le] at hmE
  have hpoint := hCb k hk a F hFs hF z.val hz
  calc
    _ ≤ ENNReal.ofReal M * ‖F z.val‖ₑ := by
      simpa only [ofReal_norm] using hmE
    _ ≤ ENNReal.ofReal M * (C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k a‖) := by
      gcongr
    _ = _ := by rw [mul_assoc]

#print axioms same_original_raw_core_physical_full_axis_cutoff_point_bound
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_CORE_ORDER_AT_LEAST4_ACTUAL_PHYSICAL_CFC_POINT_BOUND_ON_FULL_AXIS_CHART_CUTOFF_PLATEAU_BY_SAME_ORIGINAL_FULL_JET_NORM_WITH_NO_SUPPLIED_LIFT_NOT_GLOBAL_BODY_END_H4_OR_FINAL_THEOREM_NOT_PASS"
end SameOriginalCorePhysicalFullAxisPoint

section OriginalAxisNeighborhoodCutoffPlateau

set_option maxHeartbeats 1200000 in
theorem original_axis_point_has_normal_cover_cutoff_plateau
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    {ν : ℕ} (hν : ν ≠ 0) (C : ASDGeometry.AdaptedNormalChart G)
    (x : Completion.Ambient disk) (hx : x ∈ C.chart.target)
    (haxis : x ∈ Set.range (Completion.surfaceMap disk)) :
    ∃ (χ : Model 4 → ℝ) (V : Set (Completion.Ambient disk)),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ ASDGeometry.uniformizingSource G ν C ∧ IsOpen V ∧ x ∈ V ∧
      ∀ y : ASDGeometry.Complement G, y.val ∈ V →
        ∃ z : ASDAdjoint.OffAxisSource (G := G) ν C,
          χ z.val = 1 ∧ ASDAdjoint.coverPoint ν C z = y := by
  let a := C.chart.symm x
  have has : a ∈ C.chart.source := C.chart.map_target hx
  have hax : C.chart a = x := C.chart.right_inv hx
  have ha : ASDGeometry.normalProjection a = 0 :=
    (original_normal_projection_zero_iff a).mpr ((C.surface_iff a has).mp (hax ▸ haxis))
  obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp (C.chart.open_source.mem_nhds has)
  let r := ε/2
  have hr : 0 < r := half_pos hε
  have hrs : Metric.closedBall a r ⊆ C.chart.source :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεs
  have hsource : Metric.closedBall a r ⊆ ASDGeometry.uniformizingSource G ν C := by
    intro z hz
    apply hrs
    have him := Set.mem_image_of_mem (ASDGeometry.normalUniformizingCoordinates ν) hz
    rw [original_normal_uniformizing_image_closedBall hν a ha r] at him
    exact him
  let χ : ContDiffBump a := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let V := C.chart '' Metric.ball a (r/2)
  have hsmall : Metric.ball a (r/2) ⊆ C.chart.source :=
    (Metric.ball_subset_ball (half_le_self hr.le)).trans (Metric.ball_subset_closedBall.trans hrs)
  have hV : IsOpen V := C.chart.isOpen_image_of_subset_source Metric.isOpen_ball hsmall
  refine ⟨χ,V,χ.contDiff,χ.hasCompactSupport,?_,hV,?_,?_⟩
  · rw [χ.tsupport_eq]
    exact hsource
  · exact ⟨a,Metric.mem_ball_self (half_pos hr),hax⟩
  · intro y hy
    obtain ⟨w,hw,hwy⟩ := hy
    have him : w ∈ ASDGeometry.normalUniformizingCoordinates ν '' Metric.ball a (r/2) := by
      rw [original_normal_uniformizing_image_ball hν a ha (r/2)]
      exact hw
    obtain ⟨z,hz,hzw⟩ := him
    have hzR : z ∈ Metric.closedBall a r :=
      Metric.ball_subset_closedBall ((Metric.ball_subset_ball (half_le_self hr.le)) hz)
    have hzy : ASDGeometry.uniformizingMap G ν C z = y.val := (congrArg C.chart hzw).trans hwy
    have hzo : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C := by
      refine ⟨hsource hzR,?_⟩
      rw [hzy]
      exact y.property
    refine ⟨⟨z,hzo⟩,χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz),?_⟩
    exact Subtype.ext hzy

#print axioms original_axis_point_has_normal_cover_cutoff_plateau
run_cmd Lean.logInfo "AGY30:ACTUAL_AXIS_POINT_HAS_AMBIENT_OPEN_NEIGHBORHOOD_LIFTING_INTO_SMOOTH_COMPACT_FULL_AXIS_NORMAL_CUTOFF_PLATEAU_NOT_GLOBAL_BODY_H4_OR_FINAL_THEOREM_NOT_PASS"
end OriginalAxisNeighborhoodCutoffPlateau

section SameOriginalCoreAxisNeighborhoodH4

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1500000 in
theorem same_original_raw_axis_point_has_uniform_core_H4_neighborhood
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ) (s : Completion.Surface disk),
      ∃ (V : Set (Completion.Ambient disk)) (C : ℝ≥0∞),
        IsOpen V ∧ Completion.surfaceMap disk s ∈ V ∧ C ≠ ⊤ ∧
        ∀ (k : ℕ), 4 ≤ k →
        ∀ (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint degree k)
          (q : ASDGeometry.Complement S.completion), q.val ∈ V →
          ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
            ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (a.val.val q)‖ₑ ≤
            C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas
              S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k a‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro q0 degree s
  obtain ⟨χ,V,hχ,hc,hs,hV,hx,hread⟩ := original_axis_point_has_normal_cover_cutoff_plateau
    S.completion (Nat.ne_of_gt hS.metric.1) (S.atlas.charts s).chart
    (Completion.surfaceMap disk s) (S.atlas.covers_surface s) ⟨s,rfl⟩
  obtain ⟨C,hC,hCb⟩ := same_original_raw_core_physical_full_axis_cutoff_point_bound
    S hS s q0 degree χ hχ hc hs
  refine ⟨V,C,hV,hx,hC,?_⟩
  intro k hk a q hq
  obtain ⟨z,hz,hpoint⟩ := hread q hq
  have hb := hCb k hk a z hz
  rw [hpoint] at hb
  exact hb

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2000000 in
/-- One geometry-only finite constant controls all original cores on
an ambient neighborhood of the entire actual compact-body axis. -/
theorem same_original_raw_compact_body_axis_has_uniform_core_H4_neighborhood
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ) (T : ℝ),
      ∃ (V : Set (Completion.Ambient disk)) (C : ℝ≥0∞),
        IsOpen V ∧ C ≠ ⊤ ∧
        (∀ s : Completion.Surface disk, Completion.surfaceMap disk s ∈ originalCompletionCompactBody disk T →
          Completion.surfaceMap disk s ∈ V) ∧
        IsCompact ((fun q : ASDGeometry.Complement S.completion => q.val) ⁻¹'
          (originalCompletionCompactBody disk T \ V)) ∧
        ∀ (k : ℕ), 4 ≤ k →
        ∀ (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint degree k)
          (q : ASDGeometry.Complement S.completion), q.val ∈ V →
          ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
            ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (a.val.val q)‖ₑ ≤
            C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas
              S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k a‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro q0 degree T
  have hlocal (s : Completion.Surface disk) :=
    same_original_raw_axis_point_has_uniform_core_H4_neighborhood S hS q0 degree s
  choose V C h using hlocal
  let W := fun s => Completion.surfaceMap disk ⁻¹' V s
  have hW (s : Completion.Surface disk) : IsOpen (W s) :=
    (h s).1.preimage S.completion.surfaceEmbedding.isEmbedding.continuous
  have hcover : Completion.surfaceMap disk ⁻¹' originalCompletionCompactBody disk T ⊆ ⋃ s, W s := by
    intro s hs
    exact Set.mem_iUnion.mpr ⟨s,(h s).2.1⟩
  obtain ⟨t,ht⟩ := (original_surface_axis_in_compact_body_isCompact S.completion T).elim_finite_subcover W hW hcover
  let N := ⋃ s ∈ t, V s
  have hN : IsOpen N := isOpen_iUnion fun s => isOpen_iUnion fun _ => (h s).1
  have haxis (s : Completion.Surface disk) (hs : Completion.surfaceMap disk s ∈ originalCompletionCompactBody disk T) :
      Completion.surfaceMap disk s ∈ N := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (ht hs)
    obtain ⟨hit,his⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hit,his⟩⟩
  refine ⟨N,∑ s ∈ t, C s,hN,ENNReal.sum_ne_top.mpr (fun s hs => (h s).2.2.1),haxis,
    original_body_away_from_axis_neighborhood_isCompact_in_complement S.completion T N hN haxis,?_⟩
  intro k hk a q hq
  obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hq
  obtain ⟨hst,hqs⟩ := Set.mem_iUnion.mp hs
  apply ((h s).2.2.2 k hk a q hqs).trans
  gcongr
  exact Finset.single_le_sum (fun i hi => (show 0 ≤ C i from zero_le)) hst

#print axioms same_original_raw_compact_body_axis_has_uniform_core_H4_neighborhood
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_COMPACT_BODY_AXIS_AMBIENT_OPEN_NEIGHBORHOOD_HAS_GEOMETRY_ONLY_UNIFORM_PHYSICAL_CORE_H4_POINT_BOUND_AND_SAME_COMPACT_REGULAR_REMAINDER_NOT_GLOBAL_BODY_END_H4_OR_FINAL_THEOREM_NOT_PASS"
end SameOriginalCoreAxisNeighborhoodH4

section SameOriginalCoreRegularPointH4

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1700000 in
theorem same_original_raw_regular_point_has_uniform_core_H4_neighborhood
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degree k : ℕ), 4 ≤ k → ∀ a : ASDGeometry.Complement S.completion,
      ∃ (V : Set (ASDGeometry.Complement S.completion)) (C : ℝ≥0∞),
        IsOpen V ∧ a ∈ V ∧ C ≠ ⊤ ∧
        ∀ (c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint degree k)
          (q : ASDGeometry.Complement S.completion), q ∈ V →
          ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
            ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (c.val.val q)‖ₑ ≤
            C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas
              S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k c‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro degree k hk a
  let e := extChartAt (𝓡 4) a
  let U := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen S.bundle S.adjoint a
  have haz : e a ∈ U := by
    refine ⟨mem_extChartAt_target a,?_⟩
    change e.symm (e a) ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).baseSet
    rw [e.left_inv (mem_extChartAt_source a)]
    exact mem_baseSet_trivializationAt _ _ a
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds haz)
  let r := ε/2
  have hr : 0 < r := half_pos hε
  let χ : ContDiffBump (e a) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hs : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεU
  let bF := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  obtain ⟨C,hC,hCb⟩ := original_core_chart_cutoff_point_bound_by_actual_full_jet_norm
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure hS.volume S.reference.val.val S.nativeAdjoint
      degree k hk a bF χ χ.contDiff χ.hasCompactSupport hs
  let V := e.source ∩ e ⁻¹' Metric.ball (e a) (r/2)
  have hV : IsOpen V :=
    (continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a) Metric.isOpen_ball
  refine ⟨V,C,hV,⟨mem_extChartAt_source a,Metric.mem_ball_self (half_pos hr)⟩,hC,?_⟩
  intro c q hq
  have hχq : χ (e q) = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hq.2)
  have hqU : e q ∈ U := by
    apply hs
    rw [χ.tsupport_eq]
    exact Metric.ball_subset_closedBall ((Metric.ball_subset_ball (half_le_self hr.le)) hq.2)
  have hn := AdjointTensorChartReadout.localReadout_norm_oldCFC S.bundle S.adjoint S.metricData.metric
    a bF ASDDomains.coefficientBasis c.val.val (e q) hqU
  rw [e.left_inv hq.1] at hn
  have hb := hCb c (e q) hχq
  rw [← ofReal_norm,hn] at hb
  simpa only [ofReal_norm] using hb

#print axioms same_original_raw_regular_point_has_uniform_core_H4_neighborhood
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_CORE_PHYSICAL_CFC_H4_POINT_BOUND_ON_GENUINE_OPEN_REGULAR_NEIGHBORHOODS_USING_PUBLISHED_LOCAL_FTC_AND_SAME_ORIGINAL_FULL_JET_NORM_NOT_COMPACT_BODY_END_GLOBAL_H4_OR_FINAL_THEOREM_NOT_PASS"
end SameOriginalCoreRegularPointH4

section SameOriginalCoreCompactBodyH4

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1500000 in
theorem same_original_raw_compact_regular_set_has_uniform_core_H4_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degree k : ℕ), 4 ≤ k →
    ∀ Q : Set (ASDGeometry.Complement S.completion), IsCompact Q →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        ∀ (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint degree k)
          (q : ASDGeometry.Complement S.completion), q ∈ Q →
          ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
            ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (a.val.val q)‖ₑ ≤
            C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas
              S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k a‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro degree k hk Q hQ
  have hlocal (q : ASDGeometry.Complement S.completion) :=
    same_original_raw_regular_point_has_uniform_core_H4_neighborhood S hS degree k hk q
  choose V C h using hlocal
  have hcover : Q ⊆ ⋃ q, V q := by
    intro q hq
    exact Set.mem_iUnion.mpr ⟨q,(h q).2.1⟩
  obtain ⟨t,ht⟩ := hQ.elim_finite_subcover V (fun q => (h q).1) hcover
  refine ⟨∑ q ∈ t, C q,ENNReal.sum_ne_top.mpr (fun q hq => (h q).2.2.1),?_⟩
  intro a q hq
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (ht hq)
  obtain ⟨hxt,hqx⟩ := Set.mem_iUnion.mp hx
  apply ((h x).2.2.2 a q hqx).trans
  gcongr
  exact Finset.single_le_sum (fun y hy => (show 0 ≤ C y from zero_le)) hxt

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1800000 in
/-- This includes all points arbitrarily close to the actual compact-body
axis. The constant is chosen before the original core, using the same norm. -/
theorem same_original_raw_compact_body_has_uniform_core_H4_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree k : ℕ), 4 ≤ k → ∀ T : ℝ,
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        ∀ (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint degree k)
          (q : ASDGeometry.Complement S.completion), q.val ∈ originalCompletionCompactBody disk T →
          ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
            ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (a.val.val q)‖ₑ ≤
            C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas
              S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k a‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro q0 degree k hk T
  obtain ⟨V,A,hV,hA,haxis,hQ,hAb⟩ :=
    same_original_raw_compact_body_axis_has_uniform_core_H4_neighborhood S hS q0 degree T
  obtain ⟨B,hB,hBb⟩ := same_original_raw_compact_regular_set_has_uniform_core_H4_bound S hS degree k hk
    ((fun q : ASDGeometry.Complement S.completion => q.val) ⁻¹' (originalCompletionCompactBody disk T \ V)) hQ
  refine ⟨A+B,ENNReal.add_ne_top.mpr ⟨hA,hB⟩,?_⟩
  intro a q hq
  by_cases hqV : q.val ∈ V
  · apply (hAb k hk a q hqV).trans
    gcongr
    exact le_add_right le_rfl
  · have hqQ : q ∈ (fun q : ASDGeometry.Complement S.completion => q.val) ⁻¹'
        (originalCompletionCompactBody disk T \ V) := ⟨hq,hqV⟩
    apply (hBb a q hqQ).trans
    gcongr
    exact le_add_left le_rfl

#print axioms same_original_raw_compact_body_has_uniform_core_H4_bound
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_COMPACT_BODY_INCLUDING_ARBITRARILY_NEAR_ACTUAL_AXIS_HAS_UNIFORM_PHYSICAL_CORE_H4_POINT_BOUND_BY_SAME_ACTUAL_FULL_JET_NORM_NOT_BOTH_END_GLOBAL_BOUND_OR_FINAL_THEOREM_NOT_PASS"
end SameOriginalCoreCompactBodyH4

end KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
