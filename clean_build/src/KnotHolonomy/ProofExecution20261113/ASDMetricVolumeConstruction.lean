import KnotHolonomy.ProofExecution20261113.AdjointCoordinateDensity
import KnotHolonomy.ProofExecution20261113.MetricVolumeChartRestriction
import KnotHolonomy.ProofExecution20261113.CountableBorelPatch
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold Module MeasureTheory TopologicalSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open scoped BigOperators Topology ContDiff Manifold Matrix ENNReal

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:BEGIN:NOT_PASS"; err.flush
namespace KnotHolonomy.ProofExecution20261113.ASDMetricVolumeConstruction

/-- Local measure pulled back from the actual chart and its original Gram density. -/
private def chartMeasure {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (g : ASDGeometry.Metric G)
    (a : ASDGeometry.Complement G) : ASDGeometry.VolumeMeasure G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  exact Measure.map (extChartAt (𝓡 4) a).symm
    (((volume : Measure (Model 4)).withDensity
      (fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G g a z))).restrict
        (extChartAt (𝓡 4) a).target)

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:LOCAL_MEASURE:NOT_PASS"; err.flush

/-- A measure is recovered as the sum of its restrictions to the actual Borel cells. -/
private theorem sum_cell_restrictions {X : Type} [MeasurableSpace X]
    (U : ℕ → Set X) (hU : ∀ i, MeasurableSet (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) (μ : Measure X) :
    Measure.sum (fun i => μ.restrict (CountableBorelPatch.cell U i)) = μ := by
  have h := Measure.restrict_iUnion (μ := μ) (CountableBorelPatch.cell_disjoint U)
    (CountableBorelPatch.cell_measurable U hU)
  rw [CountableBorelPatch.cell_union U hcover, Measure.restrict_univ] at h
  exact h.symm

/-- On any fixed test chart, cellwise equality determines the sum of local measures. -/
private theorem sum_cell_agreement {X : Type} [MeasurableSpace X]
    (U : ℕ → Set X) (hU : ∀ i, MeasurableSet (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) (m : ℕ → Measure X) (ν : Measure X)
    (V : Set X) (hV : MeasurableSet V)
    (hcompat : ∀ i, (m i).restrict (CountableBorelPatch.cell U i ∩ V) =
      ν.restrict (CountableBorelPatch.cell U i ∩ V)) :
    (Measure.sum (fun i => (m i).restrict (CountableBorelPatch.cell U i))).restrict V =
      ν.restrict V := by
  rw [Measure.restrict_sum _ hV]
  calc
    Measure.sum (fun i => ((m i).restrict (CountableBorelPatch.cell U i)).restrict V) =
        Measure.sum (fun i => (ν.restrict (CountableBorelPatch.cell U i)).restrict V) := by
          congr 1
          funext i
          rw [Measure.restrict_restrict hV, Measure.restrict_restrict hV]
          simpa [Set.inter_comm] using hcompat i
    _ = (Measure.sum (fun i => ν.restrict (CountableBorelPatch.cell U i))).restrict V :=
      (Measure.restrict_sum _ hV).symm
    _ = ν.restrict V := by rw [sum_cell_restrictions U hU hcover ν]

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:BOREL_GLUE:NOT_PASS"; err.flush

/-- The inverse chart is measurable for the actual target-restricted measure. -/
private theorem chart_inverse_aemeasurable {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (a : ASDGeometry.Complement G)
    (ν : Measure (Model 4)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    AEMeasurable (extChartAt (𝓡 4) a).symm
      (ν.restrict (extChartAt (𝓡 4) a).target) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  exact (continuousOn_extChartAt_symm (I := 𝓡 4) a).aemeasurable
    (isOpen_extChartAt_target a).measurableSet

/-- Pushing the target-restricted coordinate measure back through the chart recovers it. -/
private theorem chart_inverse_pushforward {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (a : ASDGeometry.Complement G)
    (ν : Measure (Model 4)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    Measure.map (extChartAt (𝓡 4) a)
      (Measure.map (extChartAt (𝓡 4) a).symm
        (ν.restrict (extChartAt (𝓡 4) a).target)) =
      ν.restrict (extChartAt (𝓡 4) a).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  let e := extChartAt (𝓡 4) a
  let σ := ν.restrict e.target
  have hs : AEMeasurable e.symm σ := chart_inverse_aemeasurable a ν
  have hsupport : ∀ᵐ x ∂Measure.map e.symm σ, x ∈ e.source := by
    have hm : MeasurableSet e.source := by
      change MeasurableSet (extChartAt (𝓡 4) a).source
      exact (isOpen_extChartAt_source a).measurableSet
    apply (ae_map_iff hs (p := fun x => x ∈ e.source) hm).2
    filter_upwards [ae_restrict_mem (isOpen_extChartAt_target (I := 𝓡 4) a).measurableSet] with z hz
    exact e.map_target hz
  have he : AEMeasurable e (Measure.map e.symm σ) := by
    have h := MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a
      (Measure.map e.symm σ)
    rw [Measure.restrict_eq_self_of_ae_mem hsupport] at h
    exact h
  change Measure.map e (Measure.map e.symm σ) = σ
  rw [AEMeasurable.map_map_of_aemeasurable he hs]
  calc
    Measure.map (e ∘ e.symm) σ = Measure.map id σ := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem (isOpen_extChartAt_target (I := 𝓡 4) a).measurableSet] with z hz
      exact e.right_inv hz
    _ = σ := Measure.map_id

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:CHART_INVERSE:NOT_PASS"; err.flush

/-- Choose a countable subcover without requiring the base space to be inhabited. -/
private theorem exists_chart_centers {X : Type} [TopologicalSpace X]
    [SecondCountableTopology X] (U : X → Set X)
    (hopen : ∀ x, IsOpen (U x)) (hself : ∀ x, x ∈ U x) :
    ∃ s : Set X, s.Countable ∧ (Set.univ : Set X) ⊆ ⋃ x ∈ s, U x := by
  apply isLindelof_univ.elim_countable_subcover U hopen
  intro x hx
  exact Set.mem_iUnion.mpr ⟨x, hself x⟩

private def selectedCenters {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (U : X → Set X) (hopen : ∀ x, IsOpen (U x)) (hself : ∀ x, x ∈ U x) : Set X :=
  Classical.choose (exists_chart_centers U hopen hself)

private theorem selectedCenters_countable {X : Type} [TopologicalSpace X]
    [SecondCountableTopology X] (U : X → Set X)
    (hopen : ∀ x, IsOpen (U x)) (hself : ∀ x, x ∈ U x) :
    (selectedCenters U hopen hself).Countable :=
  (Classical.choose_spec (exists_chart_centers U hopen hself)).1

private def chartCenter {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (U : X → Set X) (hopen : ∀ x, IsOpen (U x)) (hself : ∀ x, x ∈ U x)
    (n : ℕ) : Option X :=
  Option.map Subtype.val (@Encodable.decode (selectedCenters U hopen hself)
    (selectedCenters_countable U hopen hself).toEncodable n)

private def chartPatch {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (U : X → Set X) (hopen : ∀ x, IsOpen (U x)) (hself : ∀ x, x ∈ U x)
    (n : ℕ) : Set X :=
  match chartCenter U hopen hself n with
  | none => ∅
  | some x => U x

private theorem chartPatch_open {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (U : X → Set X) (hopen : ∀ x, IsOpen (U x)) (hself : ∀ x, x ∈ U x)
    (n : ℕ) : IsOpen (chartPatch U hopen hself n) := by
  unfold chartPatch
  split
  · exact isOpen_empty
  · exact hopen _

private theorem chartPatch_cover {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (U : X → Set X) (hopen : ∀ x, IsOpen (U x)) (hself : ∀ x, x ∈ U x)
    (x : X) : ∃ n, x ∈ chartPatch U hopen hself n := by
  have hc := (Classical.choose_spec (exists_chart_centers U hopen hself)).2 (Set.mem_univ x)
  rcases Set.mem_iUnion.mp hc with ⟨p, hp⟩
  rcases Set.mem_iUnion.mp hp with ⟨hps, hpx⟩
  let e := (selectedCenters_countable U hopen hself).toEncodable
  let q : selectedCenters U hopen hself := ⟨p, hps⟩
  refine ⟨@Encodable.encode _ e q, ?_⟩
  have hn : chartCenter U hopen hself (@Encodable.encode _ e q) = some p := by
    change Option.map Subtype.val (@Encodable.decode _ e (@Encodable.encode _ e q)) = some p
    rw [Encodable.encodek]
    rfl
  simpa [chartPatch, hn] using hpx

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:COUNTABLE_COVER:NOT_PASS"; err.flush

/-- The chart pushforward remembers the whole restriction to its source. -/
private theorem chart_pullback_pushforward {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (a : ASDGeometry.Complement G)
    (μ : ASDGeometry.VolumeMeasure G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    Measure.map (extChartAt (𝓡 4) a).symm
      (Measure.map (extChartAt (𝓡 4) a)
        (μ.restrict (extChartAt (𝓡 4) a).source)) =
      μ.restrict (extChartAt (𝓡 4) a).source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  let e := extChartAt (𝓡 4) a
  let σ := μ.restrict e.source
  have he : AEMeasurable e σ :=
    MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ
  have hsupport : ∀ᵐ z ∂Measure.map e σ, z ∈ e.target := by
    have hm : MeasurableSet e.target := by
      change MeasurableSet (extChartAt (𝓡 4) a).target
      exact (isOpen_extChartAt_target a).measurableSet
    apply (ae_map_iff he (p := fun x => x ∈ e.target) hm).2
    filter_upwards [ae_restrict_mem (isOpen_extChartAt_source (I := 𝓡 4) a).measurableSet] with x hx
    exact e.map_source hx
  have hs : AEMeasurable e.symm (Measure.map e σ) := by
    have h := chart_inverse_aemeasurable a (Measure.map e σ)
    rw [Measure.restrict_eq_self_of_ae_mem hsupport] at h
    exact h
  change Measure.map e.symm (Measure.map e σ) = σ
  rw [AEMeasurable.map_map_of_aemeasurable hs he]
  calc
    Measure.map (e.symm ∘ e) σ = Measure.map id σ := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem (isOpen_extChartAt_source (I := 𝓡 4) a).measurableSet] with x hx
      exact e.left_inv hx
    _ = σ := Measure.map_id

/-- The original chart equalities imply equality on every original chart source. -/
private theorem original_chart_restrictions_equal {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (g : ASDGeometry.Metric G)
    (μ₁ μ₂ : ASDGeometry.VolumeMeasure G)
    (h₁ : ASDGeometry.MetricVolumeCondition G g μ₁)
    (h₂ : ASDGeometry.MetricVolumeCondition G g μ₂) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ a : ASDGeometry.Complement G,
      μ₁.restrict (extChartAt (𝓡 4) a).source =
        μ₂.restrict (extChartAt (𝓡 4) a).source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro a
  calc
    μ₁.restrict (extChartAt (𝓡 4) a).source =
        Measure.map (extChartAt (𝓡 4) a).symm
          (Measure.map (extChartAt (𝓡 4) a)
            (μ₁.restrict (extChartAt (𝓡 4) a).source)) :=
      (chart_pullback_pushforward a μ₁).symm
    _ = Measure.map (extChartAt (𝓡 4) a).symm
          (Measure.map (extChartAt (𝓡 4) a)
            (μ₂.restrict (extChartAt (𝓡 4) a).source)) := by
      rw [h₁ a, h₂ a]
    _ = μ₂.restrict (extChartAt (𝓡 4) a).source :=
      chart_pullback_pushforward a μ₂

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:CHART_UNIQUENESS:NOT_PASS"; err.flush

theorem metricVolume_unique :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (μ₁ μ₂ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ₁ → ASDGeometry.MetricVolumeCondition G g μ₂ → μ₁ = μ₂ := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g μ₁ μ₂ h₁ h₂
  let U : ASDGeometry.Complement G → Set (ASDGeometry.Complement G) :=
    fun a => (extChartAt (𝓡 4) a).source
  have ho : ∀ a, IsOpen (U a) := fun a => isOpen_extChartAt_source a
  have hs : ∀ a, a ∈ U a := fun a => mem_extChartAt_source a
  let P := chartPatch U ho hs
  have hP : ∀ i, MeasurableSet (P i) := fun i => (chartPatch_open U ho hs i).measurableSet
  have hcover : ∀ x, ∃ i, x ∈ P i := chartPatch_cover U ho hs
  have hlocal := original_chart_restrictions_equal g μ₁ μ₂ h₁ h₂
  have hcell : ∀ i, μ₁.restrict (CountableBorelPatch.cell P i) =
      μ₂.restrict (CountableBorelPatch.cell P i) := by
    intro i
    have hsub : CountableBorelPatch.cell P i ⊆ P i := CountableBorelPatch.cell_subset P i
    cases hc : chartCenter U ho hs i with
    | none =>
      have hp : P i = ∅ := by simp [P, chartPatch, hc]
      have hempty : CountableBorelPatch.cell P i = ∅ := Set.subset_empty_iff.mp (hp ▸ hsub)
      simp [hempty]
    | some a =>
      have hp : P i = U a := by simp [P, chartPatch, hc]
      have hsub' : CountableBorelPatch.cell P i ⊆ (extChartAt (𝓡 4) a).source := by
        simpa [hp, U] using hsub
      have h := congrArg (fun ν : Measure (ASDGeometry.Complement G) =>
        ν.restrict (CountableBorelPatch.cell P i)) (hlocal a)
      simpa only [Measure.restrict_restrict_of_subset hsub'] using h
  calc
    μ₁ = Measure.sum (fun i => μ₁.restrict (CountableBorelPatch.cell P i)) :=
      (sum_cell_restrictions P hP hcover μ₁).symm
    _ = Measure.sum (fun i => μ₂.restrict (CountableBorelPatch.cell P i)) := by
      congr 1
      funext i
      exact hcell i
    _ = μ₂ := sum_cell_restrictions P hP hcover μ₂

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:UNIQUE:NOT_PASS"; err.flush

/-- Actual transition domain in the b-coordinate model. -/
private def chartOverlap {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (a b : M) : Set (Model 4) :=
  (extChartAt (𝓡 4) b).target ∩
    (extChartAt (𝓡 4) b).symm ⁻¹' (extChartAt (𝓡 4) a).source

private theorem chartOverlap_open {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (a b : M) : IsOpen (chartOverlap a b) := by
  exact (continuousOn_extChartAt_symm (I := 𝓡 4) b).isOpen_inter_preimage
    (isOpen_extChartAt_target b) (isOpen_extChartAt_source a)

/-- The actual coordinate change is smooth on the genuine overlap. -/
private theorem chartTransition_smooth {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M] (a b : M) :
    ContDiffOn ℝ ∞ ((extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm)
      (chartOverlap a b) := by
  have ha : ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ (extChartAt (𝓡 4) a)
      (extChartAt (𝓡 4) a).source := by
    simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := 𝓡 4) (x := a))
  have hb : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ (extChartAt (𝓡 4) b).symm
      (chartOverlap a b) :=
    (contMDiffOn_extChartAt_symm b).mono inter_subset_left
  apply ContMDiffOn.contDiffOn
  exact ha.comp hb (fun z hz => hz.2)

private theorem chartTransition_injOn {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] (a b : M) :
    InjOn ((extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm)
      (chartOverlap a b) := by
  intro x hx y hy hxy
  have hxy' : (extChartAt (𝓡 4) b).symm x = (extChartAt (𝓡 4) b).symm y :=
    (extChartAt (𝓡 4) a).injOn hx.2 hy.2 hxy
  have h := congrArg (extChartAt (𝓡 4) b) hxy'
  simpa only [(extChartAt (𝓡 4) b).right_inv hx.1,
    (extChartAt (𝓡 4) b).right_inv hy.1] using h

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:TRANSITION_DOMAIN:NOT_PASS"; err.flush

/-- Outside the actual chart target the density is set to zero for measurability only. -/
private def extendedDensity {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (g : ASDGeometry.Metric G)
    (a : ASDGeometry.Complement G) : Model 4 → ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  exact (extChartAt (𝓡 4) a).target.piecewise (AdjointCoordinateDensity.density G g a) 0

private theorem extendedDensity_measurable {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (g : ASDGeometry.Metric G)
    (a : ASDGeometry.Complement G) : Measurable (extendedDensity G g a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  classical
  unfold extendedDensity
  exact (AdjointCoordinateDensity.density_contDiffOn g a).continuousOn.measurable_piecewise
    continuous_zero.continuousOn (isOpen_extChartAt_target a).measurableSet

private theorem extendedDensity_target_measure {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (g : ASDGeometry.Metric G)
    (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ((volume : Measure (Model 4)).withDensity
      (fun z => ENNReal.ofReal (extendedDensity G g a z))).restrict
        (extChartAt (𝓡 4) a).target =
    ((volume : Measure (Model 4)).withDensity
      (fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G g a z))).restrict
        (extChartAt (𝓡 4) a).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  rw [MeasureTheory.restrict_withDensity (isOpen_extChartAt_target a).measurableSet,
    MeasureTheory.restrict_withDensity (isOpen_extChartAt_target (I := 𝓡 4) a).measurableSet]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (isOpen_extChartAt_target (I := 𝓡 4) a).measurableSet] with z hz
  change ENNReal.ofReal ((extChartAt (𝓡 4) a).target.piecewise
    (AdjointCoordinateDensity.density G g a) 0 z) = _
  rw [Set.piecewise_eq_of_mem _ _ _ hz]

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:EXTENDED_DENSITY:NOT_PASS"; err.flush

/-- The determinant and square-root normalization require no invertibility assumption. -/
private theorem gram_sqrt_covariance (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    Real.sqrt ((A.transpose * B * A).det) = |A.det| * Real.sqrt B.det := by
  have hd : (A.transpose * B * A).det = A.det ^ 2 * B.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [hd, Real.sqrt_mul (sq_nonneg A.det), Real.sqrt_sq_eq_abs]

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:GRAM_ALGEBRA:NOT_PASS"; err.flush

/-- Actual change of variables on every measurable subregion of the chart overlap. -/
private theorem chartTransition_jacobian {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M] (a b : M)
    (s : Set (Model 4)) (hs : MeasurableSet s) (hsub : s ⊆ chartOverlap a b)
    (w : Model 4 → ℝ≥0∞) :
    (∫⁻ x in ((extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm) '' s,
      w x ∂(volume : Measure (Model 4))) =
    ∫⁻ x in s,
      ENNReal.ofReal |(fderiv ℝ ((extChartAt (𝓡 4) a) ∘
        (extChartAt (𝓡 4) b).symm) x).det| *
      w (((extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm) x)
        ∂(volume : Measure (Model 4)) := by
  have hderiv : ∀ x ∈ s, HasFDerivWithinAt
      ((extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm)
      (fderiv ℝ ((extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm) x) s x := by
    intro x hx
    have hd := ((chartTransition_smooth a b).differentiableOn (by simp))
      |>.differentiableAt ((chartOverlap_open a b).mem_nhds (hsub hx))
    exact hd.hasFDerivAt.hasFDerivWithinAt
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (Model 4)) hs hderiv ((chartTransition_injOn a b).mono hsub) w

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:JACOBIAN:NOT_PASS"; err.flush

/-- Actual disjoint-cell sum of the original coordinate Gram measures. -/
private def patchedChartMeasure {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (g : ASDGeometry.Metric G) : ASDGeometry.VolumeMeasure G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let U : ASDGeometry.Complement G → Set (ASDGeometry.Complement G) :=
    fun a => (extChartAt (𝓡 4) a).source
  have ho : ∀ a, IsOpen (U a) := fun a => isOpen_extChartAt_source a
  have hs : ∀ a, a ∈ U a := fun a => mem_extChartAt_source a
  let P := chartPatch U ho hs
  let m : ℕ → ASDGeometry.VolumeMeasure G := fun i =>
    match chartCenter U ho hs i with
    | none => 0
    | some a => chartMeasure G g a
  exact Measure.sum (fun i => (m i).restrict (CountableBorelPatch.cell P i))

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:PATCHED_MEASURE:NOT_PASS"; err.flush

/-- Each actual local measure gives exactly the original density in its own chart. -/
private theorem chartMeasure_spec {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (g : ASDGeometry.Metric G)
    (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    Measure.map (extChartAt (𝓡 4) a)
      ((chartMeasure G g a).restrict (extChartAt (𝓡 4) a).source) =
    ((volume : Measure (Model 4)).withDensity
      (fun z => ENNReal.ofReal (Real.sqrt (ASDGeometry.chartMetricGram G g a z).det))).restrict
      (extChartAt (𝓡 4) a).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  let e := extChartAt (𝓡 4) a
  let ν := (volume : Measure (Model 4)).withDensity
    (fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G g a z))
  have hs : AEMeasurable e.symm (ν.restrict e.target) := chart_inverse_aemeasurable a ν
  have hsupport : ∀ᵐ x ∂Measure.map e.symm (ν.restrict e.target), x ∈ e.source := by
    have hm : MeasurableSet e.source := by
      change MeasurableSet (extChartAt (𝓡 4) a).source
      exact (isOpen_extChartAt_source a).measurableSet
    apply (ae_map_iff hs (p := fun x => x ∈ e.source) hm).2
    filter_upwards [ae_restrict_mem (isOpen_extChartAt_target (I := 𝓡 4) a).measurableSet] with z hz
    exact e.map_target hz
  change Measure.map e ((Measure.map e.symm (ν.restrict e.target)).restrict e.source) = _
  rw [Measure.restrict_eq_self_of_ae_mem hsupport, chart_inverse_pushforward a ν]
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:LOCAL_SPEC:NOT_PASS"; err.flush

/-- Once the actual overlaps agree, the constructed cell sum restricts to each local measure. -/
private theorem patchedChartMeasure_restrict_of_compat {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
    (hcompat : letI := G.ambientCharts; letI := G.ambientManifold;
      letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
      ∀ b : ASDGeometry.Complement G,
        (chartMeasure G g b).restrict
            ((extChartAt (𝓡 4) b).source ∩ (extChartAt (𝓡 4) a).source) =
          (chartMeasure G g a).restrict
            ((extChartAt (𝓡 4) b).source ∩ (extChartAt (𝓡 4) a).source)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    (patchedChartMeasure G g).restrict (extChartAt (𝓡 4) a).source =
      (chartMeasure G g a).restrict (extChartAt (𝓡 4) a).source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  let U : ASDGeometry.Complement G → Set (ASDGeometry.Complement G) :=
    fun b => (extChartAt (𝓡 4) b).source
  have ho : ∀ b, IsOpen (U b) := fun b => isOpen_extChartAt_source b
  have hs : ∀ b, b ∈ U b := fun b => mem_extChartAt_source b
  let P := chartPatch U ho hs
  let m : ℕ → ASDGeometry.VolumeMeasure G := fun i =>
    match chartCenter U ho hs i with
    | none => 0
    | some b => chartMeasure G g b
  have hP : ∀ i, MeasurableSet (P i) := fun i => (chartPatch_open U ho hs i).measurableSet
  have hc : ∀ x, ∃ i, x ∈ P i := chartPatch_cover U ho hs
  have hcell : ∀ i, (m i).restrict (CountableBorelPatch.cell P i ∩ U a) =
      (chartMeasure G g a).restrict (CountableBorelPatch.cell P i ∩ U a) := by
    intro i
    have hsub : CountableBorelPatch.cell P i ⊆ P i := CountableBorelPatch.cell_subset P i
    cases he : chartCenter U ho hs i with
    | none =>
      have hp : P i = ∅ := by simp [P, chartPatch, he]
      have hempty : CountableBorelPatch.cell P i = ∅ := Set.subset_empty_iff.mp (hp ▸ hsub)
      simp [hempty]
    | some b =>
      have hp : P i = U b := by simp [P, chartPatch, he]
      have hsub' : CountableBorelPatch.cell P i ∩ U a ⊆ U b ∩ U a := by
        intro x hx
        exact ⟨hp ▸ hsub hx.1, hx.2⟩
      have h := congrArg (fun ν : Measure (ASDGeometry.Complement G) =>
        ν.restrict (CountableBorelPatch.cell P i ∩ U a)) (hcompat b)
      change ((chartMeasure G g b).restrict (U b ∩ U a)).restrict
          (CountableBorelPatch.cell P i ∩ U a) =
        ((chartMeasure G g a).restrict (U b ∩ U a)).restrict
          (CountableBorelPatch.cell P i ∩ U a) at h
      rw [Measure.restrict_restrict_of_subset hsub',
        Measure.restrict_restrict_of_subset hsub'] at h
      simpa [m, he] using h
  change (Measure.sum (fun i => (m i).restrict (CountableBorelPatch.cell P i))).restrict (U a) = _
  exact sum_cell_agreement P hP hc m (chartMeasure G g a) (U a) (ho a).measurableSet hcell

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:PATCH_RESTRICT:NOT_PASS"; err.flush

/-- Internal consumer of the actual chart-overlap compatibility obligation. -/
private theorem volumeGoal_of_chart_compat {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (g : ASDGeometry.Metric G)
    (hcompat : letI := G.ambientCharts; letI := G.ambientManifold;
      letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
      ∀ a b : ASDGeometry.Complement G,
        (chartMeasure G g b).restrict
            ((extChartAt (𝓡 4) b).source ∩ (extChartAt (𝓡 4) a).source) =
          (chartMeasure G g a).restrict
            ((extChartAt (𝓡 4) b).source ∩ (extChartAt (𝓡 4) a).source)) :
    ASDGeometry.VolumeGoal G g := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  refine ⟨patchedChartMeasure G g, ?_⟩
  intro a
  rw [patchedChartMeasure_restrict_of_compat g a (hcompat a)]
  exact chartMeasure_spec g a

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:EXISTENCE_CONSUMER:NOT_PASS"; err.flush

/-- Bilinearity gives the Gram matrix change once both frames live in the same tangent fiber. -/
private theorem gram_matrix_of_frame_change {V : Type} [TopologicalSpace V]
    [AddCommGroup V] [Module ℝ V] (T : V →L[ℝ] V →L[ℝ] ℝ)
    (ea eb : Fin 4 → V) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hframe : ∀ i, eb i = ∑ k, A k i • ea k) :
    Matrix.of (fun i j => T (eb i) (eb j)) =
      A.transpose * Matrix.of (fun i j => T (ea i) (ea j)) * A := by
  classical
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  simp only [hframe, map_sum, map_smul,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  ring

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:FRAME_GRAM_ALGEBRA:NOT_PASS"; err.flush

/-- The inverse charts agree after the actual transition on an open neighborhood. -/
private theorem inverseChart_transition_eventually {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] (a b : M) (z : Model 4) (hz : z ∈ chartOverlap a b) :
    (fun w => (extChartAt (𝓡 4) a).symm
      ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm w)))
      =ᶠ[𝓝 z] (extChartAt (𝓡 4) b).symm := by
  filter_upwards [(chartOverlap_open a b).mem_nhds hz] with w hw
  exact (extChartAt (𝓡 4) a).left_inv hw.2

/-- Chain rule at the real coordinate transition, retaining the tangent-space identifications. -/
private theorem inverseChart_transition_deriv {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (a b : M) (z : Model 4) (hz : z ∈ chartOverlap a b)
    (v : TangentSpace 𝓘(ℝ, Model 4) z) :
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) b).symm z) v =
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm
      ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm z)))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
          ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm z))).symm
        (fderiv ℝ ((extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm) z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z) v))) := by
  let τ : Model 4 → Model 4 := (extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm
  have htarget : τ z ∈ (extChartAt (𝓡 4) a).target :=
    (extChartAt (𝓡 4) a).map_source hz.2
  have ha : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4)
      (extChartAt (𝓡 4) a).symm (τ z) :=
    (mdifferentiableOn_extChartAt_symm (I := 𝓡 4) (x := a) _ htarget).mdifferentiableAt
      ((isOpen_extChartAt_target a).mem_nhds htarget)
  have ht : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) τ z := by
    exact (((chartTransition_smooth a b).differentiableOn (by simp)).differentiableAt
      ((chartOverlap_open a b).mem_nhds hz)).mdifferentiableAt
  have hcomp : mfderiv 𝓘(ℝ, Model 4) (𝓡 4)
      ((extChartAt (𝓡 4) a).symm ∘ τ) z =
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm (τ z)).comp
        (mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) τ z) := mfderiv_comp z ha ht
  have heq := (inverseChart_transition_eventually a b z hz).mfderiv_eq
    (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4)
  change mfderiv 𝓘(ℝ, Model 4) (𝓡 4)
      ((extChartAt (𝓡 4) a).symm ∘ τ) z = _ at heq
  rw [hcomp] at heq
  have hv := congrArg (fun L => L v) heq
  simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv] at hv
  simpa [τ, tangentSpaceCast, NormedSpace.fromTangentSpace, tangentSpaceCastModel] using hv.symm

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:FRAME_TRANSPORT:NOT_PASS"; err.flush

/-- Columns of the actual transition derivative transport the original chart frames. -/
private theorem chartFrame_transition {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (a b : M) (z : Model 4) (hz : z ∈ chartOverlap a b) (i : Fin 4) :
    chartFrame b z i = ∑ k : Fin 4,
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.repr
        (fderiv ℝ ((extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i)) k) •
      chartFrame a ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm z)) k := by
  let τ : Model 4 → Model 4 := (extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let D := fderiv ℝ τ z
  let L := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm (τ z)
  let c := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (τ z)).symm
  have hrep := B.sum_repr (D (B i))
  have hv := congrArg (fun w : Model 4 => L (c w)) hrep
  simp only [map_sum, map_smul] at hv
  have ht := inverseChart_transition_deriv a b z hz
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (B i))
  simpa [chartFrame, τ, B, D, L, c] using ht.trans hv.symm

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:FRAME_COLUMNS:NOT_PASS"; err.flush

/-- The original Gram matrices transform by the real transition derivative matrix. -/
private theorem chartGram_transition {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (a b : M) (z : Model 4) (hz : z ∈ chartOverlap a b) :
    let τ := (extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm
    let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let A := LinearMap.toMatrix B B (fderiv ℝ τ z).toLinearMap
    CovariantSobolev.chartMetric g b z = A.transpose *
      CovariantSobolev.chartMetric g a (τ z) * A := by
  let τ : Model 4 → Model 4 := (extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let A := LinearMap.toMatrix B B (fderiv ℝ τ z).toLinearMap
  have hq : (extChartAt (𝓡 4) a).symm (τ z) = (extChartAt (𝓡 4) b).symm z :=
    (extChartAt (𝓡 4) a).left_inv hz.2
  have hf : ∀ i, chartFrame b z i = ∑ k, A k i • chartFrame a (τ z) k := by
    intro i
    simpa [A, B, τ, LinearMap.toMatrix_apply] using chartFrame_transition a b z hz i
  have hg := gram_matrix_of_frame_change (g.tensor ((extChartAt (𝓡 4) b).symm z))
    (fun i => chartFrame a (τ z) i) (fun i => chartFrame b z i) A hf
  have hleft : CovariantSobolev.chartMetric g b z =
      Matrix.of (fun i j => g.tensor ((extChartAt (𝓡 4) b).symm z)
        (chartFrame b z i) (chartFrame b z j)) := by
    apply Matrix.ext
    intro i j
    rfl
  have hright : CovariantSobolev.chartMetric g a (τ z) =
      Matrix.of (fun i j => g.tensor ((extChartAt (𝓡 4) b).symm z)
        (chartFrame a (τ z) i) (chartFrame a (τ z) j)) := by
    apply Matrix.ext
    intro i j
    change g.tensor ((extChartAt (𝓡 4) a).symm (τ z))
      (chartFrame a (τ z) i) (chartFrame a (τ z) j) = _
    rw [hq]
    exact (Matrix.of_apply _ _ _).symm
  change CovariantSobolev.chartMetric g b z = A.transpose *
    CovariantSobolev.chartMetric g a (τ z) * A
  rw [hleft, hright]
  exact hg

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:ACTUAL_GRAM_TRANSITION:NOT_PASS"; err.flush

/-- The actual original density transforms with the absolute Jacobian. -/
private theorem density_transition {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (g : ASDGeometry.Metric G)
    (a b : ASDGeometry.Complement G) (z : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    z ∈ chartOverlap a b →
    AdjointCoordinateDensity.density G g b z =
      |(fderiv ℝ ((extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm) z).det| *
        AdjointCoordinateDensity.density G g a
          ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm z)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hz
  let τ : Model 4 → Model 4 := (extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let A := LinearMap.toMatrix B B (fderiv ℝ τ z).toLinearMap
  change Real.sqrt ((CovariantSobolev.chartMetric g b z).det) =
    |(fderiv ℝ τ z).det| * Real.sqrt ((CovariantSobolev.chartMetric g a (τ z)).det)
  rw [chartGram_transition g a b z hz, gram_sqrt_covariance]
  simp only [LinearMap.det_toMatrix]
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:DENSITY_TRANSITION:NOT_PASS"; err.flush

/-- The actual Jacobian formula with the two original Gram densities inserted. -/
private theorem chartTransition_density_integral {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (g : ASDGeometry.Metric G)
    (a b : ASDGeometry.Complement G) (s : Set (Model 4)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    MeasurableSet s → s ⊆ chartOverlap a b →
    (∫⁻ x in ((extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm) '' s,
      ENNReal.ofReal (AdjointCoordinateDensity.density G g a x)
        ∂(volume : Measure (Model 4))) =
    ∫⁻ x in s, ENNReal.ofReal (AdjointCoordinateDensity.density G g b x)
      ∂(volume : Measure (Model 4)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hs hsub
  rw [chartTransition_jacobian a b s hs hsub
    (fun x => ENNReal.ofReal (AdjointCoordinateDensity.density G g a x))]
  apply setLIntegral_congr_fun hs
  intro x hx
  dsimp only
  rw [density_transition g a b x (hsub hx), ENNReal.ofReal_mul (abs_nonneg _)]
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:WEIGHTED_JACOBIAN:NOT_PASS"; err.flush

/-- Coordinate representation of a Borel test set inside the two actual chart sources. -/
private def chartTest {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (a b : M) (t : Set M) : Set (Model 4) :=
  (extChartAt (𝓡 4) b).target ∩
    (extChartAt (𝓡 4) b).symm ⁻¹' (t ∩ (extChartAt (𝓡 4) a).source)

private theorem chartTest_subset_overlap {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] (a b : M) (t : Set M) :
    chartTest a b t ⊆ chartOverlap a b := by
  intro z hz
  exact ⟨hz.1, hz.2.2⟩

private theorem chartTest_measurable {M : Type} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [ChartedSpace (Model 4) M]
    (a b : M) (t : Set M) (ht : MeasurableSet t) : MeasurableSet (chartTest a b t) := by
  classical
  let e := extChartAt (𝓡 4) b
  let F : Model 4 → M := e.target.piecewise e.symm (fun _ => b)
  have hF : Measurable F :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) b).measurable_piecewise
      continuous_const.continuousOn (isOpen_extChartAt_target b).measurableSet
  have heq : chartTest a b t = e.target ∩ F ⁻¹' (t ∩ (extChartAt (𝓡 4) a).source) := by
    ext z
    change (z ∈ e.target ∧ e.symm z ∈ t ∩ (extChartAt (𝓡 4) a).source) ↔
      (z ∈ e.target ∧ F z ∈ t ∩ (extChartAt (𝓡 4) a).source)
    constructor
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      have hp : F z = e.symm z := Set.piecewise_eq_of_mem _ _ _ hz
      rw [hp]
      exact h
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      have hp : F z = e.symm z := Set.piecewise_eq_of_mem _ _ _ hz
      rw [hp] at h
      exact h
  rw [heq]
  exact (isOpen_extChartAt_target b).measurableSet.inter
    (hF (ht.inter (isOpen_extChartAt_source a).measurableSet))

private theorem chartTransition_image_test {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] (a b : M) (t : Set M) :
    ((extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm) '' chartTest a b t =
      chartTest b a t := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hb := (extChartAt (𝓡 4) b).map_target hw.1
    have ha := (extChartAt (𝓡 4) a).map_source hw.2.2
    refine ⟨ha, ?_⟩
    change (extChartAt (𝓡 4) a).symm
      ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm w)) ∈
        t ∩ (extChartAt (𝓡 4) b).source
    rw [(extChartAt (𝓡 4) a).left_inv hw.2.2]
    exact ⟨hw.2.1, hb⟩
  · intro hz
    let q := (extChartAt (𝓡 4) a).symm z
    let w := (extChartAt (𝓡 4) b) q
    have hq : q ∈ (extChartAt (𝓡 4) b).source := hz.2.2
    have hw : w ∈ (extChartAt (𝓡 4) b).target := (extChartAt (𝓡 4) b).map_source hq
    refine ⟨w, ?_, ?_⟩
    · refine ⟨hw, ?_⟩
      change (extChartAt (𝓡 4) b).symm ((extChartAt (𝓡 4) b) q) ∈
        t ∩ (extChartAt (𝓡 4) a).source
      rw [(extChartAt (𝓡 4) b).left_inv hq]
      exact ⟨hz.2.1, (extChartAt (𝓡 4) a).map_target hz.1⟩
    · simp only [Function.comp_apply, w, (extChartAt (𝓡 4) b).left_inv hq,
        q, (extChartAt (𝓡 4) a).right_inv hz.1]

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:TEST_SET_TRANSPORT:NOT_PASS"; err.flush

/-- A local measure on an overlap is the original density integral over its coordinate test set. -/
private theorem chartMeasure_overlap_apply {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (g : ASDGeometry.Metric G)
    (a b : ASDGeometry.Complement G) (t : Set (ASDGeometry.Complement G)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    MeasurableSet t →
    (chartMeasure G g b).restrict
      ((extChartAt (𝓡 4) b).source ∩ (extChartAt (𝓡 4) a).source) t =
    ∫⁻ z in chartTest a b t, ENNReal.ofReal (AdjointCoordinateDensity.density G g b z)
      ∂(volume : Measure (Model 4)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ht
  let e := extChartAt (𝓡 4) b
  let ν := (volume : Measure (Model 4)).withDensity
    (fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G g b z))
  have haemeas : AEMeasurable e.symm (ν.restrict e.target) := chart_inverse_aemeasurable b ν
  have hset : e.symm ⁻¹' (t ∩ (e.source ∩ (extChartAt (𝓡 4) a).source)) ∩ e.target =
      chartTest a b t := by
    ext z
    constructor
    · rintro ⟨⟨hzt, hzb, hza⟩, htarget⟩
      exact ⟨htarget, hzt, hza⟩
    · rintro ⟨htarget, hzt, hza⟩
      exact ⟨⟨hzt, e.map_target htarget, hza⟩, htarget⟩
  rw [Measure.restrict_apply ht]
  change Measure.map e.symm (ν.restrict e.target)
    (t ∩ (e.source ∩ (extChartAt (𝓡 4) a).source)) = _
  rw [Measure.map_apply_of_aemeasurable haemeas
    (ht.inter ((isOpen_extChartAt_source b).measurableSet.inter
      (isOpen_extChartAt_source a).measurableSet)),
    Measure.restrict_apply' (isOpen_extChartAt_target b).measurableSet, hset]
  exact withDensity_apply _ (chartTest_measurable a b t ht)

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:LOCAL_OVERLAP_APPLY:NOT_PASS"; err.flush

/-- The actual original local Gram measures agree on every two-chart overlap. -/
private theorem chartMeasure_compatible {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (g : ASDGeometry.Metric G)
    (a b : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    (chartMeasure G g b).restrict
        ((extChartAt (𝓡 4) b).source ∩ (extChartAt (𝓡 4) a).source) =
      (chartMeasure G g a).restrict
        ((extChartAt (𝓡 4) b).source ∩ (extChartAt (𝓡 4) a).source) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  ext t ht
  rw [chartMeasure_overlap_apply g a b t ht, Set.inter_comm,
    chartMeasure_overlap_apply g b a t ht]
  have h := chartTransition_density_integral g a b (chartTest a b t)
    (chartTest_measurable a b t ht) (chartTest_subset_overlap a b t)
  rw [chartTransition_image_test] at h
  exact h.symm

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:ACTUAL_COMPATIBILITY:NOT_PASS"; err.flush

theorem volumeGoal :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G), ASDGeometry.VolumeGoal G g := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g
  exact volumeGoal_of_chart_compat g (fun a b => chartMeasure_compatible g a b)

noncomputable def metricVolume {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ (g : ASDGeometry.Metric G), ASDGeometry.VolumeMeasure G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g
  exact Classical.choose (volumeGoal g)

theorem metricVolume_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G), metricVolume G g = Classical.choose (volumeGoal g) := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g
  rfl

theorem metricVolume_spec :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G), ASDGeometry.MetricVolumeCondition G g (metricVolume G g) := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g
  exact Classical.choose_spec (volumeGoal g)

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:FOUR_WHOLE_ONE_DATA:NOT_PASS"; err.flush

-- Complete source draft only; no Lean or kernel validation has been run.

run_cmd do let err ← IO.getStderr; err.putStrLn "B61_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.ASDMetricVolumeConstruction
