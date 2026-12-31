import KnotHolonomy.ProofExecution20261113.EndPositiveJetLimitRecovery
import KnotHolonomy.ProofExecution20261113.PhysicalChartL2Comparison
import KnotHolonomy.ProofExecution20261113.EndTensorChartWeakGreen
import Mathlib.MeasureTheory.Function.L2Space

/-! Draft: original positive gauge jet limits. No declaration here is validated
until the registered strict run succeeds. The chart extension is auxiliary and
never replaces B106's recovered tensor or its Lp representative. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped BigOperators Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113.TensorHSReadout
namespace KnotHolonomy.ProofExecution20261113.PositiveWeakJetLimits
universe u
run_cmd do let e ← IO.getStderr; e.putStrLn "POSITIVE_WEAK_JET:BEGIN:NOT_PASS"; e.flush
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E)

/-- Auxiliary zero extension of the actual chart coefficient of B101's inverse.
It changes neither the Lp representative nor the recovered tensor field. -/
def chartCoefficientExtension :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (f : ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p))
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s), Model 4 → ℝ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p g bF s b f a β l
  classical
  let U := CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
    (V := ASDWeightedGauge.EndFiber E) a
  exact Function.extend (Subtype.val : U → Model 4)
    (fun z => CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b
      (fun q => EndTensorBorelInverse.pointInverse E H g bF q (f q)) a β l z.1)
    (fun _ => 0)

/-- Whole value of the auxiliary extension. -/
theorem chartCoefficientExtension_full_value :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (f : ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p))
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s),
      chartCoefficientExtension E H g bF b f a β l =
        Function.extend (Subtype.val : (CovariantWeakSobolev.chartDomain (n := 4)
          ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a) → Model 4)
          (fun (z : CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a) => CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b
            (fun q => EndTensorBorelInverse.pointInverse E H g bF q (f q)) a β l z.1)
          (fun (_ : Model 4) => 0) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p g bF s b f a β l
  rfl

theorem chartCoefficientExtension_on_domain :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (f : ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p))
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s)
      (z : Model 4), z ∈ CovariantWeakSobolev.chartDomain (n := 4)
        ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a →
      chartCoefficientExtension E H g bF b f a β l z =
        CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b
          (fun q => EndTensorBorelInverse.pointInverse E H g bF q (f q)) a β l z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p g bF s b f a β l z hz
  rw [chartCoefficientExtension_full_value]
  exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩

theorem chartCoefficientExtension_stronglyMeasurable :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (f : ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p)), Measurable f →
      ∀ (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s),
      StronglyMeasurable (chartCoefficientExtension E H g bF b f a β l) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro r p g bF s b f hf a β l
  let U := CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
    (V := ASDWeightedGauge.EndFiber E) a
  have hU : MeasurableSet U := (EndTensorChartWeakGreen.chartDomain_isOpen E H a).measurableSet
  have hfchart := EndTensorBorelInverse.chartCoefficient_measurable E H g bF b f hf a β l
  rw [chartCoefficientExtension_full_value]
  exact (MeasurableEmbedding.subtype_coe hU).stronglyMeasurable_extend
    hfchart.stronglyMeasurable stronglyMeasurable_const

/-- The actual coerced Lp value, including every B106 limit or core Lp,
    is strongly measurable without choosing a replacement representative. -/
theorem chartCoefficientExtension_lp_stronglyMeasurable :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (F : Lp (EuclideanSpace ℝ (Index 4 r p)) 2 μ)
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s),
      StronglyMeasurable (chartCoefficientExtension E H g bF b F a β l) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro r p g μ bF s b F a β l
  exact chartCoefficientExtension_stronglyMeasurable E H g bF b F
    (Lp.stronglyMeasurable F).measurable a β l

/-- The auxiliary extension agrees almost everywhere on every original compact
    chart domain restriction with the unreplaced tensor coefficient. -/
theorem chartCoefficientExtension_ae_restrict :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (f : ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p))
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s)
      (C : Set (Model 4)), IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain (n := 4)
        ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a →
      chartCoefficientExtension E H g bF b f a β l =ᵐ[(volume : Measure (Model 4)).restrict C]
        CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b
          (fun q => EndTensorBorelInverse.pointInverse E H g bF q (f q)) a β l := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p g bF s b f a β l C hC hsub
  filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
  exact chartCoefficientExtension_on_domain E H g bF b f a β l z (hsub hz)

/-- The literal native-chart scalar coefficient as a linear map of the
    fixed B101 array at a single point. -/
def inverseCoefficientLinear :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s)
      (z : Model 4), EuclideanSpace ℝ (Index 4 r p) →ₗ[ℝ] ℝ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p g bF s b a β l z
  let q := (extChartAt (𝓡 4) a).symm z
  let e := trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a
  refine { toFun := ?_, map_add' := ?_, map_smul' := ?_ }
  · exact fun x => b.coord l (e.linearMapAt ℝ q
      (EndTensorBorelInverse.pointInverse E H g bF q x
        (fun j => chartFrame a z (β j))))
  · intro x y
    simp only [map_add, ContinuousMultilinearMap.add_apply]
  · intro t x
    simp only [map_smul, ContinuousMultilinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- The whole array-to-scalar function value of the auxiliary pointwise
    linear map, with the original inverse and original trivialization. -/
theorem inverseCoefficientLinear_full_value :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s)
      (z : Model 4), ⇑(inverseCoefficientLinear E H g bF b a β l z) =
      fun (x : EuclideanSpace ℝ (Index 4 r p)) => b.coord l ((trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).linearMapAt ℝ
        ((extChartAt (𝓡 4) a).symm z)
        (EndTensorBorelInverse.pointInverse E H g bF ((extChartAt (𝓡 4) a).symm z) x
          (fun j => chartFrame a z (β j)))) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p g bF s b a β l z
  rfl

theorem inverseCoefficientLinear_on_domain :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (f : ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p))
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s)
      (z : Model 4), z ∈ CovariantWeakSobolev.chartDomain (n := 4)
        ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a →
      inverseCoefficientLinear E H g bF b a β l z
        (f ((extChartAt (𝓡 4) a).symm z)) =
      CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b
        (fun q => EndTensorBorelInverse.pointInverse E H g bF q (f q)) a β l z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p g bF s b f a β l z hz
  change b.coord l ((trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).linearMapAt ℝ
    ((extChartAt (𝓡 4) a).symm z)
    (EndTensorBorelInverse.pointInverse E H g bF ((extChartAt (𝓡 4) a).symm z)
      (f ((extChartAt (𝓡 4) a).symm z)) (fun j => chartFrame a z (β j)))) = _
  rw [Trivialization.coe_linearMapAt_of_mem _ hz.2]
  rfl

/-- Uniform compact operator bound, obtained from B101 on the finitely many
    constant standard array basis vectors. Its constant is independent of the
    array and hence independent of the sequence index. -/
theorem inverseCoefficientLinear_compact_uniform :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s)
      (C : Set (Model 4)), IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain (n := 4)
        ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ C, ∀ x : EuclideanSpace ℝ (Index 4 r p),
        |inverseCoefficientLinear E H g bF b a β l z x| ≤ M * ‖x‖ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p g bF s b a β l C hC hsub
  classical
  let B := EuclideanSpace.basisFun (Index 4 r p) ℝ
  have hex : ∀ i : Index 4 r p, ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ C,
      |inverseCoefficientLinear E H g bF b a β l z (B i)| ≤ c := by
    intro i
    obtain ⟨c, hc, hb⟩ := EndTensorBorelInverse.chartCoefficient_compact_bound E H g bF b
      (fun _ => B i) a β l C hC hsub
    refine ⟨c, hc, ?_⟩
    intro z hz
    rw [inverseCoefficientLinear_on_domain E H g bF b (fun _ => B i) a β l z (hsub hz)]
    simpa [B] using hb z hz
  choose c hc hb using hex
  refine ⟨∑ i, c i, Finset.sum_nonneg (fun i hi => hc i), ?_⟩
  intro z hz x
  let L := inverseCoefficientLinear E H g bF b a β l z
  calc
    |L x| = |∑ i, (B.repr x i) * L (B i)| := by
      conv_lhs => rw [← B.sum_repr x]
      simp only [map_sum, map_smul, smul_eq_mul]
    _ ≤ ∑ i, |(B.repr x i) * L (B i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖x‖ * c i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      apply mul_le_mul
      · simpa [B, Real.norm_eq_abs] using PiLp.norm_apply_le x i
      · exact hb i z hz
      · exact abs_nonneg _
      · exact norm_nonneg _
    _ = (∑ i, c i) * ‖x‖ := by rw [← Finset.mul_sum]; ring

/-- The same compact constant controls differences of the original chart
    extensions by differences of the actual physical native arrays. -/
theorem chartCoefficientExtension_compact_uniform_difference :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s)
      (C : Set (Model 4)), IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain (n := 4)
        ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (f h : ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p))
        (z : Model 4), z ∈ C → |chartCoefficientExtension E H g bF b f a β l z -
          chartCoefficientExtension E H g bF b h a β l z| ≤
        M * ‖f ((extChartAt (𝓡 4) a).symm z) -
          h ((extChartAt (𝓡 4) a).symm z)‖ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro r p g bF s b a β l C hC hsub
  obtain ⟨M, hM, hbound⟩ := inverseCoefficientLinear_compact_uniform E H g bF b a β l C hC hsub
  refine ⟨M, hM, ?_⟩
  intro f h z hz
  rw [chartCoefficientExtension_on_domain E H g bF b f a β l z (hsub hz),
    chartCoefficientExtension_on_domain E H g bF b h a β l z (hsub hz),
    ← inverseCoefficientLinear_on_domain E H g bF b f a β l z (hsub hz),
    ← inverseCoefficientLinear_on_domain E H g bF b h a β l z (hsub hz), ← map_sub]
  exact hbound z hz _

/-- The actual metric-volume condition makes compact Lebesgue measure
    absolutely continuous with respect to the physical chart pushforward.
    This transports the B96 coeFn-toLp null sets without changing F. -/
theorem chartLebesgue_absolutelyContinuous_physical :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (a : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C →
      C ⊆ (extChartAt (𝓡 4) a).target →
      (volume : Measure (Model 4)).restrict C ≪
        Measure.map (extChartAt (𝓡 4) a) (PhysicalChartL2Comparison.chartPhysical μ a C) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g μ hμ a C hC hCt
  rw [PhysicalChartL2Comparison.chartPhysical_full_value,
    PhysicalChartL2Comparison.metricVolume_map_restrict_compact g a μ hμ C hC hCt]
  obtain ⟨lo, hi, hlo, hhi, hb, hlow, hupp⟩ :=
    PhysicalChartL2Comparison.compact_measure_bounds g a C hC hCt
  have hn : ENNReal.ofReal lo ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hlo)
  apply (Measure.absolutelyContinuous_smul hn).trans
  exact Measure.absolutelyContinuous_of_le hlow

/-- Measurable chart assertions that hold on the actual physical compact
    restriction hold on the original compact Lebesgue restriction as well. -/
theorem chartLebesgue_ae_of_physical :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (a : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C →
      C ⊆ (extChartAt (𝓡 4) a).target →
      ∀ P : Model 4 → Prop, MeasurableSet {z | P z} →
      (∀ᵐ q ∂(PhysicalChartL2Comparison.chartPhysical μ a C), P ((extChartAt (𝓡 4) a) q)) →
      ∀ᵐ z ∂((volume : Measure (Model 4)).restrict C), P z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g μ hμ a C hC hCt P hP hphys
  have hchart : AEMeasurable (extChartAt (𝓡 4) a)
      (PhysicalChartL2Comparison.chartPhysical μ a C) := by
    rw [PhysicalChartL2Comparison.chartPhysical_full_value]
    exact (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_measure
      (Measure.restrict_mono_set μ inter_subset_left)
  have hmapped : ∀ᵐ z ∂(Measure.map (extChartAt (𝓡 4) a)
      (PhysicalChartL2Comparison.chartPhysical μ a C)), P z :=
    (ae_map_iff hchart hP).2 hphys
  exact (chartLebesgue_absolutelyContinuous_physical g μ hμ a C hC hCt).ae_le hmapped

/-- On the original physical chart restriction, the actual chart lies in C
    and the inverse chart returns the same physical point almost everywhere. -/
theorem chartPhysical_ae_source_and_mem :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (a : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C →
      C ⊆ (extChartAt (𝓡 4) a).target →
      ∀ᵐ q ∂(PhysicalChartL2Comparison.chartPhysical μ a C),
        q ∈ (extChartAt (𝓡 4) a).source ∧ (extChartAt (𝓡 4) a) q ∈ C := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g μ hμ a C hC hCt
  have hs : ∀ᵐ q ∂(PhysicalChartL2Comparison.chartPhysical μ a C),
      q ∈ (extChartAt (𝓡 4) a).source := by
    rw [PhysicalChartL2Comparison.chartPhysical_full_value]
    exact ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (ae_restrict_mem (isOpen_extChartAt_source a).measurableSet)
  have he : AEMeasurable (extChartAt (𝓡 4) a)
      (PhysicalChartL2Comparison.chartPhysical μ a C) := by
    rw [PhysicalChartL2Comparison.chartPhysical_full_value]
    exact (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_measure
      (Measure.restrict_mono_set μ inter_subset_left)
  have hmapped : ∀ᵐ z ∂(Measure.map (extChartAt (𝓡 4) a)
      (PhysicalChartL2Comparison.chartPhysical μ a C)), z ∈ C := by
    rw [PhysicalChartL2Comparison.chartPhysical_full_value,
      PhysicalChartL2Comparison.metricVolume_map_restrict_compact g a μ hμ C hC hCt,
      PhysicalChartL2Comparison.chartWeighted_full_value]
    exact (MeasureTheory.withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem hC.measurableSet)
  have hc : ∀ᵐ q ∂(PhysicalChartL2Comparison.chartPhysical μ a C),
      (extChartAt (𝓡 4) a) q ∈ C := (ae_map_iff he hC.measurableSet).1 hmapped
  filter_upwards [hs, hc] with q hq hqC
  exact ⟨hq, hqC⟩

/-- On the actual physical compact chart restriction, the coefficient
    difference is bounded in L² by the distance of the same native Lp values. -/
theorem chartExtension_physical_eLpNorm_bound :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s)
      (C : Set (Model 4)), IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain (n := 4)
        ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (f h : Lp (EuclideanSpace ℝ (Index 4 r p)) 2 μ),
        eLpNorm ((fun z => chartCoefficientExtension E H g bF b f a β l z -
          chartCoefficientExtension E H g bF b h a β l z) ∘ (extChartAt (𝓡 4) a))
          2 (PhysicalChartL2Comparison.chartPhysical μ a C) ≤
            ENNReal.ofReal M * edist f h := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro r p g μ hμ bF s b a β l C hC hsub
  have hCt : C ⊆ (extChartAt (𝓡 4) a).target := fun z hz => (hsub hz).1
  obtain ⟨M, hM, hbound⟩ := chartCoefficientExtension_compact_uniform_difference E H g bF b a β l C hC hsub
  refine ⟨M, hM, ?_⟩
  intro f h
  have he : AEMeasurable (extChartAt (𝓡 4) a)
      (PhysicalChartL2Comparison.chartPhysical μ a C) := by
    rw [PhysicalChartL2Comparison.chartPhysical_full_value]
    exact (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_measure
      (Measure.restrict_mono_set μ inter_subset_left)
  have hmeas : AEStronglyMeasurable
      ((fun z => chartCoefficientExtension E H g bF b f a β l z -
        chartCoefficientExtension E H g bF b h a β l z) ∘ (extChartAt (𝓡 4) a))
      (PhysicalChartL2Comparison.chartPhysical μ a C) :=
    ((chartCoefficientExtension_lp_stronglyMeasurable E H g μ bF b f a β l).sub
      (chartCoefficientExtension_lp_stronglyMeasurable E H g μ bF b h a β l)).aestronglyMeasurable.comp_aemeasurable he
  have hae : ∀ᵐ q ∂(PhysicalChartL2Comparison.chartPhysical μ a C),
      ‖((fun z => chartCoefficientExtension E H g bF b f a β l z -
        chartCoefficientExtension E H g bF b h a β l z) ∘ (extChartAt (𝓡 4) a)) q‖ ≤
          M * ‖f q - h q‖ := by
    filter_upwards [chartPhysical_ae_source_and_mem g μ hμ a C hC hCt] with q hq
    have hh := hbound f h ((extChartAt (𝓡 4) a) q) hq.2
    simpa only [Function.comp_apply, Real.norm_eq_abs,
      (extChartAt (𝓡 4) a).left_inv hq.1] using hh
  calc
    _ ≤ ENNReal.ofReal M * eLpNorm (fun q => f q - h q) 2
        (PhysicalChartL2Comparison.chartPhysical μ a C) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas hae 2
    _ ≤ ENNReal.ofReal M * eLpNorm (fun q => f q - h q) 2 μ := by
      gcongr
      rw [PhysicalChartL2Comparison.chartPhysical_full_value]
      exact Measure.restrict_le_self
    _ = ENNReal.ofReal M * edist f h := by rw [Lp.edist_def]; rfl

/-- Fixed compact native-chart coefficients have a single finite L²
    Lipschitz constant relative to the same actual physical Lp values. -/
theorem chartExtension_lebesgue_eLpNorm_bound :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s)
      (C : Set (Model 4)), IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain (n := 4)
        ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a →
      ∃ c : ENNReal, c ≠ ⊤ ∧ ∀ (f h : Lp (EuclideanSpace ℝ (Index 4 r p)) 2 μ),
        eLpNorm (fun z => chartCoefficientExtension E H g bF b f a β l z -
          chartCoefficientExtension E H g bF b h a β l z) 2
            ((volume : Measure (Model 4)).restrict C) ≤ c * edist f h := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro r p g μ hμ bF s b a β l C hC hsub
  have hCt : C ⊆ (extChartAt (𝓡 4) a).target := fun z hz => (hsub hz).1
  obtain ⟨M, hM, hbound⟩ := chartExtension_physical_eLpNorm_bound E H g μ hμ bF b a β l C hC hsub
  obtain ⟨lo, hi, hlo, hhi, hd, hl, hu⟩ :=
    PhysicalChartL2Comparison.compact_measure_bounds g a C hC hCt
  have hc0 : ENNReal.ofReal lo ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hlo)
  have hct : ENNReal.ofReal lo ≠ ⊤ := ENNReal.ofReal_ne_top
  have hrev : PhysicalChartL2Comparison.chartLebesgue C ≤
      (ENNReal.ofReal lo)⁻¹ • PhysicalChartL2Comparison.chartWeighted G g a C := by
    calc
      _ = (ENNReal.ofReal lo)⁻¹ • ((ENNReal.ofReal lo) •
          PhysicalChartL2Comparison.chartLebesgue C) := by
        rw [smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul]
      _ ≤ (ENNReal.ofReal lo)⁻¹ • PhysicalChartL2Comparison.chartWeighted G g a C :=
        smul_le_smul_left _ hl
  let q : ℝ := (1 / (2 : ENNReal)).toReal
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have hk : ((ENNReal.ofReal lo)⁻¹)^q ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hq (ENNReal.inv_ne_top.mpr hc0)
  refine ⟨((ENNReal.ofReal lo)⁻¹)^q * ENNReal.ofReal M,
    ENNReal.mul_ne_top hk ENNReal.ofReal_ne_top, ?_⟩
  intro f h
  let d : Model 4 → ℝ := fun z => chartCoefficientExtension E H g bF b f a β l z -
    chartCoefficientExtension E H g bF b h a β l z
  have hd : StronglyMeasurable d :=
    (chartCoefficientExtension_lp_stronglyMeasurable E H g μ bF b f a β l).sub
      (chartCoefficientExtension_lp_stronglyMeasurable E H g μ bF b h a β l)
  have he : AEMeasurable (extChartAt (𝓡 4) a)
      (PhysicalChartL2Comparison.chartPhysical μ a C) := by
    rw [PhysicalChartL2Comparison.chartPhysical_full_value]
    exact (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_measure
      (Measure.restrict_mono_set μ inter_subset_left)
  have hmap : eLpNorm (d ∘ (extChartAt (𝓡 4) a)) 2
      (PhysicalChartL2Comparison.chartPhysical μ a C) =
      eLpNorm d 2 (PhysicalChartL2Comparison.chartWeighted G g a C) := by
    rw [← PhysicalChartL2Comparison.metricVolume_map_restrict_compact g a μ hμ C hC hCt]
    exact (eLpNorm_map_measure hd.aestronglyMeasurable he).symm
  calc
    _ ≤ ((ENNReal.ofReal lo)⁻¹)^q * eLpNorm d 2
        (PhysicalChartL2Comparison.chartWeighted G g a C) := by
      simpa only [q, smul_eq_mul, PhysicalChartL2Comparison.chartLebesgue_full_value] using
        (eLpNorm_le_of_measure_le_smul (p := (2 : ENNReal)) (f := d) hrev)
    _ ≤ ((ENNReal.ofReal lo)⁻¹)^q * (ENNReal.ofReal M * edist f h) := by
      rw [← hmap]
      gcongr
      exact hbound f h
    _ = _ := by rw [mul_assoc]

/-- Equality of two actual measurable native arrays μ-almost everywhere
    transports to equality of their literal inverse chart coefficients on C. -/
theorem chartExtension_ae_of_physical_ae :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (f h : ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p)),
      Measurable f → Measurable h → f =ᵐ[μ] h →
      ∀ (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s)
      (C : Set (Model 4)), IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain (n := 4)
        ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a →
      chartCoefficientExtension E H g bF b f a β l =ᵐ[((volume : Measure (Model 4)).restrict C)]
        chartCoefficientExtension E H g bF b h a β l := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro r p g μ hμ bF s b f h hf hh heq a β l C hC hsub
  have hCt : C ⊆ (extChartAt (𝓡 4) a).target := fun z hz => (hsub hz).1
  apply chartLebesgue_ae_of_physical g μ hμ a C hC hCt
    (fun z => chartCoefficientExtension E H g bF b f a β l z =
      chartCoefficientExtension E H g bF b h a β l z)
  · exact measurableSet_eq_fun (chartCoefficientExtension_stronglyMeasurable E H g bF b f hf a β l).measurable
      (chartCoefficientExtension_stronglyMeasurable E H g bF b h hh a β l).measurable
  · have heq' : ∀ᵐ q ∂(PhysicalChartL2Comparison.chartPhysical μ a C), f q = h q := by
      rw [PhysicalChartL2Comparison.chartPhysical_full_value]
      exact ae_restrict_of_ae heq
    filter_upwards [heq', chartPhysical_ae_source_and_mem g μ hμ a C hC hCt] with q hq hqc
    rw [chartCoefficientExtension_on_domain E H g bF b f a β l _ (hsub hqc.2),
      chartCoefficientExtension_on_domain E H g bF b h a β l _ (hsub hqc.2)]
    unfold CovariantWeakSobolev.tensorCoefficient
    dsimp only
    rw [(extChartAt (𝓡 4) a).left_inv hqc.1, hq]

/-- Difference of two actual native Lp chart extensions is locally L². -/
theorem chartExtension_sub_memLp :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s)
      (C : Set (Model 4)), IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain (n := 4)
        ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a →
      ∀ f h : Lp (EuclideanSpace ℝ (Index 4 r p)) 2 μ,
      MemLp (fun z => chartCoefficientExtension E H g bF b f a β l z -
        chartCoefficientExtension E H g bF b h a β l z) 2
        ((volume : Measure (Model 4)).restrict C) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro r p g μ hμ bF s b a β l C hC hsub f h
  obtain ⟨c, hc, hb⟩ := chartExtension_lebesgue_eLpNorm_bound E H g μ hμ bF b a β l C hC hsub
  exact (hb f h).trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (lt_top_iff_ne_top.mpr (edist_ne_top f h)))

/-- The chosen zero Lp coe representative need only be zero almost everywhere;
    the physical-to-chart transport makes the auxiliary extension zero on C. -/
theorem chartExtension_zero_ae :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s)
      (C : Set (Model 4)), IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain (n := 4)
        ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a →
      chartCoefficientExtension E H g bF b (0 : Lp (EuclideanSpace ℝ (Index 4 r p)) 2 μ) a β l
        =ᵐ[((volume : Measure (Model 4)).restrict C)] 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro r p g μ hμ bF s b a β l C hC hsub
  have hCt : C ⊆ (extChartAt (𝓡 4) a).target := fun z hz => (hsub hz).1
  apply chartLebesgue_ae_of_physical g μ hμ a C hC hCt
    (fun z => chartCoefficientExtension E H g bF b (0 : Lp (EuclideanSpace ℝ (Index 4 r p)) 2 μ) a β l z = 0)
  · exact measurableSet_eq_fun ((chartCoefficientExtension_lp_stronglyMeasurable E H g μ bF b
      (0 : Lp (EuclideanSpace ℝ (Index 4 r p)) 2 μ) a β l).measurable) measurable_const
  · have hz : ∀ᵐ q ∂(PhysicalChartL2Comparison.chartPhysical μ a C),
        (0 : Lp (EuclideanSpace ℝ (Index 4 r p)) 2 μ) q = 0 := by
      rw [PhysicalChartL2Comparison.chartPhysical_full_value]
      exact ae_restrict_of_ae (Lp.coeFn_zero _ _ _)
    filter_upwards [hz, chartPhysical_ae_source_and_mem g μ hμ a C hC hCt] with q hq hqc
    rw [chartCoefficientExtension_on_domain E H g bF b _ a β l _ (hsub hqc.2)]
    unfold CovariantWeakSobolev.tensorCoefficient
    dsimp only
    rw [(extChartAt (𝓡 4) a).left_inv hqc.1, hq]
    simp only [map_zero, ContinuousMultilinearMap.zero_apply]
    have hbase : q ∈ (trivializationAt ASDWeightedGauge.EndModel
        (ASDWeightedGauge.EndFiber E) a).baseSet := by
      simpa only [Set.mem_preimage, (extChartAt (𝓡 4) a).left_inv hqc.1] using (hsub hqc.2).2
    have hzero : ((trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a)
        ⟨q, (0 : ASDWeightedGauge.EndFiber E q)⟩).2 = 0 := by
      have he := congrFun ((trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).coe_linearMapAt_of_mem (R := ℝ) hbase) 0
      simpa only [map_zero] using he.symm
    rw [hzero]
    simp

/-- Every actual native Lp representative reconstructs an original chart
    coefficient in L² on each compact subset of the native chart domain. -/
theorem chartExtension_memLp :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s)
      (C : Set (Model 4)), IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain (n := 4)
        ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a →
      ∀ f : Lp (EuclideanSpace ℝ (Index 4 r p)) 2 μ,
      MemLp (chartCoefficientExtension E H g bF b f a β l) 2
        ((volume : Measure (Model 4)).restrict C) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro r p g μ hμ bF s b a β l C hC hsub f
  have hm := chartExtension_sub_memLp E H g μ hμ bF b a β l C hC hsub f 0
  apply hm.ae_eq
  filter_upwards [chartExtension_zero_ae E H g μ hμ bF b a β l C hC hsub] with z hz
  simp only [Pi.zero_apply] at hz
  simp only [hz, sub_zero]

/-- Two actual scalar L² functions have an integrable product; the proof
    uses the existing L² inner product and its a.e. representative identity. -/
theorem l2_scalar_product_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f w : X → ℝ) (hf : MemLp f 2 μ) (hw : MemLp w 2 μ) :
    Integrable (fun x => f x * w x) μ := by
  have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hw.toLp w)
  apply hi.congr
  filter_upwards [hf.coeFn_toLp, hw.coeFn_toLp] with x hx hy
  simpa only [Real.inner_apply, hx, hy]

/-- Local L² factors with the test supported in C give an integrable product
    for the original unrestricted Lebesgue integral. -/
theorem global_product_integrable_of_compact (C : Set (Model 4))
    (f w : Model 4 → ℝ)
    (hf : MemLp f 2 ((volume : Measure (Model 4)).restrict C))
    (hw : MemLp w 2 ((volume : Measure (Model 4)).restrict C))
    (hs : Function.support w ⊆ C) : Integrable (fun z => f z * w z) := by
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp
  · exact l2_scalar_product_integrable ((volume : Measure (Model 4)).restrict C) f w hf hw
  · intro z hz
    apply hs
    intro hwz
    exact hz (by simp [hwz])

/-- Algebra for the exact weakPartial sign convention after all individual
    coefficient-test products have been shown integrable. -/
theorem integral_corrected_finite_decompose {X I J R : Type*} [MeasurableSpace X]
    [Fintype I] [Fintype J] [Fintype R] (μ : Measure X)
    (v t : X → ℝ) (a : I → X → ℝ) (b : J → R → X → ℝ)
    (hv : Integrable (fun z => v z * t z) μ)
    (ha : ∀ i, Integrable (fun z => a i z * t z) μ)
    (hb : ∀ j r, Integrable (fun z => b j r z * t z) μ) :
    (∫ z, (v z - ∑ i, a i z + ∑ j, ∑ r, b j r z) * t z ∂μ) =
      (∫ z, v z * t z ∂μ) - ∑ i, ∫ z, a i z * t z ∂μ +
        ∑ j, ∑ r, ∫ z, b j r z * t z ∂μ := by
  classical
  have ha' : Integrable (fun z => ∑ i, a i z * t z) μ := by
    exact integrable_finsetSum Finset.univ (fun i hi => ha i)
  have hb' (j : J) : Integrable (fun z => ∑ r, b j r z * t z) μ := by
    exact integrable_finsetSum Finset.univ (fun r hr => hb j r)
  have hb'' : Integrable (fun z => ∑ j, ∑ r, b j r z * t z) μ := by
    exact integrable_finsetSum Finset.univ (fun j hj => hb' j)
  have hA : (∫ z, ∑ i, a i z * t z ∂μ) = ∑ i, ∫ z, a i z * t z ∂μ := by
    simpa using integral_finsetSum Finset.univ (fun i hi => ha i)
  have hB (j : J) : (∫ z, ∑ r, b j r z * t z ∂μ) = ∑ r, ∫ z, b j r z * t z ∂μ := by
    simpa using integral_finsetSum Finset.univ (fun r hr => hb j r)
  have hB' : (∫ z, ∑ j, ∑ r, b j r z * t z ∂μ) =
      ∑ j, ∑ r, ∫ z, b j r z * t z ∂μ := by
    rw [show (∫ z, ∑ j, ∑ r, b j r z * t z ∂μ) =
      ∑ j, ∫ z, ∑ r, b j r z * t z ∂μ by
        simpa using integral_finsetSum Finset.univ (fun j hj => hb' j)]
    simp_rw [hB]
  have heq : (fun z => (v z - ∑ i, a i z + ∑ j, ∑ r, b j r z) * t z) =
      (fun z => v z * t z - ∑ i, a i z * t z + ∑ j, ∑ r, b j r z * t z) := by
    funext z
    simp only [sub_mul, add_mul, Finset.sum_mul]
  rw [heq]
  change (∫ z, ((fun z => v z * t z) - (fun z => ∑ i, a i z * t z)) z +
    (fun z => ∑ j, ∑ r, b j r z * t z) z ∂μ) = _
  have hsub : (∫ z, ((fun z => v z * t z) - (fun z => ∑ i, a i z * t z)) z ∂μ) =
      (∫ z, v z * t z ∂μ) - (∫ z, ∑ i, a i z * t z ∂μ) := integral_sub hv ha'
  rw [integral_add (hv.sub ha') hb'', hsub, hA, hB']

/-- L² convergence passes the scalar pairing with a fixed L² test by the
    continuous Hilbert-space inner product. The original representatives are
    used in the integrals and only identified a.e. with their toLp values. -/
theorem l2_scalar_pairing_limit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : ℕ → X → ℝ) (F w : X → ℝ)
    (hf : ∀ n, MemLp (f n) 2 μ) (hF : MemLp F 2 μ) (hw : MemLp w 2 μ)
    (hconv : Tendsto (fun n => eLpNorm (fun x => f n x - F x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * w x ∂μ) atTop (𝓝 (∫ x, F x * w x ∂μ)) := by
  let fn : ℕ → Lp ℝ 2 μ := fun n => (hf n).toLp (f n)
  let fLimit : Lp ℝ 2 μ := hF.toLp F
  let W : Lp ℝ 2 μ := hw.toLp w
  have hfn : Tendsto fn atTop (𝓝 fLimit) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    simpa only [fn, fLimit, Lp.edist_toLp_toLp, Pi.sub_def] using hconv
  have hp : Tendsto (fun n => inner ℝ (fn n) W) atTop (𝓝 (inner ℝ fLimit W)) :=
    hfn.inner tendsto_const_nhds
  have hpair (n : ℕ) : inner ℝ (fn n) W = ∫ x, f n x * w x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hf n).coeFn_toLp, hw.coeFn_toLp] with x hfx hwx
    simp only [fn, W] at hfx hwx ⊢
    rw [hfx, hwx]
    simp [Real.inner_apply, mul_comm]
  have hpairLimit : inner ℝ fLimit W = ∫ x, F x * w x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp, hw.coeFn_toLp] with x hfx hwx
    simp only [fLimit, W] at hfx hwx ⊢
    rw [hfx, hwx]
    simp [Real.inner_apply, mul_comm]
  simpa only [hpair, hpairLimit] using hp

/-- Any scalar coefficient continuous on a compact chart subset is L² on
    its actual Lebesgue restriction, including test and fixed smooth Γ/D
    coefficients and their products. -/
theorem continuousOn_compact_memLp (C : Set (Model 4)) (hC : IsCompact C)
    (w : Model 4 → ℝ) (hw : ContinuousOn w C) :
    MemLp w 2 ((volume : Measure (Model 4)).restrict C) := by
  letI : IsFiniteMeasure ((volume : Measure (Model 4)).restrict C) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt hC.measure_lt_top)
  obtain ⟨B, hB⟩ := hC.bddAbove_image (continuous_norm.comp_continuousOn hw)
  apply MemLp.of_bound (hw.aestronglyMeasurable hC.measurableSet) B
  filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
  exact hB ⟨z, hz, rfl⟩

/-- A scalar test supported inside C allows the original global Lebesgue
    integral to be computed on the same compact restriction. -/
theorem integral_mul_eq_restrict_of_support (C : Set (Model 4))
    (hC : IsCompact C) (f w : Model 4 → ℝ) (hw : Function.support w ⊆ C) :
    (∫ z, f z * w z) = ∫ z, f z * w z ∂((volume : Measure (Model 4)).restrict C) := by
  rw [← integral_indicator hC.measurableSet]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ C
  · simp [hz]
  · have hwz : w z = 0 := by
      by_contra hne
      exact hz (hw hne)
    simp [hz, hwz]

/-- B106's literal positive inverse tensor satisfies the original local L²
    clause on every native chart; the stored tensor value is untouched. -/
theorem recoveredPositiveTensor_locallyL2 :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricVolumeCondition G g μ →
      ∀ {m : ℕ} (F : ∀ j : Fin m, Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDWeightedGauge.endCoefficientDimension) 0 (j.val + 1)) 2 μ)
      (j : Fin m) (a : ASDGeometry.Complement G) (β : Fin (CovariantSobolev.tensorRank 0 (j.val+1)) → Fin 4)
      (l : Fin ASDWeightedGauge.endCoefficientDimension),
      CovariantWeakSobolev.LocallyL2
        (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
          (V := ASDWeightedGauge.EndFiber E) a)
        (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
          ASDWeightedGauge.endCoefficientBasis
          (EndPositiveJetLimitRecovery.recoveredPositiveTensor E H g μ
            EndPositiveJetLimitRecovery.standardEndBasis F j) a β l) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g μ hμ m F j a β l C hC hsub
  have hm := chartExtension_memLp E H g μ hμ EndPositiveJetLimitRecovery.standardEndBasis
    ASDWeightedGauge.endCoefficientBasis a β l C hC hsub (F j)
  apply hm.ae_eq
  have he := chartCoefficientExtension_ae_restrict E H g
    EndPositiveJetLimitRecovery.standardEndBasis ASDWeightedGauge.endCoefficientBasis
      (F j) a β l C hC hsub
  simpa only [EndPositiveJetLimitRecovery.recoveredPositiveTensor_full_value] using he

/-- A single actual gauge-closure sequence supplies the original weighted
    recovery and globally strongly measurable chart extensions of both each
    native Lp limit and every term of that same native Lp sequence. -/
theorem actualGauge_chartExtensions :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (m : ℕ) (x : ASDWeightedGauge.Gauge E H atlas g μ A D m),
      ∃ (v : ℕ → ASDWeightedGauge.SmoothCore E H atlas g μ A D m)
        (F : ∀ j : Fin m, Lp (CovariantSobolev.JetValue (n := 4)
          (r := ASDWeightedGauge.endCoefficientDimension) 0 (j.val + 1)) 2 μ),
        Tendsto (fun n => ASDWeightedGauge.coreGraphMap E H atlas g μ A D m (v n))
          atTop (𝓝 x.val) ∧
        (∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ q ∂μ, ∀ j : Fin m,
          Tendsto (fun n => EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
            ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis
              (v (s n)) j q) atTop (𝓝 (F j q)) ∧
          Tendsto (fun n => ASDWeightedGauge.positiveJetMap E H atlas g μ A D m
            (v (s n)) j q) atTop (𝓝 (x.val.2 j q))) ∧
        ∀ j : Fin m,
          Tendsto (fun n => EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
            ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis (v n) j)
              atTop (𝓝 (F j)) ∧
          CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
            ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
            (fun q => EndTensorBorelInverse.pointInverse E H g
              EndPositiveJetLimitRecovery.standardEndBasis q (F j q)) =ᵐ[μ] x.val.2 j ∧
          MemLp (CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
            ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
            (fun q => EndTensorBorelInverse.pointInverse E H g
              EndPositiveJetLimitRecovery.standardEndBasis q (F j q))) 2 μ ∧
          ∀ (a : ASDGeometry.Complement G) (β : Fin (CovariantSobolev.tensorRank 0 (j.val + 1)) → Fin 4)
            (l : Fin ASDWeightedGauge.endCoefficientDimension),
          StronglyMeasurable (chartCoefficientExtension E H g
            EndPositiveJetLimitRecovery.standardEndBasis ASDWeightedGauge.endCoefficientBasis
              (F j) a β l) ∧
          ∀ n, StronglyMeasurable (chartCoefficientExtension E H g
            EndPositiveJetLimitRecovery.standardEndBasis ASDWeightedGauge.endCoefficientBasis
              (EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
                ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis
                  (v n) j) a β l) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D m x
  obtain ⟨v, F, s, hs, hv, hF, hsae⟩ :=
    EndPositiveJetLimitRecovery.gauge_positive_common_ae_recovery E H atlas g μ A D m
      ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis x
  refine ⟨v, F, hv, ⟨s, hs, hsae⟩, ?_⟩
  intro j
  refine ⟨(hF j).1, (hF j).2.1, (hF j).2.2, ?_⟩
  intro a β l
  constructor
  · exact chartCoefficientExtension_lp_stronglyMeasurable E H g μ
      EndPositiveJetLimitRecovery.standardEndBasis ASDWeightedGauge.endCoefficientBasis (F j) a β l
  · intro n
    exact chartCoefficientExtension_lp_stronglyMeasurable E H g μ
      EndPositiveJetLimitRecovery.standardEndBasis ASDWeightedGauge.endCoefficientBasis
        (EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
          ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis
            (v n) j) a β l

/-- The core Lp coefficient equals the actual smooth positive jet coefficient
    Lebesgue-a.e. on C. The toLp representative is never claimed pointwise. -/
theorem coreNativeLp_chartCoefficient_ae :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (m : ℕ), ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (v : ASDWeightedGauge.SmoothCore E H atlas g μ A D m) (j : Fin m)
      (a : ASDGeometry.Complement G) (β : Fin (CovariantSobolev.tensorRank 0 (j.val + 1)) → Fin 4)
      (l : Fin ASDWeightedGauge.endCoefficientDimension) (C : Set (Model 4)),
      IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain (n := 4)
        ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a →
      chartCoefficientExtension E H g EndPositiveJetLimitRecovery.standardEndBasis
        ASDWeightedGauge.endCoefficientBasis
        (EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
          ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis v j) a β l
      =ᵐ[((volume : Measure (Model 4)).restrict C)]
      CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis
        (EndHigherCovariantJets.smoothEndJetTensor E H g A D
          (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E v.val))
          v.property.2.1 (j.val + 1)) a β l := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D m hμ v j a β l C hC hsub
  let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E v.val)
  let bF := EndPositiveJetLimitRecovery.standardEndBasis
  let readout := EndHigherJetReadout.jetReadout E H g A D bF T v.property.2.1 (j.val + 1)
  have hread : Measurable readout :=
    (EndHigherJetReadout.jetReadout_stronglyMeasurable E H g A D bF T v.property.2.1
      (j.val + 1)).measurable
  have hlp : (EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
      ASDWeightedGauge.endCoefficientDimension bF v j :
      ASDGeometry.Complement G → _) =ᵐ[μ] readout := by
    exact (EndHigherJetReadout.smoothCore_jetReadout_memLp E H atlas g μ A D m
      ASDWeightedGauge.endCoefficientDimension bF v j).coeFn_toLp
  have hae := chartExtension_ae_of_physical_ae E H g μ hμ bF
    ASDWeightedGauge.endCoefficientBasis _ readout
      (Lp.stronglyMeasurable _).measurable hread hlp a β l C hC hsub
  filter_upwards [hae, ae_restrict_mem hC.measurableSet] with z hz hzC
  rw [hz, chartCoefficientExtension_on_domain E H g bF ASDWeightedGauge.endCoefficientBasis
    readout a β l z (hsub hzC)]
  unfold CovariantWeakSobolev.tensorCoefficient
  congr 2
  rw [show readout = EndTensorBorelReadout.globalReadout E H g bF
    (EndHigherCovariantJets.smoothEndJetTensor E H g A D T v.property.2.1 (j.val + 1)) from
      EndHigherJetReadout.jetReadout_full_value E H g A D bF T v.property.2.1 (j.val + 1)]
  dsimp only
  rw [EndTensorBorelInverse.global_pointReadout,
    EndTensorBorelInverse.pointInverse_readout]

/-- The actual positive smooth-core jet coefficients are locally L² in the
    same original chart and Lebesgue measure as the recovered limits. -/
theorem coreSmoothJet_locallyL2 :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (m : ℕ), ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (v : ASDWeightedGauge.SmoothCore E H atlas g μ A D m) (j : Fin m)
      (a : ASDGeometry.Complement G) (β : Fin (CovariantSobolev.tensorRank 0 (j.val + 1)) → Fin 4)
      (l : Fin ASDWeightedGauge.endCoefficientDimension),
      CovariantWeakSobolev.LocallyL2
        (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
          (V := ASDWeightedGauge.EndFiber E) a)
        (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
          ASDWeightedGauge.endCoefficientBasis
          (EndHigherCovariantJets.smoothEndJetTensor E H g A D
            (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E v.val))
              v.property.2.1 (j.val+1)) a β l) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D m hμ v j a β l C hC hsub
  have hm := chartExtension_memLp E H g μ hμ EndPositiveJetLimitRecovery.standardEndBasis
    ASDWeightedGauge.endCoefficientBasis a β l C hC hsub
      (EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
        ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis v j)
  exact hm.ae_eq (coreNativeLp_chartCoefficient_ae E H atlas g μ A D m hμ v j a β l C hC hsub)

/-- For one actual smooth-core sequence and its native positive Lp limit,
    compact-chart pairings with every L² test converge to the literal B101
    recovered tensor coefficient. -/
theorem positive_core_chart_pairing_limit :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (m : ℕ), ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (v : ℕ → ASDWeightedGauge.SmoothCore E H atlas g μ A D m) (j : Fin m)
      (F : Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDWeightedGauge.endCoefficientDimension) 0 (j.val+1)) 2 μ),
      Tendsto (fun n => EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
        ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis (v n) j)
          atTop (𝓝 F) →
      ∀ (a : ASDGeometry.Complement G) (β : Fin (CovariantSobolev.tensorRank 0 (j.val + 1)) → Fin 4)
      (l : Fin ASDWeightedGauge.endCoefficientDimension) (C : Set (Model 4)),
      IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain (n := 4)
        ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a →
      ∀ w : Model 4 → ℝ, MemLp w 2 ((volume : Measure (Model 4)).restrict C) →
      Tendsto (fun n => ∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis
        (EndHigherCovariantJets.smoothEndJetTensor E H g A D
          (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (v n).val))
          (v n).property.2.1 (j.val+1)) a β l z * w z
            ∂((volume : Measure (Model 4)).restrict C)) atTop
      (𝓝 (∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis
        (fun q => EndTensorBorelInverse.pointInverse E H g
          EndPositiveJetLimitRecovery.standardEndBasis q (F q)) a β l z * w z
            ∂((volume : Measure (Model 4)).restrict C))) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D m hμ v j F hF a β l C hC hsub w hw
  let bF := EndPositiveJetLimitRecovery.standardEndBasis
  let b := ASDWeightedGauge.endCoefficientBasis
  let fs : ℕ → Model 4 → ℝ := fun n => chartCoefficientExtension E H g bF b
    (EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
      ASDWeightedGauge.endCoefficientDimension bF (v n) j) a β l
  let f : Model 4 → ℝ := chartCoefficientExtension E H g bF b F a β l
  have hfs : ∀ n, MemLp (fs n) 2 ((volume : Measure (Model 4)).restrict C) := by
    intro n
    exact chartExtension_memLp E H g μ hμ bF b a β l C hC hsub _
  have hf : MemLp f 2 ((volume : Measure (Model 4)).restrict C) :=
    chartExtension_memLp E H g μ hμ bF b a β l C hC hsub F
  obtain ⟨c, hc, hb⟩ := chartExtension_lebesgue_eLpNorm_bound E H g μ hμ bF b a β l C hC hsub
  have hed : Tendsto (fun n => edist
      (EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
        ASDWeightedGauge.endCoefficientDimension bF (v n) j) F) atTop (𝓝 0) := by
    simpa only [edist_self] using hF.edist (tendsto_const_nhds : Tendsto (fun _ : ℕ => F) atTop (𝓝 F))
  have hc0 := ((ENNReal.continuous_const_mul hc).tendsto 0).comp hed
  have hdiff : Tendsto (fun n => eLpNorm (fun z => fs n z - f z) 2
      ((volume : Measure (Model 4)).restrict C)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hc0) (fun _ => bot_le)
    intro n
    exact hb _ _
  have hp := l2_scalar_pairing_limit ((volume : Measure (Model 4)).restrict C)
    fs f w hfs hf hw hdiff
  have hfn (n : ℕ) : (∫ z, fs n z * w z ∂((volume : Measure (Model 4)).restrict C)) =
      ∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b
        (EndHigherCovariantJets.smoothEndJetTensor E H g A D
          (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (v n).val))
            (v n).property.2.1 (j.val+1)) a β l z * w z
              ∂((volume : Measure (Model 4)).restrict C) := by
    apply integral_congr_ae
    filter_upwards [coreNativeLp_chartCoefficient_ae E H atlas g μ A D m hμ (v n) j a β l C hC hsub]
      with z hz
    exact congrArg (fun t : ℝ => t * w z) hz
  have hlim : (∫ z, f z * w z ∂((volume : Measure (Model 4)).restrict C)) =
      ∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b
        (fun q => EndTensorBorelInverse.pointInverse E H g bF q (F q)) a β l z * w z
          ∂((volume : Measure (Model 4)).restrict C) := by
    apply integral_congr_ae
    filter_upwards [chartCoefficientExtension_ae_restrict E H g bF b F a β l C hC hsub] with z hz
    exact congrArg (fun t : ℝ => t * w z) hz
  simpa only [hfn, hlim] using hp

/-- Compactly supported continuous chart tests pass to the limit in the
    original global Lebesgue integral of actual positive smooth core jets. -/
theorem positive_core_global_pairing_limit :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (m : ℕ), ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (v : ℕ → ASDWeightedGauge.SmoothCore E H atlas g μ A D m) (j : Fin m)
      (F : Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDWeightedGauge.endCoefficientDimension) 0 (j.val+1)) 2 μ),
      Tendsto (fun n => EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
        ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis (v n) j)
          atTop (𝓝 F) →
      ∀ (a : ASDGeometry.Complement G) (β : Fin (CovariantSobolev.tensorRank 0 (j.val + 1)) → Fin 4)
      (l : Fin ASDWeightedGauge.endCoefficientDimension) (C : Set (Model 4)),
      IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain (n := 4)
        ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a →
      ∀ w : Model 4 → ℝ, ContinuousOn w C → Function.support w ⊆ C →
      Tendsto (fun n => ∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis
        (EndHigherCovariantJets.smoothEndJetTensor E H g A D
          (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (v n).val))
          (v n).property.2.1 (j.val+1)) a β l z * w z) atTop
      (𝓝 (∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis
        (fun q => EndTensorBorelInverse.pointInverse E H g
          EndPositiveJetLimitRecovery.standardEndBasis q (F q)) a β l z * w z)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D m hμ v j F hF a β l C hC hsub w hw hsupp
  have hlim := positive_core_chart_pairing_limit E H atlas g μ A D m hμ v j F hF
    a β l C hC hsub w (continuousOn_compact_memLp C hC w hw)
  simp_rw [← integral_mul_eq_restrict_of_support C hC _ w hsupp] at hlim
  exact hlim

/-- B105 applied to consecutive actual smooth positive core jets. -/
theorem positive_core_consecutive_weakPartial_ibp :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (m : ℕ) (v : ASDWeightedGauge.SmoothCore E H atlas g μ A D m)
      (j : Fin m) (a : ASDGeometry.Complement G) (i : Fin 4)
      (β : Fin (CovariantSobolev.tensorRank 0 (j.val+1)) → Fin 4) (l : Fin ASDWeightedGauge.endCoefficientDimension)
      (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ CovariantWeakSobolev.chartDomain (n := 4)
        ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a →
      (∫ z, CovariantWeakSobolev.weakPartialCoefficient ASDWeightedGauge.EndModel g D.val
        ASDWeightedGauge.endCoefficientBasis
        (EndHigherCovariantJets.smoothEndJetTensor E H g A D
          (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E v.val))
            v.property.2.1 (j.val+1))
        (EndHigherCovariantJets.smoothEndJetTensor E H g A D
          (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E v.val))
            v.property.2.1 ((j.val+1)+1)) a i β l z * test z) =
      -(∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis
        (EndHigherCovariantJets.smoothEndJetTensor E H g A D
          (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E v.val))
            v.property.2.1 (j.val+1)) a β l z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D m v j a i β l test ht hc hs
  let T := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E v.val)
  have h := EndTensorChartWeakGreen.smoothEndTensor_native_weakPartial_ibp E H g A D
    ASDWeightedGauge.endCoefficientBasis
      (EndHigherCovariantJets.smoothEndJetTensor E H g A D T v.property.2.1 (j.val+1))
      (EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A D T v.property.2.1 (j.val+1))
      a i β l test ht hc hs
  rw [EndHigherCovariantJets.smoothEndJetTensor_succ E H g A D T v.property.2.1 (j.val+1)]
  exact h

/-- Pure scalar form; unfolding gives the literal signed coefficient integrals. -/
private def weakDecomposePairingRhs {X I J R : Type*} [MeasurableSpace X]
    [Fintype I] [Fintype J] [Fintype R] (μ : Measure X)
    (v : X → ℝ) (a w : I → X → ℝ) (b q : J → R → X → ℝ)
    (test : X → ℝ) : ℝ :=
  (∫ (z : X), v z * test z ∂μ) -
    Finset.sum (Finset.univ : Finset I) (fun (c : I) =>
      ∫ (z : X), a c z * (w c z * test z) ∂μ) +
    Finset.sum (Finset.univ : Finset J) (fun (slot : J) =>
      Finset.sum (Finset.univ : Finset R) (fun (t : R) =>
        ∫ (z : X), b slot t z * (q slot t z * test z) ∂μ))
private def weakNativePairingRhs :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDWeightedGauge.NativeEndConnection E H A) {p : ℕ}
      (U : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (V : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) (p+1))
      (a : ASDGeometry.Complement G) (i : Fin 4) (β : Fin p → Fin 4)
      (l : Fin ASDWeightedGauge.endCoefficientDimension) (test : Model 4 → ℝ), ℝ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro g A D p U V a i β l test
  exact weakDecomposePairingRhs (X := Model 4) (I := Fin ASDWeightedGauge.endCoefficientDimension)
          (J := Fin p) (R := Fin 4) (volume : Measure (Model 4))
          (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel ASDWeightedGauge.endCoefficientBasis
            V a (Fin.cases i β : Fin (p+1) → Fin 4) l)
          (fun (c : Fin ASDWeightedGauge.endCoefficientDimension) => CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
            ASDWeightedGauge.endCoefficientBasis U a β c)
          (fun (c : Fin ASDWeightedGauge.endCoefficientDimension) => CovariantWeakSobolev.connectionCoefficient ASDWeightedGauge.EndModel D.val
            ASDWeightedGauge.endCoefficientBasis a i l c)
          (fun (slot : Fin p) (t : Fin 4) => CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
            ASDWeightedGauge.endCoefficientBasis U a (Function.update β slot t) l)
          (fun (slot : Fin p) (t : Fin 4) (z : Model 4) => CovariantSobolev.christoffel g a z t i (β slot)) test

/-- A compactly supported test absorbs one continuous chart multiplier. -/
private theorem global_product_multiplier_integrable (C : Set (Model 4))
    (hC : IsCompact C) (u k test : Model 4 → ℝ)
    (hu : MemLp u 2 ((volume : Measure (Model 4)).restrict C))
    (hk : ContinuousOn k C) (ht : ContinuousOn test C)
    (hs : Function.support test ⊆ C) :
    Integrable (fun z => (k z * u z) * test z) := by
  let w : Model 4 → ℝ := fun z => k z * test z
  have hw : ContinuousOn w C := hk.mul ht
  have hws : Function.support w ⊆ C := by
    intro z hz
    apply hs
    intro hzero
    exact hz (by simp [w, hzero])
  have hm := global_product_integrable_of_compact C u w hu
    (continuousOn_compact_memLp C hC w hw) hws
  simpa only [w, mul_assoc, mul_left_comm, mul_comm] using hm

theorem weakPartial_integral_decompose :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDWeightedGauge.NativeEndConnection E H A) {p : ℕ}
      (U : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (V : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) (p+1)),
      (∀ (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin ASDWeightedGauge.endCoefficientDimension), CovariantWeakSobolev.LocallyL2
        (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
          (V := ASDWeightedGauge.EndFiber E) a)
        (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
          ASDWeightedGauge.endCoefficientBasis U a β l)) →
      (∀ (a : ASDGeometry.Complement G) (β : Fin (p+1) → Fin 4) (l : Fin ASDWeightedGauge.endCoefficientDimension), CovariantWeakSobolev.LocallyL2
        (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
          (V := ASDWeightedGauge.EndFiber E) a)
        (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
          ASDWeightedGauge.endCoefficientBasis V a β l)) →
      ∀ (a : ASDGeometry.Complement G) (i : Fin 4) (β : Fin p → Fin 4)
      (l : Fin ASDWeightedGauge.endCoefficientDimension) (test : Model 4 → ℝ),
      ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a →
      (∫ (z : Model 4), CovariantWeakSobolev.weakPartialCoefficient ASDWeightedGauge.EndModel g D.val
          ASDWeightedGauge.endCoefficientBasis U V a i β l z * test z ∂(volume : Measure (Model 4))) =
        weakNativePairingRhs E H g A D U V a i β l test := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro g A D p U V hU hV a i β l test ht hc hs
  dsimp only [weakNativePairingRhs, weakDecomposePairingRhs]
  let C := tsupport test
  have hC : IsCompact C := hc
  have htC : ContinuousOn test C := ht.continuous.continuousOn
  have htest : MemLp test 2 ((volume : Measure (Model 4)).restrict C) :=
    continuousOn_compact_memLp C hC test htC
  have hts : Function.support test ⊆ C := subset_closure
  have hVprod : Integrable (fun z => CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
      ASDWeightedGauge.endCoefficientBasis V a (Fin.cases i β) l z * test z) := by
    specialize hV a
    specialize hV (Fin.cases i β : Fin (p+1) → Fin 4)
    specialize hV l
    unfold CovariantWeakSobolev.LocallyL2 at hV
    specialize hV C hC hs
    exact global_product_integrable_of_compact C _ test hV htest hts
  have hAprod (c : Fin ASDWeightedGauge.endCoefficientDimension) :
      Integrable (fun z => (CovariantWeakSobolev.connectionCoefficient ASDWeightedGauge.EndModel
        D.val ASDWeightedGauge.endCoefficientBasis a i l c z *
        CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel ASDWeightedGauge.endCoefficientBasis
          U a β c z) * test z) := by
    specialize hU a
    specialize hU β
    specialize hU c
    unfold CovariantWeakSobolev.LocallyL2 at hU
    specialize hU C hC hs
    exact global_product_multiplier_integrable C hC _ _ test hU
      ((EndTensorChartWeakGreen.nativeConnection_chartCoefficient_contDiffOn E H A D a
        ASDWeightedGauge.endCoefficientBasis i l c).continuousOn.mono hs) htC hts
  have hBprod (slot : Fin p) (t : Fin 4) :
      Integrable (fun z => (CovariantSobolev.christoffel g a z t i (β slot) *
        CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel ASDWeightedGauge.endCoefficientBasis
          U a (Function.update β slot t) l z) * test z) := by
    specialize hU a
    specialize hU (Function.update β slot t)
    specialize hU l
    unfold CovariantWeakSobolev.LocallyL2 at hU
    specialize hU C hC hs
    exact global_product_multiplier_integrable C hC _ _ test hU
      ((EndTensorChartWeakGreen.christoffel_contDiffOn_chartDomain E H g a t i (β slot)).continuousOn.mono hs)
      htC hts
  have h := integral_corrected_finite_decompose (X := Model 4)
    (I := Fin ASDWeightedGauge.endCoefficientDimension) (J := Fin p) (R := Fin 4)
    (volume : Measure (Model 4))
    (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel ASDWeightedGauge.endCoefficientBasis
      V a (Fin.cases i β) l) test
    (fun (c : Fin ASDWeightedGauge.endCoefficientDimension) (z : Model 4) => CovariantWeakSobolev.connectionCoefficient ASDWeightedGauge.EndModel D.val
      ASDWeightedGauge.endCoefficientBasis a i l c z * CovariantWeakSobolev.tensorCoefficient
        ASDWeightedGauge.EndModel ASDWeightedGauge.endCoefficientBasis U a β c z)
    (fun (slot : Fin p) (t : Fin 4) (z : Model 4) => CovariantSobolev.christoffel g a z t i (β slot) *
      CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel ASDWeightedGauge.endCoefficientBasis
        U a (Function.update β slot t) l z) hVprod hAprod hBprod
  simpa only [CovariantWeakSobolev.weakPartialCoefficient, mul_assoc, mul_left_comm, mul_comm] using h

/-- Consecutive positive tensors recovered from the same actual smooth core
    sequence satisfy the original native weak covariant derivative definition. -/
theorem recoveredPositiveTensor_weakStep :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (m : ℕ), ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (v : ℕ → ASDWeightedGauge.SmoothCore E H atlas g μ A D m)
      (F : ∀ j : Fin m, Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDWeightedGauge.endCoefficientDimension) 0 (j.val+1)) 2 μ),
      (∀ j : Fin m, Tendsto (fun n => EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
        ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis (v n) j)
          atTop (𝓝 (F j))) →
      ∀ (j : Fin m) (hj : j.val+1 < m),
      CovariantWeakSobolev.WeakCovariantDerivative ASDWeightedGauge.EndModel g D.val
        ASDWeightedGauge.endCoefficientBasis
        (EndPositiveJetLimitRecovery.recoveredPositiveTensor E H g μ
          EndPositiveJetLimitRecovery.standardEndBasis F j)
        (EndPositiveJetLimitRecovery.recoveredPositiveTensor E H g μ
          EndPositiveJetLimitRecovery.standardEndBasis F ⟨j.val+1, hj⟩) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D m hμ v F hF j hj
  let j' : Fin m := ⟨j.val+1, hj⟩
  let U := EndPositiveJetLimitRecovery.recoveredPositiveTensor E H g μ
    EndPositiveJetLimitRecovery.standardEndBasis F j
  let V := EndPositiveJetLimitRecovery.recoveredPositiveTensor E H g μ
    EndPositiveJetLimitRecovery.standardEndBasis F j'
  let T : ℕ → _ := fun n => ASDWeightedGauge.gaugeTensor E
    (ASDWeightedGauge.ContinuousGauge.ofSmooth E (v n).val)
  let Un : ℕ → _ := fun n => EndHigherCovariantJets.smoothEndJetTensor E H g A D
    (T n) (v n).property.2.1 (j.val+1)
  let Vn : ℕ → _ := fun n => EndHigherCovariantJets.smoothEndJetTensor E H g A D
    (T n) (v n).property.2.1 ((j.val+1)+1)
  have hU : ∀ a β l, CovariantWeakSobolev.LocallyL2
      (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a)
      (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis U a β l) :=
    fun a β l => recoveredPositiveTensor_locallyL2 E H g μ hμ F j a β l
  have hV : ∀ a β l, CovariantWeakSobolev.LocallyL2
      (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a)
      (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis V a β l) :=
    fun a β l => recoveredPositiveTensor_locallyL2 E H g μ hμ F j' a β l
  have hUn (n : ℕ) : ∀ a β l, CovariantWeakSobolev.LocallyL2
      (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a)
      (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis (Un n) a β l) :=
    fun a β l => coreSmoothJet_locallyL2 E H atlas g μ A D m hμ (v n) j a β l
  have hVn (n : ℕ) : ∀ a β l, CovariantWeakSobolev.LocallyL2
      (CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel
        (V := ASDWeightedGauge.EndFiber E) a)
      (CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis (Vn n) a β l) :=
    fun a β l => coreSmoothJet_locallyL2 E H atlas g μ A D m hμ (v n) j' a β l
  refine ⟨hU, hV, ?_⟩
  intro a i β l test ht hc hs
  let C := tsupport test
  have hC : IsCompact C := hc
  have htC : ContinuousOn test C := ht.continuous.continuousOn
  have hts : Function.support test ⊆ C := subset_closure
  let dtest : Model 4 → ℝ := fun z => fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hdt : ContinuousOn dtest C :=
    ((ht.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const).continuousOn
  have hdts : Function.support dtest ⊆ C :=
    (subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ _)
  let W : Fin ASDWeightedGauge.endCoefficientDimension → Model 4 → ℝ := fun c z =>
    CovariantWeakSobolev.connectionCoefficient ASDWeightedGauge.EndModel D.val
      ASDWeightedGauge.endCoefficientBasis a i l c z * test z
  let Q : Fin (CovariantSobolev.tensorRank 0 (j.val+1)) → Fin 4 → Model 4 → ℝ := fun slot t z =>
    CovariantSobolev.christoffel g a z t i (β slot) * test z
  have hW (c : Fin ASDWeightedGauge.endCoefficientDimension) : ContinuousOn (W c) C :=
    ((EndTensorChartWeakGreen.nativeConnection_chartCoefficient_contDiffOn E H A D a
      ASDWeightedGauge.endCoefficientBasis i l c).continuousOn.mono hs).mul htC
  have hQ (slot : Fin (CovariantSobolev.tensorRank 0 (j.val+1))) (t : Fin 4) : ContinuousOn (Q slot t) C :=
    ((EndTensorChartWeakGreen.christoffel_contDiffOn_chartDomain E H g a t i (β slot)).continuousOn.mono hs).mul htC
  have hWs (c : Fin ASDWeightedGauge.endCoefficientDimension) : Function.support (W c) ⊆ C := by
    intro z hz
    apply hts
    intro hz0
    exact hz (by simp [W, hz0])
  have hQs (slot : Fin (CovariantSobolev.tensorRank 0 (j.val+1))) (t : Fin 4) : Function.support (Q slot t) ⊆ C := by
    intro z hz
    apply hts
    intro hz0
    exact hz (by simp [Q, hz0])
  have hpairU (γ : Fin (CovariantSobolev.tensorRank 0 (j.val+1)) → Fin 4) (c : Fin ASDWeightedGauge.endCoefficientDimension)
      (w : Model 4 → ℝ) (hw : ContinuousOn w C) (hws : Function.support w ⊆ C) :=
    positive_core_global_pairing_limit E H atlas g μ A D m hμ v j (F j) (hF j)
      a γ c C hC hs w hw hws
  have hpairV := positive_core_global_pairing_limit E H atlas g μ A D m hμ v j' (F j') (hF j')
      a (Fin.cases i β) l C hC hs test htC hts
  have hpairA := tendsto_finsetSum Finset.univ (fun c hc' => hpairU β c (W c) (hW c) (hWs c))
  have hpairB := tendsto_finsetSum Finset.univ (fun slot hs' =>
    tendsto_finsetSum Finset.univ (fun t ht' =>
      hpairU (Function.update β slot t) l (Q slot t) (hQ slot t) (hQs slot t)))
  have hpairD := hpairU β l dtest hdt hdts
  have hweaklim := (hpairV.sub hpairA).add hpairB
  have hneg := hpairD.neg
  have hdec := weakPartial_integral_decompose E H g A D U V hU hV a i β l test ht hc hs
  have hdecn (n : ℕ) := weakPartial_integral_decompose E H g A D (Un n) (Vn n)
    (hUn n) (hVn n) a i β l test ht hc hs
  simp only [weakNativePairingRhs, weakDecomposePairingRhs] at hdec hdecn
  have hibp (n : ℕ) := positive_core_consecutive_weakPartial_ibp E H atlas g μ A D m
    (v n) j a i β l test ht hc hs
  have hsame (n : ℕ) :
      (∫ z, CovariantWeakSobolev.weakPartialCoefficient ASDWeightedGauge.EndModel g D.val
        ASDWeightedGauge.endCoefficientBasis (Un n) (Vn n) a i β l z * test z) =
      -(∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis (Un n) a β l z * dtest z) := by
    simpa only [Un, Vn, T, dtest] using hibp n
  have hident : (fun n =>
      (∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis (Vn n) a (Fin.cases i β) l z * test z) -
      (∑ c, ∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis (Un n) a β c z * W c z) +
      ∑ slot, ∑ t, ∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis (Un n) a (Function.update β slot t) l z * Q slot t z) =
      (fun n => -(∫ z, CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
        ASDWeightedGauge.endCoefficientBasis (Un n) a β l z * dtest z)) := by
    funext n
    rw [← hdecn n]
    exact hsame n
  rw [hident] at hweaklim
  have heq := tendsto_nhds_unique hweaklim hneg
  rw [hdec]
  simpa only [U, V, Un, Vn, T, W, Q, dtest,
    EndPositiveJetLimitRecovery.recoveredPositiveTensor_full_value] using heq

/-- For the actual original gauge x, one B106 core sequence v and its actual
    positive Lp limits F converge in every fixed original compact chart. -/
theorem actualGauge_positive_chart_L2_convergence :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (m : ℕ), ASDGeometry.MetricVolumeCondition G g μ →
      ∀ x : ASDWeightedGauge.Gauge E H atlas g μ A D m,
      ∃ (v : ℕ → ASDWeightedGauge.SmoothCore E H atlas g μ A D m)
        (F : ∀ j : Fin m, Lp (CovariantSobolev.JetValue (n := 4)
          (r := ASDWeightedGauge.endCoefficientDimension) 0 (j.val + 1)) 2 μ),
        Tendsto (fun n => ASDWeightedGauge.coreGraphMap E H atlas g μ A D m (v n))
          atTop (𝓝 x.val) ∧
        (∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ q ∂μ, ∀ j : Fin m,
          Tendsto (fun n => EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
            ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis
              (v (s n)) j q) atTop (𝓝 (F j q)) ∧
          Tendsto (fun n => ASDWeightedGauge.positiveJetMap E H atlas g μ A D m
            (v (s n)) j q) atTop (𝓝 (x.val.2 j q))) ∧
        ∀ j : Fin m,
          Tendsto (fun n => EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
            ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis (v n) j)
              atTop (𝓝 (F j)) ∧
          CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
            ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
            (fun q => EndTensorBorelInverse.pointInverse E H g
              EndPositiveJetLimitRecovery.standardEndBasis q (F j q)) =ᵐ[μ] x.val.2 j ∧
          MemLp (CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
            ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
            (fun q => EndTensorBorelInverse.pointInverse E H g
              EndPositiveJetLimitRecovery.standardEndBasis q (F j q))) 2 μ ∧
          ∀ (a : ASDGeometry.Complement G) (β : Fin (CovariantSobolev.tensorRank 0 (j.val + 1)) → Fin 4)
            (l : Fin ASDWeightedGauge.endCoefficientDimension) (C : Set (Model 4)),
          IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain (n := 4)
            ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a →
          MemLp (chartCoefficientExtension E H g EndPositiveJetLimitRecovery.standardEndBasis
            ASDWeightedGauge.endCoefficientBasis (F j) a β l) 2
              ((volume : Measure (Model 4)).restrict C) ∧
          (∀ n, MemLp (fun z =>
            chartCoefficientExtension E H g EndPositiveJetLimitRecovery.standardEndBasis
              ASDWeightedGauge.endCoefficientBasis
              (EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
                ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis
                  (v n) j) a β l z -
            chartCoefficientExtension E H g EndPositiveJetLimitRecovery.standardEndBasis
              ASDWeightedGauge.endCoefficientBasis (F j) a β l z) 2
                ((volume : Measure (Model 4)).restrict C)) ∧
          (∀ n, chartCoefficientExtension E H g EndPositiveJetLimitRecovery.standardEndBasis
            ASDWeightedGauge.endCoefficientBasis
            (EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
              ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis (v n) j) a β l
            =ᵐ[((volume : Measure (Model 4)).restrict C)]
            CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel
              ASDWeightedGauge.endCoefficientBasis
              (EndHigherCovariantJets.smoothEndJetTensor E H g A D
                (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (v n).val))
                (v n).property.2.1 (j.val + 1)) a β l) ∧
          Tendsto (fun n => eLpNorm (fun z =>
            chartCoefficientExtension E H g EndPositiveJetLimitRecovery.standardEndBasis
              ASDWeightedGauge.endCoefficientBasis
              (EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
                ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis
                  (v n) j) a β l z -
            chartCoefficientExtension E H g EndPositiveJetLimitRecovery.standardEndBasis
              ASDWeightedGauge.endCoefficientBasis (F j) a β l z) 2
                ((volume : Measure (Model 4)).restrict C)) atTop (𝓝 0) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D m hμ x
  obtain ⟨v, F, hv, hs, hF⟩ := actualGauge_chartExtensions E H atlas g μ A D m x
  refine ⟨v, F, hv, hs, ?_⟩
  intro j
  refine ⟨(hF j).1, (hF j).2.1, (hF j).2.2.1, ?_⟩
  intro a β l C hC hsub
  refine ⟨chartExtension_memLp E H g μ hμ EndPositiveJetLimitRecovery.standardEndBasis
    ASDWeightedGauge.endCoefficientBasis a β l C hC hsub (F j), ?_, ?_, ?_⟩
  · intro n
    exact chartExtension_sub_memLp E H g μ hμ EndPositiveJetLimitRecovery.standardEndBasis
      ASDWeightedGauge.endCoefficientBasis a β l C hC hsub _ _
  · intro n
    exact coreNativeLp_chartCoefficient_ae E H atlas g μ A D m hμ (v n) j a β l C hC hsub
  · obtain ⟨c, hc, hb⟩ := chartExtension_lebesgue_eLpNorm_bound E H g μ hμ
      EndPositiveJetLimitRecovery.standardEndBasis ASDWeightedGauge.endCoefficientBasis
        a β l C hC hsub
    have hed : Tendsto (fun n => edist
        (EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
          ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis (v n) j)
        (F j)) atTop (𝓝 0) := by
      simpa only [edist_self] using ((hF j).1.edist (tendsto_const_nhds : Tendsto (fun _ : ℕ => F j) atTop (𝓝 (F j))))
    have hc0 : Tendsto (fun n => c * edist
        (EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
          ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis (v n) j)
        (F j)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using ((ENNReal.continuous_const_mul hc).tendsto 0).comp hed
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc0
      (fun _ => bot_le) (fun n => hb _ _)
/-- Actual original gauge closure: one B106 sequence and its common AE
    subsequence recover the stored positive coordinates and satisfy every
    consecutive positive-order original weak covariant derivative step. -/
theorem actualGauge_positive_weakDerivatives :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (m : ℕ), ASDGeometry.MetricVolumeCondition G g μ →
      ∀ x : ASDWeightedGauge.Gauge E H atlas g μ A D m,
      ∃ (v : ℕ → ASDWeightedGauge.SmoothCore E H atlas g μ A D m)
        (F : ∀ j : Fin m, Lp (CovariantSobolev.JetValue (n := 4)
          (r := ASDWeightedGauge.endCoefficientDimension) 0 (j.val+1)) 2 μ)
        (s : ℕ → ℕ), StrictMono s ∧
        Tendsto (fun n => ASDWeightedGauge.coreGraphMap E H atlas g μ A D m (v n))
          atTop (𝓝 x.val) ∧
        (∀ j : Fin m,
          Tendsto (fun n => EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
            ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis (v n) j)
              atTop (𝓝 (F j)) ∧
          CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
            ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
            (fun q => EndTensorBorelInverse.pointInverse E H g
              EndPositiveJetLimitRecovery.standardEndBasis q (F j q)) =ᵐ[μ] x.val.2 j ∧
          MemLp (CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
            ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
            (fun q => EndTensorBorelInverse.pointInverse E H g
              EndPositiveJetLimitRecovery.standardEndBasis q (F j q))) 2 μ) ∧
        (∀ (j : Fin m) (hj : j.val+1 < m),
          CovariantWeakSobolev.WeakCovariantDerivative ASDWeightedGauge.EndModel g D.val
            ASDWeightedGauge.endCoefficientBasis
            (EndPositiveJetLimitRecovery.recoveredPositiveTensor E H g μ
              EndPositiveJetLimitRecovery.standardEndBasis F j)
            (EndPositiveJetLimitRecovery.recoveredPositiveTensor E H g μ
              EndPositiveJetLimitRecovery.standardEndBasis F ⟨j.val+1, hj⟩)) ∧
        ∀ᵐ q ∂μ, ∀ j : Fin m,
          Tendsto (fun n => EndPositiveJetLimitRecovery.coreNativeLp E H atlas g μ A D m
            ASDWeightedGauge.endCoefficientDimension EndPositiveJetLimitRecovery.standardEndBasis
              (v (s n)) j q) atTop (𝓝 (F j q)) ∧
          Tendsto (fun n => ASDWeightedGauge.positiveJetMap E H atlas g μ A D m
            (v (s n)) j q) atTop (𝓝 (x.val.2 j q)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D m hμ x
  obtain ⟨v, F, hv, ⟨s, hs, hsae⟩, hF⟩ := actualGauge_chartExtensions E H atlas g μ A D m x
  refine ⟨v, F, s, hs, hv, ?_, ?_, hsae⟩
  · intro j
    exact ⟨(hF j).1, (hF j).2.1, (hF j).2.2.1⟩
  · exact recoveredPositiveTensor_weakStep E H atlas g μ A D m hμ v F (fun j => (hF j).1)

run_cmd do let e ← IO.getStderr; e.putStrLn "POSITIVE_WEAK_JET:CHART_EXTENSION:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.PositiveWeakJetLimits


