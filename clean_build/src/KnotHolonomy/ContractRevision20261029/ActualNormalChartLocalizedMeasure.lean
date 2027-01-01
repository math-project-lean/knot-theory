import KnotHolonomy.ContractRevision20261029.ActualNormalChartIntegralTransfer

/-!
Localization of the proved actual normal-chart measure identity to every
measurable subset of its genuine source. This retains the literal image in
the SAME complement and the SAME original physical measure, so a compact
normal-disk pairing can be used without replacing the chart target.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261020.NativeRiemannianPartialChartMeasure
open KnotHolonomy.ContractRevision20261020.NativeNormalComplementChart
open KnotHolonomy.ContractRevision20261020.NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261029.ActualNormalChartIntegralTransfer

namespace KnotHolonomy.ContractRevision20261029.ActualNormalChartLocalizedMeasure
variable {K : Representative} {d : ImmersedDisk K} (G : Geometry d)
local instance : MeasurableSpace (Complement G) := borel (Complement G)
local instance : BorelSpace (Complement G) := ⟨rfl⟩

theorem chart_source_measurableEmbedding
    (e : OpenPartialHomeomorph (Model 4) (Complement G)) :
    MeasurableEmbedding (fun z : e.source => e z.val) :=
  (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).comp
    e.toHomeomorphSourceTarget.toMeasurableEquiv.measurableEmbedding

theorem chart_image_measurable
    (e : OpenPartialHomeomorph (Model 4) (Complement G))
    (A : Set (Model 4)) (hA : MeasurableSet A) (hAs : A ⊆ e.source) :
    MeasurableSet (e '' A) := by
  have h := (chart_source_measurableEmbedding G e).measurableSet_image'
    (hA.preimage measurable_subtype_coe)
  have heq : (fun z : e.source => e z.val) ''
      ((Subtype.val : e.source → Model 4) ⁻¹' A) = e '' A := by
    ext q
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hAs hz⟩,hz,rfl⟩
  rwa [heq] at h

theorem chart_inverse_mem_iff
    (e : OpenPartialHomeomorph (Model 4) (Complement G))
    (A : Set (Model 4)) (hAs : A ⊆ e.source) (q : Complement G) (hq : q ∈ e.target) :
    e.symm q ∈ A ↔ q ∈ e '' A := by
  constructor
  · intro h
    exact ⟨e.symm q,h,e.right_inv hq⟩
  · rintro ⟨z,hz,hzq⟩
    rw [← hzq,e.left_inv (hAs hz)]
    exact hz

theorem chart_indicator_inverse
    (e : OpenPartialHomeomorph (Model 4) (Complement G))
    (A : Set (Model 4)) (hAs : A ⊆ e.source) (f : Model 4 → ℝ)
    (q : Complement G) (hq : q ∈ e.target) :
    A.indicator f (e.symm q) = (e '' A).indicator (fun y => f (e.symm y)) q := by
  classical
  by_cases hz : e.symm q ∈ A
  · rw [indicator_of_mem hz,
      indicator_of_mem ((chart_inverse_mem_iff G e A hAs q hq).mp hz)]
  · rw [indicator_of_notMem hz,
      indicator_of_notMem (mt (chart_inverse_mem_iff G e A hAs q hq).mpr hz)]

theorem actualPartialChartMeasure_integral_subset
    (mu : VolumeMeasure G) (e : OpenPartialHomeomorph (Model 4) (Complement G))
    (A : Set (Model 4)) (hA : MeasurableSet A) (hAs : A ⊆ e.source) (f : Model 4 → ℝ) :
    (∫ z in A, f z ∂actualPartialChartMeasure G mu e) =
      ∫ q in e '' A, f (e.symm q) ∂mu := by
  have hi := chart_image_measurable G e A hA hAs
  have hit : e '' A ⊆ e.target := fun _ h => by
    rcases h with ⟨z,hz,rfl⟩
    exact e.map_source (hAs hz)
  rw [← integral_indicator hA, actualPartialChartMeasure_integral G mu e]
  calc
    _ = ∫ q in e.target, (e '' A).indicator (fun y => f (e.symm y)) q ∂mu := by
      apply setIntegral_congr_fun e.open_target.measurableSet
      exact fun q hq => chart_indicator_inverse G e A hAs f q hq
    _ = _ := by rw [setIntegral_indicator hi, inter_eq_right.mpr hit]

theorem actualPartialChartMeasure_integrable_subset
    (mu : VolumeMeasure G) (e : OpenPartialHomeomorph (Model 4) (Complement G))
    (A : Set (Model 4)) (hA : MeasurableSet A) (hAs : A ⊆ e.source) (f : Model 4 → ℝ) :
    IntegrableOn f A (actualPartialChartMeasure G mu e) ↔
      IntegrableOn (fun q => f (e.symm q)) (e '' A) mu := by
  have hi := chart_image_measurable G e A hA hAs
  have hit : e '' A ⊆ e.target := fun _ h => by
    rcases h with ⟨z,hz,rfl⟩
    exact e.map_source (hAs hz)
  have h := actualPartialChartMeasure_integrable_iff G mu e (A.indicator f)
  rw [integrable_indicator_iff hA] at h
  have heq : (fun q => A.indicator f (e.symm q)) =ᵐ[mu.restrict e.target]
      (e '' A).indicator (fun q => f (e.symm q)) := by
    filter_upwards [ae_restrict_mem e.open_target.measurableSet] with q hq
    exact chart_indicator_inverse G e A hAs f q hq
  exact h.trans ((integrable_congr heq).trans (by
    change IntegrableOn ((e '' A).indicator (fun q => f (e.symm q))) e.target mu ↔ _
    rw [integrableOn_indicator_iff hi, inter_eq_left.mpr hit]))

variable (nu : ℕ) (hnu : 0 < nu) (D : MetricData G) (hD : ConeNormalForm G nu D)
    (mu : VolumeMeasure G) (hmu : MetricVolumeCondition G D.metric mu)
    (q0 : Complement G) (s : Surface d)
include hnu hD hmu

theorem actualNormalChart_integral_on_subset
    (A : Set (Model 4)) (hA : MeasurableSet A)
    (hAs : A ⊆ (actualNormalComplementChart G (D.normalCharts s) q0).source)
    (f : Model 4 → ℝ) :
    let e := actualNormalComplementChart G (D.normalCharts s) q0
    (∫ q in e '' A, f (e.symm q) ∂mu) =
      ∫ z in A, actualNormalSurfaceDensity nu (D.surfaceMetrics s) z * f z := by
  dsimp only
  rw [← actualPartialChartMeasure_integral_subset G mu _ A hA hAs f,
    actualNormalChartMeasure_eq_full_density G nu hnu D hD mu hmu q0 s,
    Measure.restrict_restrict hA, inter_eq_left.mpr hAs, restrict_withDensity hA]
  have hRho : Measurable (fun z => ENNReal.ofReal
      (actualNormalSurfaceDensity nu (D.surfaceMetrics s) z)) :=
    (actualNormalSurfaceDensity_continuous nu (D.surfaceMetrics s)).measurable.ennreal_ofReal
  have h := integral_withDensity_eq_integral_toReal_smul hRho
    (μ := volume.restrict A) (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f
  simpa only [ENNReal.toReal_ofReal
    (actualNormalSurfaceDensity_nonneg nu (D.surfaceMetrics s) _), smul_eq_mul] using h

theorem actualNormalChart_integrable_on_subset_iff
    (A : Set (Model 4)) (hA : MeasurableSet A)
    (hAs : A ⊆ (actualNormalComplementChart G (D.normalCharts s) q0).source)
    (f : Model 4 → ℝ) :
    let e := actualNormalComplementChart G (D.normalCharts s) q0
    IntegrableOn (fun q => f (e.symm q)) (e '' A) mu ↔
      IntegrableOn (fun z => actualNormalSurfaceDensity nu (D.surfaceMetrics s) z * f z) A := by
  dsimp only
  rw [← actualPartialChartMeasure_integrable_subset G mu _ A hA hAs f,
    IntegrableOn, actualNormalChartMeasure_eq_full_density G nu hnu D hD mu hmu q0 s,
    Measure.restrict_restrict hA, inter_eq_left.mpr hAs, restrict_withDensity hA]
  have hRho : Measurable (fun z => ENNReal.ofReal
      (actualNormalSurfaceDensity nu (D.surfaceMetrics s) z)) :=
    (actualNormalSurfaceDensity_continuous nu (D.surfaceMetrics s)).measurable.ennreal_ofReal
  have h := integrable_withDensity_iff_integrable_smul' (E := ℝ) hRho
    (μ := volume.restrict A) (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) (g := f)
  simpa only [IntegrableOn, ENNReal.toReal_ofReal
    (actualNormalSurfaceDensity_nonneg nu (D.surfaceMetrics s) _), smul_eq_mul] using h

#print axioms chart_image_measurable
#print axioms actualPartialChartMeasure_integral_subset
#print axioms actualPartialChartMeasure_integrable_subset
#print axioms actualNormalChart_integral_on_subset
#print axioms actualNormalChart_integrable_on_subset_iff
end KnotHolonomy.ContractRevision20261029.ActualNormalChartLocalizedMeasure
end
