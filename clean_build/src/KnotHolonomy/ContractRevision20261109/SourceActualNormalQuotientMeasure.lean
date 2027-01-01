import KnotHolonomy.ContractRevision20261109.SourceNormalDeckAverage

/-! The SAME original full normal chart, including its axis, with the exact
cover density nu*rho and normalized pushforward to the original S.measure.
No global covering space and no new geometric/measure witness is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function MeasureTheory Bundle Manifold
open scoped Topology ENNReal Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceActualNormalQuotientMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeNormalChartVolume NativeNormalSurfaceDensityBounds
open NativeNormalCoverPhysicalIntegration NativeNormalCoverAlmostEverywhere
open NativeNormalComplementChart NativeOrbifoldBaseDifferential
open SourceNormalDeckAlgebra SourceNormalDeckAction SourceNormalDeckLp
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (Complement S.completion) := borel _
local instance : BorelSpace (Complement S.completion) := ⟨rfl⟩

def actualNormalBaseDensity (s : Completion.Surface d) (z : Model 4) : ℝ≥0∞ :=
  ENNReal.ofReal (actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z)

def actualNormalBaseMeasure (s : Completion.Surface d) : Measure (Model 4) :=
  (volume.withDensity (actualNormalBaseDensity S s)).restrict
    (uniformizingSource S.completion nu (S.atlas.charts s).chart)

/-- The actual smooth covering metric has density nu*rho. The nu factor is
kept in the upstairs measure; the quotient kernel itself is an unaveraged sum. -/
def actualNormalUpstairsMeasure (s : Completion.Surface d) : Measure (Model 4) :=
  (nu : ℝ≥0∞) • actualNormalBaseMeasure S s

def actualNormalProjection (q0 : Complement S.completion)
    (s : Completion.Surface d) : Model 4 → Complement S.completion :=
  coverBaseExtension S.bundle (S.atlas.charts s) q0

def actualNormalPhysicalPatch (s : Completion.Surface d) : Set (Complement S.completion) :=
  (Subtype.val : Complement S.completion → Completion.Ambient d) ⁻¹'
    (S.atlas.charts s).chart.chart.target

theorem actualNormalBaseDensity_measurable (s : Completion.Surface d) :
    Measurable (actualNormalBaseDensity S s) :=
  ENNReal.measurable_ofReal.comp
    (actualNormalSurfaceDensity_continuous nu (S.metricData.surfaceMetrics s)).measurable

theorem actualNormalPhysicalPatch_measurable (s : Completion.Surface d) :
    MeasurableSet (actualNormalPhysicalPatch S s) := by
  have h : IsOpen (actualNormalPhysicalPatch S s) :=
    (S.atlas.charts s).chart.chart.open_target.preimage
      (continuous_subtype_val : Continuous
        (Subtype.val : Complement S.completion → Completion.Ambient d))
  exact h.measurableSet

theorem actualNormalProjection_measurable (q0 : Complement S.completion)
    (s : Completion.Surface d) : Measurable (actualNormalProjection S q0 s) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact ((coverPoint_contMDiff S.bundle (S.atlas.charts s)).continuous.measurable).dite
    measurable_const (S.atlas.charts s).offAxis_open.measurableSet

theorem actualNormalProjection_at_cover (q0 : Complement S.completion)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    actualNormalProjection S q0 s z.val = coverPoint nu (S.atlas.charts s).chart z :=
  coverBaseExtension_apply S.bundle (S.atlas.charts s) q0 z

theorem actualNormalBaseMeasure_offAxis (s : Completion.Surface d) :
    actualNormalBaseMeasure S s =
      (volume.withDensity (actualNormalBaseDensity S s)).restrict
        (OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) := by
  apply Measure.restrict_congr_set
  apply (ae_withDensity_iff (actualNormalBaseDensity_measurable S s)).2
  filter_upwards [actualNormalProjection_ne_zero_ae] with z hn hnonzero
  exact propext ⟨fun hz => actualOffAxisSource_mem_of_normalProjection_ne_zero
    S.completion nu (S.atlas.charts s).chart z hz hn, fun hz => hz.1⟩

theorem actualNormalUpstairsMeasure_density (s : Completion.Surface d) :
    actualNormalUpstairsMeasure S s =
      (volume.withDensity (fun z => ENNReal.ofReal ((nu : ℝ) *
        actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z))).restrict
        (uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  have he : (fun z => ENNReal.ofReal ((nu : ℝ) *
      actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z)) =
      (nu : ℝ≥0∞) • actualNormalBaseDensity S s := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, actualNormalBaseDensity,
      ENNReal.ofReal_mul (Nat.cast_nonneg nu), ENNReal.ofReal_natCast]
  rw [he, withDensity_smul _ (actualNormalBaseDensity_measurable S s), Measure.restrict_smul]
  rfl

theorem actualBaseCoordinates_deck (k : ℤ) (z : Model 4) :
    baseCoordinates (deckCoordinates nu k z) = baseCoordinates z := by
  rw [actualDeckCoordinates_coordinates]
  ext i
  fin_cases i <;> simp [baseCoordinates]

theorem actualNormalBaseDensity_deck (s : Completion.Surface d) (k : ℤ)
    (z : Model 4) :
    actualNormalBaseDensity S s (deckCoordinates nu k z) = actualNormalBaseDensity S s z := by
  have he : NativeConeVolumeDeterminant.actualSurfaceGram (S.metricData.surfaceMetrics s)
      (deckCoordinates nu k z) =
      NativeConeVolumeDeterminant.actualSurfaceGram (S.metricData.surfaceMetrics s) z := by
    exact congrArg (fun x : Model 2 => fun i j : Fin 2 =>
      (S.metricData.surfaceMetrics s).tensor x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.basisFun (Fin 2) ℝ i))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.basisFun (Fin 2) ℝ j)))
      (actualBaseCoordinates_deck (nu := nu) k z)
  simp only [actualNormalBaseDensity, actualNormalSurfaceDensity, he]

theorem actualNormalSource_deck_preimage (s : Completion.Surface d) (k : ℤ) :
    deckCoordinates nu k ⁻¹' uniformizingSource S.completion nu (S.atlas.charts s).chart =
      uniformizingSource S.completion nu (S.atlas.charts s).chart := by
  ext z
  constructor
  · intro hz
    have h := (S.atlas.charts s).deck_source (-k) _ hz
    simpa only [actualDeckCoordinates_neg_cancel] using h
  · exact (S.atlas.charts s).deck_source k z

theorem actualNormalBaseMeasure_deck (s : Completion.Surface d) (k : ℤ) :
    MeasurePreserving (deckCoordinates nu k) (actualNormalBaseMeasure S s)
      (actualNormalBaseMeasure S s) := by
  have hp := actualDeckCoordinates_measurePreserving nu k
  have hd : MeasurePreserving (deckCoordinates nu k)
      (volume.withDensity (actualNormalBaseDensity S s))
      (volume.withDensity (actualNormalBaseDensity S s)) := by
    refine ⟨hp.measurable, ?_⟩
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply hp.measurable hA, withDensity_apply _ (hA.preimage hp.measurable),
      withDensity_apply _ hA]
    simpa only [actualNormalBaseDensity_deck] using
      hp.setLIntegral_comp_preimage hA (actualNormalBaseDensity_measurable S s)
  have h := hd.restrict_preimage
    (uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart).measurableSet
  rw [actualNormalSource_deck_preimage] at h
  exact h

theorem actualNormalUpstairsMeasure_deck (s : Completion.Surface d) (k : ℤ) :
    MeasurePreserving (deckCoordinates nu k) (actualNormalUpstairsMeasure S s)
      (actualNormalUpstairsMeasure S s) := by
  have h := actualNormalBaseMeasure_deck S s k
  refine ⟨h.measurable, ?_⟩
  rw [actualNormalUpstairsMeasure, Measure.map_smul _ h.aemeasurable, h.map_eq]

theorem actualNormalBaseMeasure_map (hS : S.GeometryConditions)
    (q0 : Complement S.completion) (s : Completion.Surface d) :
    Measure.map (actualNormalProjection S q0 s) (actualNormalBaseMeasure S s) =
      S.measure.restrict (actualNormalPhysicalPatch S s) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map' hf.aemeasurable (actualNormalProjection_measurable S q0 s).aemeasurable,
    actualNormalBaseMeasure_offAxis]
  rw [restrict_withDensity (S.atlas.charts s).offAxis_open.measurableSet]
  rw [lintegral_withDensity_eq_lintegral_mul _
    (actualNormalBaseDensity_measurable S s)
    (g := fun z => f (actualNormalProjection S q0 s z))
    (hf.comp (actualNormalProjection_measurable S q0 s))]
  let e := actualNormalComplementChart S.completion (S.metricData.normalCharts s) q0
  have h := actualNormalCover_lintegral_density S.completion nu hS.metric.1 S.metricData
    hS.metric.2.1 S.measure hS.volume q0 s e.source e.open_source.measurableSet
    (subset_refl _) f hf
  rw [actualNormalCover_source_preimage] at h
  have him : e '' e.source = e.target := e.image_source_eq_target
  rw [him] at h
  dsimp only [e] at h
  rw [← hS.atlasReduction.1 s] at h
  have ht : (actualNormalComplementChart S.completion (S.atlas.charts s).chart q0).target =
      actualNormalPhysicalPatch S s := by
    simp only [actualNormalComplementChart, OpenPartialHomeomorph.trans_target,
      OpenPartialHomeomorph.symm_target,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source,
      Set.univ_inter, actualNormalPhysicalPatch]
    rfl
  rw [ht] at h
  refine (setLIntegral_congr_fun (S.atlas.charts s).offAxis_open.measurableSet
    (fun z hz => ?_)).trans h
  simp only [Pi.mul_apply, actualNormalBaseDensity]
  congr 2
  exact (actualNormalProjection_at_cover S q0 s ⟨z,hz⟩).trans
    (actualNormalCover_chart_point S.completion nu (S.atlas.charts s).chart q0 ⟨z,hz⟩).symm

theorem actualNormalUpstairsMeasure_map (hS : S.GeometryConditions)
    (q0 : Complement S.completion) (s : Completion.Surface d) :
    Measure.map (actualNormalProjection S q0 s) (actualNormalUpstairsMeasure S s) =
      (nu : ℝ≥0∞) • S.measure.restrict (actualNormalPhysicalPatch S s) := by
  rw [actualNormalUpstairsMeasure,
    Measure.map_smul _ (actualNormalProjection_measurable S q0 s).aemeasurable,
    actualNormalBaseMeasure_map S hS q0 s]

theorem actualNormalPhysicalMeasure_eq_normalized_map (hS : S.GeometryConditions)
    (q0 : Complement S.completion) (s : Completion.Surface d) :
    S.measure.restrict (actualNormalPhysicalPatch S s) =
      (nu : ℝ≥0∞)⁻¹ • Measure.map (actualNormalProjection S q0 s)
        (actualNormalUpstairsMeasure S s) := by
  rw [actualNormalUpstairsMeasure_map S hS q0 s, smul_smul,
    ENNReal.inv_mul_cancel (by exact_mod_cast hS.metric.1.ne') (ENNReal.natCast_ne_top nu),
    one_smul]

end KnotHolonomy.ContractRevision20261109.SourceActualNormalQuotientMeasure
