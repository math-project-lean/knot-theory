import KnotHolonomy.ContractRevision20261029.ActualOrdinaryChartIntegral

/-! Restriction of the proved ORIGINAL ordinary chart-volume identity
to an actual compact patch. The image, original measure and positive
Gram density are unchanged; no scalar measurability premise is added. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryCompactIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.ContractRevision20261029.ActualOrdinaryChartIntegral

variable {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
local instance : MeasurableSpace (Complement G) := borel (Complement G)
local instance : BorelSpace (Complement G) := ⟨rfl⟩

theorem ordinaryChart_compact_image (q : Complement G) (P : Set (Model 4))
    (hP : IsCompact P)
    (hPQ : letI := G.ambientCharts; P ⊆ (extChartAt (𝓡 4) q).target) :
    letI := G.ambientCharts
    IsCompact ((extChartAt (𝓡 4) q).symm '' P) ∧
      (extChartAt (𝓡 4) q).symm '' P ⊆ (extChartAt (𝓡 4) q).source := by
  letI := G.ambientCharts
  refine ⟨hP.image_of_continuousOn ((continuousOn_extChartAt_symm (I := 𝓡 4) q).mono hPQ),?_⟩
  rintro x ⟨z,hz,rfl⟩
  exact (extChartAt (𝓡 4) q).map_target (hPQ hz)

theorem ordinaryChart_symm_mem_image (q : Complement G) (P : Set (Model 4))
    (hPQ : letI := G.ambientCharts; P ⊆ (extChartAt (𝓡 4) q).target)
    (z : Model 4)
    (hz : letI := G.ambientCharts; z ∈ (extChartAt (𝓡 4) q).target) :
    letI := G.ambientCharts
    (extChartAt (𝓡 4) q).symm z ∈ (extChartAt (𝓡 4) q).symm '' P ↔ z ∈ P := by
  letI := G.ambientCharts
  constructor
  · rintro ⟨y,hy,h⟩
    have he := congrArg (extChartAt (𝓡 4) q) h
    rw [(extChartAt (𝓡 4) q).right_inv (hPQ hy),
      (extChartAt (𝓡 4) q).right_inv hz] at he
    simpa only [he] using hy
  · intro h
    exact ⟨z,h,rfl⟩

theorem actualOrdinaryChart_compact_integral (g : Metric G) (mu : VolumeMeasure G)
    (hmu : MetricVolumeCondition G g mu) (q : Complement G)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPQ : letI := G.ambientCharts; P ⊆ (extChartAt (𝓡 4) q).target)
    (f : Complement G → ℝ) :
    letI := G.ambientCharts
    (∫ x in (extChartAt (𝓡 4) q).symm '' P, f x ∂mu) =
      ∫ z in P, Real.sqrt (chartMetricGram G g q z).det *
        f ((extChartAt (𝓡 4) q).symm z) := by
  letI := G.ambientCharts
  let C := (extChartAt (𝓡 4) q).symm '' P
  have hC := (ordinaryChart_compact_image G q P hP hPQ).1
  have hCS := (ordinaryChart_compact_image G q P hP hPQ).2
  have h := actualOrdinaryChart_physical_integral G g mu hmu q (C.indicator f)
  have hleft : (∫ x in (extChartAt (𝓡 4) q).source, C.indicator f x ∂mu) = ∫ x in C, f x ∂mu := by
    rw [integral_indicator hC.measurableSet,Measure.restrict_restrict hC.measurableSet,
      inter_eq_left.mpr hCS]
  rw [hleft] at h
  calc
    _ = ∫ z in (extChartAt (𝓡 4) q).target,
        Real.sqrt (chartMetricGram G g q z).det * C.indicator f ((extChartAt (𝓡 4) q).symm z) := h
    _ = ∫ z in (extChartAt (𝓡 4) q).target,
        P.indicator (fun y => Real.sqrt (chartMetricGram G g q y).det *
          f ((extChartAt (𝓡 4) q).symm y)) z := by
      apply setIntegral_congr_fun (isOpen_extChartAt_target (I := 𝓡 4) q).measurableSet
      intro z hz
      have hm := ordinaryChart_symm_mem_image G q P hPQ z hz
      change Real.sqrt (chartMetricGram G g q z).det *
        ((extChartAt (𝓡 4) q).symm '' P).indicator f ((extChartAt (𝓡 4) q).symm z) = _
      by_cases hzP : z ∈ P
      · rw [Set.indicator_of_mem (hm.mpr hzP),Set.indicator_of_mem hzP]
      · rw [Set.indicator_of_notMem (fun hc => hzP (hm.mp hc)),Set.indicator_of_notMem hzP,mul_zero]
    _ = _ := by
      rw [integral_indicator hP.measurableSet,Measure.restrict_restrict hP.measurableSet,
        inter_eq_left.mpr hPQ]


theorem actualOrdinaryChart_physical_integrable_iff (g : Metric G) (mu : VolumeMeasure G)
    (hmu : MetricVolumeCondition G g mu) (q : Complement G) (f : Complement G → ℝ) :
    letI := G.ambientCharts
    IntegrableOn f (extChartAt (𝓡 4) q).source mu ↔
      IntegrableOn (fun z => Real.sqrt (chartMetricGram G g q z).det *
        f ((extChartAt (𝓡 4) q).symm z)) (extChartAt (𝓡 4) q).target := by
  letI := G.ambientCharts
  have heq : (fun x => f ((extChartAt (𝓡 4) q).symm (extChartAt (𝓡 4) q x))) =ᵐ[
      mu.restrict (extChartAt (𝓡 4) q).source] f := by
    filter_upwards [ae_restrict_mem (isOpen_extChartAt_source (I := 𝓡 4) q).measurableSet] with x hx
    rw [(extChartAt (𝓡 4) q).left_inv hx]
  exact (integrable_congr heq).symm.trans
    (actualOrdinaryChart_integrable_iff G g mu hmu q (fun z => f ((extChartAt (𝓡 4) q).symm z)))

theorem actualOrdinaryChart_compact_integrable_iff (g : Metric G) (mu : VolumeMeasure G)
    (hmu : MetricVolumeCondition G g mu) (q : Complement G)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPQ : letI := G.ambientCharts; P ⊆ (extChartAt (𝓡 4) q).target)
    (f : Complement G → ℝ) :
    letI := G.ambientCharts
    IntegrableOn f ((extChartAt (𝓡 4) q).symm '' P) mu ↔
      IntegrableOn (fun z => Real.sqrt (chartMetricGram G g q z).det *
        f ((extChartAt (𝓡 4) q).symm z)) P := by
  letI := G.ambientCharts
  let C := (extChartAt (𝓡 4) q).symm '' P
  have hC := (ordinaryChart_compact_image G q P hP hPQ).1
  have hCS := (ordinaryChart_compact_image G q P hP hPQ).2
  have hleft : IntegrableOn (C.indicator f) (extChartAt (𝓡 4) q).source mu ↔
      IntegrableOn f C mu := by
    change Integrable (C.indicator f) (mu.restrict (extChartAt (𝓡 4) q).source) ↔
      Integrable f (mu.restrict C)
    rw [integrable_indicator_iff hC.measurableSet]
    change Integrable f ((mu.restrict (extChartAt (𝓡 4) q).source).restrict C) ↔ _
    rw [Measure.restrict_restrict hC.measurableSet,inter_eq_left.mpr hCS]
  have heq : (fun z => Real.sqrt (chartMetricGram G g q z).det *
      C.indicator f ((extChartAt (𝓡 4) q).symm z)) =ᵐ[
        volume.restrict (extChartAt (𝓡 4) q).target]
      P.indicator (fun z => Real.sqrt (chartMetricGram G g q z).det *
        f ((extChartAt (𝓡 4) q).symm z)) := by
    filter_upwards [ae_restrict_mem (isOpen_extChartAt_target (I := 𝓡 4) q).measurableSet] with z hz
    have hm := ordinaryChart_symm_mem_image G q P hPQ z hz
    change Real.sqrt (chartMetricGram G g q z).det *
      ((extChartAt (𝓡 4) q).symm '' P).indicator f ((extChartAt (𝓡 4) q).symm z) = _
    by_cases hzP : z ∈ P
    · rw [Set.indicator_of_mem (hm.mpr hzP),Set.indicator_of_mem hzP]
    · rw [Set.indicator_of_notMem (fun hc => hzP (hm.mp hc)),Set.indicator_of_notMem hzP,mul_zero]
  have hright : IntegrableOn (P.indicator (fun z => Real.sqrt (chartMetricGram G g q z).det *
      f ((extChartAt (𝓡 4) q).symm z))) (extChartAt (𝓡 4) q).target ↔
      IntegrableOn (fun z => Real.sqrt (chartMetricGram G g q z).det *
        f ((extChartAt (𝓡 4) q).symm z)) P := by
    unfold IntegrableOn
    rw [integrable_indicator_iff hP.measurableSet]
    change Integrable _ ((volume.restrict (extChartAt (𝓡 4) q).target).restrict P) ↔ _
    rw [Measure.restrict_restrict hP.measurableSet,inter_eq_left.mpr hPQ]
  exact hleft.symm.trans ((actualOrdinaryChart_physical_integrable_iff G g mu hmu q (C.indicator f)).trans
    ((integrable_congr heq).trans hright))

#print axioms actualOrdinaryChart_physical_integrable_iff
#print axioms actualOrdinaryChart_compact_integrable_iff

#print axioms ordinaryChart_compact_image
#print axioms ordinaryChart_symm_mem_image
#print axioms actualOrdinaryChart_compact_integral
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryCompactIntegral
end

