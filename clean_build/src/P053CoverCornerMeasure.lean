import P037GlobalMetricTransport
import P053NativeChartMeasure
import P053NoncompactMetricMeasureIsometry

/-! The unchanged raw native chart measure is the original corner-chart
metric measure when the point chart is one of the actual cover charts.
This is a readback theorem; it does not define a replacement measure. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
open Set Function Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261109
open SourcePositiveMetricGram SourceChartMetricDensity SourceCornerChartMeasure
namespace P053.CoverCornerMeasure
open P037NativeAtlas P037GlobalMetric P037MetricGluing
universe u
variable {M ι : Type u} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {m : ℕ} [ChartedSpace (NativeE m) M]
  [IsManifold 𝓘(ℝ,NativeE m) ∞ M]
  (C : ι → PartialDiffeomorph 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (cover : ∀ p : M, ∃ i, p ∈ (C i).source)
  (g : NativeMetricData (ofDiffeomorphicCover 𝓘(ℝ,NativeE m) C cover))
local notation "A" => ofDiffeomorphicCover 𝓘(ℝ,NativeE m) C cover
local notation "T" => tangentTensor 𝓘(ℝ,NativeE m) C cover g
local notation "b" => (EuclideanSpace.basisFun (Fin m) ℝ).toBasis

theorem density (p : M) (i : ι)
    (hi : (C i).toOpenPartialHomeomorph = chartAt (NativeE m) p)
    (z : NativeE m) (hz : z ∈ (C i).target) :
    chartMetricDensity 𝓘(ℝ,NativeE m) b T p z = I06956.metricDensity g i z := by
  change metricDensity b (metricChartTensor 𝓘(ℝ,NativeE m) T p z) = metricDensity b (g.tensor i z)
  congr 1
  ext v w
  change T ((chartAt (NativeE m) p).symm z)
      (mfderiv 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m) (chartAt (NativeE m) p).symm z v)
      (mfderiv 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m) (chartAt (NativeE m) p).symm z w) = _
  rw [← hi]
  exact tangentTensor_chart 𝓘(ℝ,NativeE m) C cover g i z hz v w

variable (hchart : ∀ p : M, ∃ i : ι, (C i).toOpenPartialHomeomorph = chartAt (NativeE m) p)

include hchart in
theorem density_continuous (p : M) :
    ContinuousOn (chartMetricDensity 𝓘(ℝ,NativeE m) b T p) (chartAt (NativeE m) p).target := by
  obtain ⟨i,hi⟩ := hchart p
  rw [← hi]
  exact (I06956.metricDensity_smooth g i).continuousOn.congr (fun z hz => density C cover g p i hi z hz)

variable (mu : Measure M)
  (hmap : ∀ i,
    Measure.map ((ofDiffeomorphicCover 𝓘(ℝ,NativeE m) C cover).projection i)
      (P053.NativeChartMeasure.coordinateMeasure (ofDiffeomorphicCover 𝓘(ℝ,NativeE m) C cover) i
        (fun z => (((ofDiffeomorphicCover 𝓘(ℝ,NativeE m) C cover).order i : ℝ)⁻¹) *
          I06956.metricDensity g i z)) =
      mu.restrict ((ofDiffeomorphicCover 𝓘(ℝ,NativeE m) C cover).projection i ''
        (ofDiffeomorphicCover 𝓘(ℝ,NativeE m) C cover).domain i))

include hchart hmap in
theorem measure_readback (p : M) :
    mu.restrict (chartAt (NativeE m) p).source =
      cornerChartMeasure 𝓘(ℝ,NativeE m) volume b T p := by
  obtain ⟨i,hi⟩ := hchart p
  have hm := hmap i
  have ho : (A).order i = 1 := rfl
  unfold P053.NativeChartMeasure.coordinateMeasure at hm
  simp only [ho,Nat.cast_one,inv_one,one_mul] at hm
  change Measure.map (C i).symm
    (((volume : Measure (NativeE m)).restrict (C i).target).withDensity
      (fun z => ENNReal.ofReal (I06956.metricDensity g i z))) =
      mu.restrict ((C i).symm '' (C i).target) at hm
  have hfoot : ((C i).symm : NativeE m → M) '' (C i).target = (C i).source :=
    (C i).symm.toOpenPartialHomeomorph.image_source_eq_target
  have hm' := hm.trans (congrArg mu.restrict hfoot)
  erw [← hi,← hm']
  unfold cornerChartMeasure cornerChartPoint cornerChartTarget cornerChartDensity
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,Set.image_id]
  erw [← hi]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (C i).open_target.measurableSet] with z hz
  exact congrArg ENNReal.ofReal (density C cover g p i hi z hz).symm

#print axioms density
#print axioms density_continuous
#print axioms measure_readback
end P053.CoverCornerMeasure
