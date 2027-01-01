import P053MetricDensityChange
import P053PartialChartImageReadback
import P037OrientedGeometry
import I06956ActualMetricProjection

/-! Exact density transport for the existing orientation refinement.
The original sign component and its prescribed linear reflection are
used literally; no orientation value is assumed to be positive. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option maxRecDepth 4096
open Set Function MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
namespace P053.OrientedChartMeasure
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037NativeAtlas P037OrientedCharts P037OrientedGeometry
universe u v w
variable {M ι : Type u} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {EM : Type v} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type w} [TopologicalSpace HM] [ChartedSpace HM M]
  (I : ModelWithCorners ℝ EM HM)
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (cover : ∀ p : M, ∃ i, p ∈ (C i).source) (cal : CalibrationData I C)
  (g : NativeMetricData (ofDiffeomorphicCover I C cover)) (μ : Measure M)
local notation "G" => P037OrientedGeometry.metric I C cal cover g
local notation "D" => P037OrientedGeometry.charts I C cal

theorem inverse_map
    (hraw : ∀ i, Measure.map (C i).symm
      ((volume.restrict (C i).target).withDensity
        (fun z => ENNReal.ofReal (I06956.metricDensity g i z))) =
      μ.restrict (C i).source)
    (a : ι × Bool) :
    Measure.map (D a).symm
      ((volume.restrict (D a).target).withDensity
        (fun z => ENNReal.ofReal (I06956.metricDensity G a z))) =
      μ.restrict (D a).source := by
  let L := (signEquiv (m := 4) a.2).symm
  let e := L.toDiffeomorph.toPartialDiffeomorph
  let ν : Measure (NativeE 4) := volume.withDensity
    (fun z => ENNReal.ofReal (I06956.metricDensity g a.1 z))
  let refinedMeasure : Measure (NativeE 4) := volume.withDensity
    (fun z => ENNReal.ofReal (I06956.metricDensity G a z))
  have hraw' : Measure.map (C a.1).symm (ν.restrict (C a.1).target) =
      μ.restrict (C a.1).source := by
    dsimp only [ν]
    rw [restrict_withDensity (C a.1).open_target.measurableSet]
    exact hraw a.1
  have hm : ∀ z ∈ e.source, ∀ v w,
      g.tensor a.1 (e z) (fderiv ℝ e z v) (fderiv ℝ e z w) =
        (G).tensor a z v w := by
    intro z hz v w
    change g.tensor a.1 (L z) (fderiv ℝ L z v) (fderiv ℝ L z w) = _
    rw [L.hasFDerivAt.fderiv]
    exact (P037OrientedGeometry.metric_all_slots I C cal cover g a z v w).symm
  have himage (Q : Set (NativeE 4)) (hQ : MeasurableSet Q)
      (hsub : Q ⊆ (D a).target) : μ ((D a).symm '' Q) = refinedMeasure Q := by
    have hLQ : MeasurableSet (L '' Q) :=
      L.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hQ
    have hLsub : L '' Q ⊆ (C a.1).target := by
      rintro _ ⟨z,hz,rfl⟩
      have hpa : (D a).symm z ∈ (C a.1).source := by
        apply signSource_subset I C cal.sign a.1 a.2
        have h := (D a).map_target (hsub hz)
        rwa [P037OrientedGeometry.charts,refinedChart_source] at h
      have hv : C a.1 ((D a).symm z) = L z := by
        apply (signEquiv (m := 4) a.2).injective
        exact ((D a).right_inv (hsub hz)).trans
          ((signEquiv (m := 4) a.2).apply_symm_apply z).symm
      rw [← hv]
      exact (C a.1).map_source hpa
    have heq : (D a).symm '' Q = (C a.1).symm '' (L '' Q) := by
      rw [Set.image_image]
      rfl
    have hread := PartialChartImageReadback.image (C a.1).toOpenPartialHomeomorph
      μ ν hraw' (L '' Q) hLQ hLsub
    have hdensity := MetricDensityChange.image e ((G).tensor a) (g.tensor a.1) hm Q hQ
      (subset_univ Q)
    exact (congrArg μ heq).trans (hread.trans hdensity)
  have h := PartialChartImageMeasure.inverse_map (D a).toOpenPartialHomeomorph μ refinedMeasure himage
  have hrestrict : refinedMeasure.restrict (D a).target =
      (volume.restrict (D a).target).withDensity
        (fun z => ENNReal.ofReal (I06956.metricDensity G a z)) :=
    restrict_withDensity (D a).open_target.measurableSet
      (fun z => ENNReal.ofReal (I06956.metricDensity G a z))
  exact (congrArg (Measure.map (D a).symm) hrestrict).symm.trans h

#print axioms inverse_map
end P053.OrientedChartMeasure
