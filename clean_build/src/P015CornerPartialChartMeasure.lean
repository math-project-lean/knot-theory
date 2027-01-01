import P015OriginalCollarMeasure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
open Set Function MeasureTheory
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41CollarMeasure
open KnotHolonomy.ContractRevision20261109
open SourceChartMetricDensity SourceCornerChartMeasure SourcePositiveMetricGram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
  (g : M → E →L[ℝ] E →L[ℝ] ℝ) (m : Measure E) [m.IsAddHaarMeasure]
  (σ : Measure M)

def originalCornerPartialChartMeasure (e : OpenPartialHomeomorph E M) : Measure E :=
  Measure.map e.symm (σ.restrict e.target)

theorem originalCornerPartialChartMeasure_apply
    (e : OpenPartialHomeomorph E M) (Q : Set E) (hQ : MeasurableSet Q)
    (hsub : Q ⊆ e.source) :
    originalCornerPartialChartMeasure σ e Q = σ (e '' Q) := by
  have hi : AEMeasurable e.symm (σ.restrict e.target) :=
    e.continuousOn_invFun.aemeasurable e.open_target.measurableSet
  rw [originalCornerPartialChartMeasure,Measure.map_apply_of_aemeasurable hi hQ,
    Measure.restrict_apply' e.open_target.measurableSet,
    e.image_eq_target_inter_inv_preimage hsub,inter_comm]

/-- The original corner-volume law holds on an entire genuine smooth interior
parameter chart, even when its image meets many preferred native charts.
A countable open subcover glues exact original local image-density laws. -/
theorem originalCornerPartialChartMeasure_eq
    (hσ : ∀ p : M, σ.restrict (chartAt H p).source = cornerChartMeasure I m b g p)
    (e : OpenPartialHomeomorph E M)
    (he : ContMDiffOn (modelWithCornersSelf ℝ E) I ∞ e e.source)
    (hinterior : ∀ z∈e.source, ∃ p : M,
      e z∈(SourceInteriorEuclideanCharts.euclideanChart I p).source) :
    (originalCornerPartialChartMeasure σ e).restrict e.source =
      (m.withDensity (fun z => ENNReal.ofReal
        (metricDensity b (actualCornerParameterTensor I g e z)))).restrict e.source := by
  let U (p : M) := e.source ∩ e⁻¹' (SourceInteriorEuclideanCharts.euclideanChart I p).source
  have hUopen (p : M) : IsOpen (U p) :=
    e.isOpen_inter_preimage (SourceInteriorEuclideanCharts.euclideanChart I p).open_source
  have hlocal (p : M) :
      (originalCornerPartialChartMeasure σ e).restrict (U p) =
        (m.withDensity (fun z => ENNReal.ofReal
          (metricDensity b (actualCornerParameterTensor I g e z)))).restrict (U p) := by
    ext Q hQ
    rw [Measure.restrict_apply hQ,Measure.restrict_apply hQ]
    have hA : MeasurableSet (Q∩U p) := hQ.inter (hUopen p).measurableSet
    have hAs : Q∩U p ⊆ e.source := fun _ h => h.2.1
    rw [originalCornerPartialChartMeasure_apply σ e (Q∩U p) hA hAs,
      withDensity_apply _ hA]
    exact actualCornerMetricMeasure_parameter_image I b g m σ p (hσ p) e
      (Q∩U p) hA (fun _ h => h.2.2) (e.injOn.mono hAs)
      (fun z hz => (he z (hAs hz)).contMDiffAt (e.open_source.mem_nhds (hAs hz)))
  obtain ⟨T,hTc,hTcover⟩ := TopologicalSpace.isOpen_iUnion_countable U hUopen
  have hcover : (⋃ p, U p)=e.source := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨p,hp⟩ := mem_iUnion.mp hz
      exact hp.1
    · intro z hz
      obtain ⟨p,hp⟩ := hinterior z hz
      exact mem_iUnion.mpr ⟨p,hz,hp⟩
  have h := (Measure.restrict_biUnion_congr hTc).mpr (fun p _ => hlocal p)
  rw [hTcover,hcover] at h
  exact h

theorem originalCornerPartialChart_measure_image
    (hσ : ∀ p : M, σ.restrict (chartAt H p).source = cornerChartMeasure I m b g p)
    (e : OpenPartialHomeomorph E M)
    (he : ContMDiffOn (modelWithCornersSelf ℝ E) I ∞ e e.source)
    (hinterior : ∀ z∈e.source, ∃ p : M,
      e z∈(SourceInteriorEuclideanCharts.euclideanChart I p).source)
    (Q : Set E) (hQ : MeasurableSet Q) (hsub : Q⊆e.source) :
    σ (e '' Q) = ∫⁻ z in Q,
      ENNReal.ofReal (metricDensity b (actualCornerParameterTensor I g e z)) ∂m := by
  have h := congrArg (fun μ : Measure E => μ Q)
    (originalCornerPartialChartMeasure_eq I b g m σ hσ e he hinterior)
  rw [Measure.restrict_apply hQ,Measure.restrict_apply hQ,inter_eq_left.mpr hsub,
    originalCornerPartialChartMeasure_apply σ e Q hQ hsub,withDensity_apply _ hQ] at h
  exact h

#print axioms originalCornerPartialChartMeasure_eq
#print axioms originalCornerPartialChart_measure_image

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41CollarMeasure
