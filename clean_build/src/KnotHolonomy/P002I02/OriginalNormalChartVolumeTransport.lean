import KnotHolonomy.P002I02.OriginalNormalChartTransition

/-! Exact transport of the original hS.volume law to the actual preferred-normal
overlap. The metric Jacobian comparison is a separate geometric theorem. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Manifold
open scoped Topology ENNReal Manifold
namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

/-- Exact partial-chart round trip for an arbitrary measure, requiring no
finiteness assumptions. -/
theorem coordinateChart_map_restrict_readback (mu : Measure (Model 4))
    (e : OpenPartialHomeomorph (Model 4) (Model 4)) :
    Measure.map e.symm (Measure.map e (mu.restrict e.source)) = mu.restrict e.source := by
  have hf : AEMeasurable e (mu.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  have htarget : ∀ᵐ y ∂Measure.map e (mu.restrict e.source), y ∈ e.target := by
    apply (ae_map_iff hf e.open_target.measurableSet).mpr
    filter_upwards [ae_restrict_mem e.open_source.measurableSet] with x hx
    exact e.map_source hx
  have hg : AEMeasurable e.symm (Measure.map e (mu.restrict e.source)) := by
    have hh := e.continuousOn_symm.aemeasurable
      (μ := Measure.map e (mu.restrict e.source)) e.open_target.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem htarget] at hh
  rw [AEMeasurable.map_map_of_aemeasurable hg hf]
  calc
    _ = Measure.map id (mu.restrict e.source) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem e.open_source.measurableSet] with x hx
      exact e.left_inv hx
    _ = _ := Measure.map_id

theorem coordinateChart_map_restrict_injective
    (mu eta : Measure (Model 4)) (e : OpenPartialHomeomorph (Model 4) (Model 4))
    (h : Measure.map e (mu.restrict e.source) = Measure.map e (eta.restrict e.source)) :
    mu.restrict e.source = eta.restrict e.source := by
  have hh := congrArg (Measure.map e.symm) h
  simpa only [coordinateChart_map_restrict_readback] using hh

theorem coordinateMeasure_eq_of_ae_open_cover {ι : Type*}
    (mu eta : Measure (Model 4)) (V : ι → Set (Model 4)) (hV : ∀ i, IsOpen (V i))
    (hmu : ∀ᵐ z ∂mu, z ∈ ⋃ i, V i) (heta : ∀ᵐ z ∂eta, z ∈ ⋃ i, V i)
    (hlocal : ∀ i, mu.restrict (V i) = eta.restrict (V i)) : mu = eta := by
  have hh := coordinateMeasure_restrict_eq_of_open_cover mu eta (⋃ i, V i) V hV
    Subset.rfl hlocal
  simpa only [Measure.restrict_eq_self_of_ae_mem hmu,
    Measure.restrict_eq_self_of_ae_mem heta] using hh

private theorem continuousOn_preimage_inter_measurable
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → Model 4} {U : Set X} (hf : ContinuousOn f U)
    (hU : MeasurableSet U) {k : Set (Model 4)} (hk : MeasurableSet k) :
    MeasurableSet (f ⁻¹' k ∩ U) := by
  classical
  let g := U.piecewise f (fun _ => 0)
  have hg : Measurable g := hf.measurable_piecewise continuous_const.continuousOn hU
  have heq : f ⁻¹' k ∩ U = g ⁻¹' k ∩ U := by
    ext x
    by_cases hx : x ∈ U <;> simp [g, hx]
  rw [heq]
  exact (hg hk).inter hU

private theorem originalNormalRegularChart_inclusion (s : Completion.Surface d)
    (a : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ (originalNormalRegularChart S s a).source) :
    originalInclusion S (originalNormalRegularChart S s a z) =
      (S.metricData.normalCharts s).chart z := by
  obtain ⟨hzC, hn⟩ := (originalNormalRegularChart_source_iff S s a z).mp hz
  rw [originalNormalRegularChart_eq_point S s a z hzC hn]
  rfl

/-- The normal-coordinate measure comes from the SAME original hS.volume
after the actual overlap map. No new density law is assumed. -/
theorem originalNormalPreferredTransition_measure (hS : S.GeometryConditions)
    (s : Completion.Surface d) (a : ASDGeometry.Complement S.completion) :
    Measure.map (originalNormalPreferredTransition S s a)
      ((originalNormalCoordinateMeasure S s).restrict
        (originalNormalPreferredTransition S s a).source) =
      (((volume : Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal (originalChartDensity S a z))).restrict
          (originalNormalPreferredTransition S s a).target) := by
  let T := originalNormalPreferredTransition S s a
  let R := originalNormalRegularChart S s a
  let C := (S.metricData.normalCharts s).chart
  let e := extChartAt (𝓡 4) a
  have hT : AEMeasurable T ((originalNormalCoordinateMeasure S s).restrict T.source) :=
    T.continuousOn.aemeasurable T.open_source.measurableSet
  have he : AEMeasurable e (S.measure.restrict e.source) :=
    (continuousOn_extChartAt (I := 𝓡 4) a).aemeasurable
      (isOpen_extChartAt_source (I := 𝓡 4) a).measurableSet
  have htar : T.target ⊆ e.target := by
    intro y hy
    have hp : y ∈ (chartAt (Model 4) a).target := hy.1
    simpa [e, extChartAt, OpenPartialHomeomorph.extend] using hp
  have hvol :
      (((volume : Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal (originalChartDensity S a z))).restrict T.target) =
        (Measure.map e (S.measure.restrict e.source)).restrict T.target := by
    rw [hS.volume a, Measure.restrict_restrict_of_subset htar]
    rfl
  rw [hvol]
  apply Measure.ext
  intro k hk
  have hpre : MeasurableSet (T ⁻¹' k ∩ T.source) :=
    continuousOn_preimage_inter_measurable T.continuousOn T.open_source.measurableSet hk
  have hsub : T ⁻¹' k ∩ T.source ⊆ C.source := by
    intro z hz
    have hr := (originalNormalPreferredTransition_source_iff S s a z).mp hz.2
    exact ((originalNormalRegularChart_source_iff S s a z).mp hr.1).1
  rw [Measure.map_apply_of_aemeasurable hT hk,
    Measure.restrict_apply' T.open_source.measurableSet,
    originalNormalCoordinateMeasure_image S s _ hpre hsub,
    Measure.restrict_apply hk,
    Measure.map_apply_of_aemeasurable he (hk.inter T.open_target.measurableSet),
    Measure.restrict_apply' (isOpen_extChartAt_source (I := 𝓡 4) a).measurableSet,
    ← originalFullMeasure_image S]
  congr 1
  ext q
  constructor
  · rintro ⟨z, ⟨hzk, hzT⟩, rfl⟩
    obtain ⟨hzR, hzP⟩ := (originalNormalPreferredTransition_source_iff S s a z).mp hzT
    refine ⟨R z, ⟨?_, hzP⟩, originalNormalRegularChart_inclusion S s a z hzR⟩
    exact ⟨hzk, T.map_source hzT⟩
  · rintro ⟨p, ⟨⟨hpk, hpT⟩, hpP⟩, rfl⟩
    let z := T.symm (e p)
    have hzT : z ∈ T.source := T.map_target hpT
    obtain ⟨hzR, hzP⟩ := (originalNormalPreferredTransition_source_iff S s a z).mp hzT
    have hzval : T z = e p := T.right_inv hpT
    have hRp : R z = p := e.injOn hzP hpP hzval
    refine ⟨z, ⟨?_, hzT⟩, ?_⟩
    · change T z ∈ k
      rwa [hzval]
    · rw [← originalNormalRegularChart_inclusion S s a z hzR, hRp]

#print axioms originalNormalPreferredTransition_measure
#print axioms coordinateChart_map_restrict_readback
#print axioms coordinateChart_map_restrict_injective
#print axioms coordinateMeasure_eq_of_ae_open_cover
end KnotHolonomy.P002I02
