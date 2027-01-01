import KnotHolonomy.ContractRevision20261020.NativeNormalChartVolume
import KnotHolonomy.ContractRevision20261020.NativeMetricLocalFiniteness
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeCompactMiddle

/-! Extending the actual complement measure by the genuine inclusion
gives a locally finite measure on the original completed ambient space.
At the surface this is the finite normal-coordinate volume theorem; off
the surface it is the already proved original metric local finiteness.
In particular the actual bounded-time middle has finite volume. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeAmbientMetricVolume
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 NativeNormalChartVolume NativeMetricVolume
open NativeCovariantCalculus PositiveWeightSupply

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
local instance : MeasurableSpace (Completion.Ambient d) := borel (Completion.Ambient d)
local instance : BorelSpace (Completion.Ambient d) := ⟨rfl⟩

def actualAmbientMetricVolume (μ : ASDGeometry.VolumeMeasure G) :
    Measure (Completion.Ambient d) :=
  @Measure.map (ASDGeometry.Complement G) (Completion.Ambient d)
    (borel (ASDGeometry.Complement G)) (borel (Completion.Ambient d))
    (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) μ

theorem actualAmbientMetricVolume_apply (μ : ASDGeometry.VolumeMeasure G)
    (S : Set (Completion.Ambient d)) (hS : MeasurableSet S) :
    actualAmbientMetricVolume G μ S =
      μ ((Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) ⁻¹' S) :=
  Measure.map_apply (μ := μ) continuous_subtype_val.borel_measurable hS

/-- Local finiteness on the actual ambient completion is derived from
the original cone charts and original chart-volume law. -/
theorem actualAmbientMetricVolume_isLocallyFiniteMeasure (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ) :
    IsLocallyFiniteMeasure (actualAmbientMetricVolume G μ) := by
  classical
  by_cases hnonempty : Nonempty (ASDGeometry.Complement G)
  · obtain ⟨q₀⟩ := hnonempty
    letI := actualMetricVolume_isLocallyFiniteMeasure G D.metric μ hμ
    constructor
    intro p
    by_cases hp : p ∈ range (Completion.surfaceMap d)
    · obtain ⟨s,rfl⟩ := hp
      obtain ⟨V,hVo,hpV,hVμ⟩ := actualNormalChart_finite_volume_neighborhood
        G nu hnu D hD μ hμ q₀ s (Completion.surfaceMap d s) (hD.1 s)
      refine ⟨V,hVo.mem_nhds hpV,?_⟩
      rw [actualAmbientMetricVolume_apply G μ V hVo.measurableSet]
      exact hVμ
    · let q : ASDGeometry.Complement G := ⟨p,hp⟩
      obtain ⟨S,hqS,hSo,hSμ⟩ := μ.exists_isOpen_measure_lt_top q
      let V := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) '' S
      have hVo : IsOpen V := G.complementOpen.isOpen.isOpenMap_subtype_val S hSo
      refine ⟨V,hVo.mem_nhds ⟨q,hqS,rfl⟩,?_⟩
      rw [actualAmbientMetricVolume_apply G μ V hVo.measurableSet]
      simpa only [V, Set.preimage_image_eq _ Subtype.val_injective] using hSμ
  · letI : IsEmpty (ASDGeometry.Complement G) := not_nonempty_iff.mp hnonempty
    have hzero : μ = 0 := Subsingleton.elim _ _
    rw [actualAmbientMetricVolume,hzero,Measure.map_zero]
    infer_instance

/-- Compactness is taken in the actual ambient completion. Removing
the surface need not preserve compactness, but its volume is finite. -/
theorem actualMetricVolume_ambient_compact_lt_top (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (C : Set (Completion.Ambient d)) (hC : IsCompact C) :
    μ ((Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) ⁻¹' C) < ⊤ := by
  letI := G.ambientT2
  letI := actualAmbientMetricVolume_isLocallyFiniteMeasure G nu hnu D hD μ hμ
  have h := hC.measure_lt_top (μ := actualAmbientMetricVolume G μ)
  rw [actualAmbientMetricVolume_apply G μ C hC.measurableSet] at h
  exact h

/-- The exact attached-time middle of every finite radius has finite
original measure, including arbitrarily near the actual singular surface. -/
theorem actualMetricVolume_bounded_time_lt_top (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (R : ℝ) : μ {q : ASDGeometry.Complement G | actualAttachedTime d q.val ≤ R} < ⊤ :=
  actualMetricVolume_ambient_compact_lt_top G nu hnu D hD μ hμ
    {p : Completion.Ambient d | actualAttachedTime d p ≤ R}
    (nativeAttachedTime_sublevel_isCompact d R)

#print axioms actualAmbientMetricVolume_isLocallyFiniteMeasure
#print axioms actualMetricVolume_bounded_time_lt_top

end KnotHolonomy.ContractRevision20261020.NativeAmbientMetricVolume
