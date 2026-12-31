import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalFourFormCoordinates
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalRegularDiffeomorph
import Mathlib.MeasureTheory.Measure.Comap

/-! # Actual Borel carriers and regular inverse used for global integration -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

instance globalBlowupMeasurableSpace (d : ImmersedDisk K) : MeasurableSpace (GlobalBlowup d) :=
  borel (GlobalBlowup d)

instance globalBlowupBorelSpace (d : ImmersedDisk K) : BorelSpace (GlobalBlowup d) := ⟨rfl⟩

def globalRegularAmbientMap (d : ImmersedDisk K) (q : globalRegularTarget d) : E4 := q.val.val

theorem globalRegularAmbientMap_measurableEmbedding (d : ImmersedDisk K) :
    MeasurableEmbedding (globalRegularAmbientMap d) := by
  have hclosed : IsClosed (PuncturedSpace d : Set E4) :=
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (PuncturedSpace d))).isClosed
  exact (MeasurableEmbedding.subtype_coe hclosed.measurableSet).comp
    (MeasurableEmbedding.subtype_coe (globalRegularTarget d).isOpen.measurableSet)

theorem globalRegularAmbientMap_range (d : ImmersedDisk K) :
    range (globalRegularAmbientMap d) = (PuncturedSpace d : Set E4) \ doubleImages d.map := by
  ext q
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val.property,x.property⟩
  · intro hq
    exact ⟨⟨⟨q,hq.1⟩,hq.2⟩,rfl⟩

theorem globalRegularInverseValue_measurableEmbedding (d : ImmersedDisk K) :
    MeasurableEmbedding (globalRegularInverseValue d) :=
  (MeasurableEmbedding.subtype_coe (globalRegularSource d).isOpen.measurableSet).comp
    (globalRegularHomeomorph d).symm.measurableEmbedding

theorem globalRegularInverseValue_range (d : ImmersedDisk K) :
    range (globalRegularInverseValue d) = globalRegularSource d := by
  ext q
  constructor
  · rintro ⟨x,rfl⟩
    exact ((globalRegularHomeomorph d).symm x).property
  · intro hq
    refine ⟨globalRegularHomeomorph d ⟨q,hq⟩,?_⟩
    exact congrArg Subtype.val ((globalRegularHomeomorph d).symm_apply_apply ⟨q,hq⟩)

theorem globalRegularInverseValue_ambient (d : ImmersedDisk K) :
    globalBlowdown d ∘ globalRegularInverseValue d = globalRegularAmbientMap d := by
  funext q
  exact congrArg Subtype.val (globalRegularInverseValue_blowdown d q)

/-- The actual ambient measure on the shell with the original centers excluded. -/
def globalRegularAmbientMeasure (d : ImmersedDisk K) : Measure (globalRegularTarget d) :=
  (volume : Measure E4).comap (globalRegularAmbientMap d)

/-- Physical ambient volume transported by the already proved actual regular inverse. -/
def globalRegularBlowdownMeasure (d : ImmersedDisk K) : Measure (GlobalBlowup d) :=
  Measure.map (globalRegularInverseValue d) (globalRegularAmbientMeasure d)

theorem globalRegularAmbientMeasure_map (d : ImmersedDisk K) :
    Measure.map (globalRegularAmbientMap d) (globalRegularAmbientMeasure d) =
      (volume : Measure E4).restrict ((PuncturedSpace d : Set E4) \ doubleImages d.map) := by
  rw [globalRegularAmbientMeasure, (globalRegularAmbientMap_measurableEmbedding d).map_comap,
    globalRegularAmbientMap_range]

theorem globalRegularBlowdownMeasure_map_blowdown (d : ImmersedDisk K) :
    Measure.map (globalBlowdown d) (globalRegularBlowdownMeasure d) =
      (volume : Measure E4).restrict ((PuncturedSpace d : Set E4) \ doubleImages d.map) := by
  rw [globalRegularBlowdownMeasure, Measure.map_map (globalBlowdown_continuous d).measurable
    (globalRegularInverseValue_measurableEmbedding d).measurable, globalRegularInverseValue_ambient]
  exact globalRegularAmbientMeasure_map d

/-- No mass is assigned to an exceptional point by the regular inverse transport. -/
theorem globalRegularBlowdownMeasure_exceptional_zero (d : ImmersedDisk K) :
    globalRegularBlowdownMeasure d (globalRegularSource d : Set (GlobalBlowup d))ᶜ = 0 := by
  rw [globalRegularBlowdownMeasure, (globalRegularInverseValue_measurableEmbedding d).map_apply]
  have he : globalRegularInverseValue d ⁻¹' (globalRegularSource d : Set (GlobalBlowup d))ᶜ = ∅ := by
    ext q
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false]
    exact not_not.mpr ((globalRegularHomeomorph d).symm q).property
  rw [he, measure_empty]

end KnotHolonomy.Dots.Development.ImmersedCobordism
