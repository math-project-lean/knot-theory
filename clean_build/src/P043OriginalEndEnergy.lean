import P043OriginalEndMeasure
import P043OriginalEnergyReadback

/-! Actual original full-energy domination on the complete positive end.
The end measure and the original physical graph norm are unchanged. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
open Set Function MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalEndEnergy
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P036OriginalTargetDensity NativeFiniteJets
attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace
  KnotHolonomy.P002I02.originalComplementMeasurableSpace
  KnotHolonomy.P002I02.originalComplementBorelSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
include hS

theorem ambient_domination (anchor : Circle) (side : Bool) :
    Measure.map (originalInclusion S ∘ nativeProductEndPoint S.completion side)
      (nativeProductEndTailMeasure K (n:ℝ) side)≤originalFullMeasure S := by
  have hi := (originalInclusion_measurableEmbedding S).measurable
  have hp := (P043OriginalEndMeasure.original_measure_preserving S hS anchor side).measurable
  change Measure.map (originalInclusion S ∘ nativeProductEndPoint S.completion side)
    (nativeProductEndTailMeasure K (n:ℝ) side)≤Measure.map (originalInclusion S) S.measure
  rw [←Measure.map_map hi hp]
  exact Measure.map_mono (P043OriginalEndMeasure.original_domination S hS anchor side) hi

theorem integral_end_le (anchor : Circle) (side : Bool)
    (e : Completion.Ambient d→ℝ) (he : Continuous e)
    (hpos : ∀ p,0≤e p) (hint : Integrable e (originalFullMeasure S)) :
    (∫ p,e (originalInclusion S (nativeProductEndPoint S.completion side p))
      ∂nativeProductEndTailMeasure K (n:ℝ) side)≤∫ q,e q ∂originalFullMeasure S := by
  have hm := (originalInclusion_measurableEmbedding S).measurable.comp
    (P043OriginalEndMeasure.original_measure_preserving S hS anchor side).measurable
  calc
    _ = ∫ q,e q ∂Measure.map
        (originalInclusion S ∘ nativeProductEndPoint S.completion side)
        (nativeProductEndTailMeasure K (n:ℝ) side) :=
      (integral_map_of_stronglyMeasurable
        (μ := nativeProductEndTailMeasure K (n:ℝ) side) hm he.stronglyMeasurable).symm
    _ ≤ _ := integral_mono_measure (ambient_domination S hS anchor side)
      (Filter.Eventually.of_forall hpos) hint

theorem source_energy_end_le (anchor : Circle) (side : Bool)
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 1) (a : OriginalCore S 1 R1) :
    (∫ p,P043OriginalEnergyReadback.energy S hS R1 S.order a
      (originalInclusion S (nativeProductEndPoint S.completion side p))
      ∂nativeProductEndTailMeasure K (n:ℝ) side)≤‖retainedSourceCoreMap S hS R1 a‖^2 := by
  rw [P043OriginalEnergyReadback.source_norm_sq_integral S hS R1 a]
  exact integral_end_le S hS anchor side _
    (P043OriginalEnergyReadback.energy_spec S hS R1 S.order a).1
    (P043OriginalEnergyReadback.energy_nonneg S hS R1 S.order a)
    (P043OriginalEnergyReadback.energy_spec S hS R1 S.order a).2.2.1

#print axioms ambient_domination
#print axioms integral_end_le
#print axioms source_energy_end_le
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalEndEnergy
