import P053RetainedSourceLocalization
import P053RetainedSourceReconstruction
import P053RawPhysicalChartPairing
import P053RawDeckPhysicalAdjoint
import P053ChartSchwartzPairing
import P053NormalizedSourcePairing

/-! The actual retained I06 localization and original inverse-frame/deck
packet are adjoint in the literal original physical order-zero norm.
The chart-order density occurs exactly once. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped Topology ContDiff ENNReal InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeFiniteJets NativeEuclideanL2 NativeSobolevCompletion P038.Cutoffs
namespace P053.RetainedSourceLocalized
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
  {i : (originalNativeAtlas S).Chart} {K : Set (NativeE 4)}
  (η : NativeCutoff (originalNativeAtlas S) i K)
  (δ : NativeCutoff (originalNativeAtlas S) i η.carrier)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

 theorem physicalTest_zero_outside (a : E29RetainedI13.sourceCore S)
    (z : NativeE 4) (hz : z ∉ (originalNativeAtlas S).domain i) :
    physicalTest S hS η δ a z = 0 := by
  rw [physicalTest_apply,a.property.2.2.2 i z hz,map_zero,smul_zero]

 theorem source_density_pairing (a : E29RetainedI13.sourceCore S)
    (φ : SchwartzMap (NativeE 4) (NativeE 12))
    (z : NativeE 4) (hz : z ∈ (originalNativeAtlas S).domain i) :
    DeckPhysicalMeasure.density (originalNativeAtlas S) (originalNativeMetric S hS) i z *
      DeckPhysicalPairing.orderedPairingCLM (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeMetric S hS) i z 1 (η.value z • a.val i z)
        (RetainedFrame.originalPhysicalSourceInverse S hS i z (φ z)) =
      inner ℝ (physicalTest S hS η δ a z) (φ z) := by
  rw [physicalTest_apply]
  exact (NormalizedSourcePairing.density_inverse_pairing (originalNativeMetric S hS)
    (originalNativeAdjoint S) i z hz (η.value z • a.val i z) (φ z)).trans
    (congrArg (fun v : NativeE 12 => inner ℝ v (φ z))
      (map_smul (RetainedFrame.originalPhysicalSource S hS i z) (η.value z) (a.val i z)))

 theorem core_physical_pairing (a : E29RetainedI13.sourceCore S)
    (φ : SchwartzMap (NativeE 4) (NativeE 12)) :
    (E29RetainedI13.orderedForm S hS 1 0).inner a
      (RetainedSourceReconstruction.reconstructCoreStage S hS η φ).val =
      inner ℝ ((physicalTest S hS η δ a).toLp 2 volume) (φ.toLp 2 volume) := by
  letI := originalFullMeasure_finiteOnCompacts S hS
  let f : NativeE 4 → ℝ := fun z =>
    DeckPhysicalPairing.orderedPairingCLM (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeMetric S hS) i z 1 (η.value z • a.val i z)
      (RetainedFrame.originalPhysicalSourceInverse S hS i z (φ z))
  have hint : Integrable f (DeckPhysicalMeasure.chartMeasure
      (originalNativeAtlas S) (originalNativeMetric S hS) i) :=
    ChartSchwartzPairing.physical_integrable (originalNativeAtlas S) (originalNativeMetric S hS) i
      f (physicalTest S hS η δ a) φ (source_density_pairing S hS η δ a φ)
  have hright : (∫ z, f z ∂DeckPhysicalMeasure.chartMeasure
      (originalNativeAtlas S) (originalNativeMetric S hS) i) =
      inner ℝ ((physicalTest S hS η δ a).toLp 2 volume) (φ.toLp 2 volume) :=
    ChartSchwartzPairing.physical_integral (originalNativeAtlas S) (originalNativeMetric S hS) i
      f (physicalTest S hS η δ a) φ (source_density_pairing S hS η δ a φ)
      (physicalTest_zero_outside S hS η δ a)
  have hglobal := RawPhysicalChartPairing.ordered (originalNativeAtlas_lift_complete S)
    (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS) (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) (originalFullMeasure S)
    i η.carrier η.compact_carrier η.carrier_subset
    (RetainedMeasure.originalNativeChart_measure S hS i)
    (RetainedPacket.ordered S 1) a (RetainedSourceReconstruction.reconstructCoreStage S hS η φ)
  change (E29RetainedI13.orderedForm S hS 1 0).inner a
    (RetainedSourceReconstruction.reconstructCoreStage S hS η φ).val = _ at hglobal
  rw [hglobal,RetainedSourceReconstruction.reconstructCoreStage_readback S hS η φ]
  exact (RawDeckActual.ordered_actual_field (originalNativeAtlas S) (RetainedPacket.atlasLaws S)
    (OriginalNativeColour S) (originalNativeAdjoint S) (RetainedPacket.adjointLaws S)
    (originalNativeMetric S hS) i 1 η (RetainedFrame.originalPhysicalSourceInverse S hS i)
    (a.val i) φ (a.property.2.1.1 i) hint).trans hright

#print axioms source_density_pairing
#print axioms core_physical_pairing
end P053.RetainedSourceLocalized
