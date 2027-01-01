import P053RetainedTargetMatrices
import P053RetainedNativeMeasure
import P053NativeChartMeasure
import P053RawTargetGlobalNorm
import P053RawTargetChartComparison
import P053RetainedTargetReconstruction
import P053RawCutoffDeckBound
import GeometryReconstructionBoundTransfer
import P053ChartNormComposition

/- Original unverified source: P053RetainedTargetGlobalNorm.lean. Named declarations retained. -/
#check "P053RetainedTargetGlobalNorm_BLOCK_BEGIN"
/-! Exact retained stage norm in the original global physical completion.
The local form contains its one chart-order factor. Its density argument
is the raw metric Gram, whereas the Euclidean I06 map uses the normalized
square-root density. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
open Set Function MeasureTheory
open scoped Topology ContDiff ENNReal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeFiniteJets NativeSobolevCompletion P038.Cutoffs
namespace P053.RetainedTargetLocalized
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

variable (i : (originalNativeAtlas S).Chart) (K : Set (NativeE 4))
  (hK : IsCompact K) (hKU : K ⊆ (originalNativeAtlas S).domain i)
  (c : NativeCutoff (originalNativeAtlas S) i K) (m : ℕ)

include hK hKU in
 theorem physicalInsertion_norm_sq (s : Stage S hS i K) :
    ‖(physicalInsertion S hS i K m) s‖^2 =
      localJetPairing (originalNativeConnection S hS) (originalNativeMetric S hS) m i c.value (I06956.metricDensity (originalNativeMetric S hS) i) volume ((P038.TargetChartCore.scalarStage (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i K) s).val ((P038.TargetChartCore.scalarStage (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i K) s).val +
      (1/2 : ℝ) * localJetPairing (originalNativeConnection S hS) (originalNativeMetric S hS) m i c.value (I06956.metricDensity (originalNativeMetric S hS) i) volume ((P038.TargetChartCore.tensorStage (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i K) s).val ((P038.TargetChartCore.tensorStage (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i K) s).val := by
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact RawTargetGlobalNorm.physicalInsertion_norm_sq (originalNativeAdjoint S)
    (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) (originalNativeAtlas_lift_complete S) (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS) (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m (originalFullMeasure S) i K hK hKU
    c.value (I06956.metricDensity (originalNativeMetric S hS) i) (fun z hz => c.one z (c.contains hz))
    (I06956.metricDensity_smooth (originalNativeMetric S hS) i).continuousOn (I06956.metricDensity_positive (originalNativeMetric S hS) i)
    (RetainedMeasure.originalNativeChart_measure S hS i) s

include c in
/-- The old unscaled ambient comparison energy is used only through a factor
of two. The completion and its genuine half-ordered target norm are unchanged. -/
 theorem raw_two_sided : ∃ Fwd Rev : ℝ, 0 < Fwd ∧ 0 < Rev ∧
    ∀ s : Stage S hS i K, ‖(rawChart S hS i K hK hKU m) s‖ ≤ Fwd*‖(physicalInsertion S hS i K m) s‖ ∧ ‖(physicalInsertion S hS i K m) s‖ ≤ Rev*‖(rawChart S hS i K hK hKU m) s‖ := by
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact RawTargetChartComparison.raw_two_sided (originalNativeAdjoint S)
    (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) (originalNativeAtlas_lift_complete S) (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS) (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m (originalFullMeasure S) i K hK hKU
    c.value (I06956.metricDensity (originalNativeMetric S hS) i) c.smooth.continuous (targetCutoff_compact S c)
    (c.support_subset.trans c.carrier_subset) (fun z => (c.range z).1)
    (fun z hz => c.one z (c.contains hz))
    (I06956.metricDensity_smooth (originalNativeMetric S hS) i).continuousOn (I06956.metricDensity_positive (originalNativeMetric S hS) i)
    (RetainedMeasure.originalNativeChart_measure S hS i) 21 (fixedCoordinates S hS i)

#print axioms physicalInsertion_norm_sq
#print axioms raw_two_sided
end P053.RetainedTargetLocalized

end -- close original noncomputable section

/- Original unverified source: P053RetainedTargetReconstructionGraph.lean. Named declarations retained. -/
#check "P053RetainedTargetReconstructionGraph_BLOCK_BEGIN"
/-! Actual retained full-axis packet construction. Original native compact
stages and genuine self-duality are retained, with all raw packet laws
constructed from the literal original geometry. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeCompactTestStages NativeFiniteJets NativeEuclideanL2 NativeCompactMultipliers NativeSobolevCompletion
open P038Geometry P038.Cutoffs
namespace P053.RetainedTargetLocalized
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
variable {i : (originalNativeAtlas S).Chart} {K : Set (NativeE 4)}
  (η : NativeCutoff (originalNativeAtlas S) i K)
theorem reconstructCoreStage_schwartz (φ : SchwartzMap (NativeE 4) (NativeE 12)) :
    P038.TargetChartCore.schwartz (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i η.carrier η.compact_carrier η.carrier_subset (fixedCoordinates S hS i)
      (RetainedTargetReconstruction.reconstructCoreStage S hS η φ) =
      RawCutoffDeckPacket.schwartz (originalNativeAtlas S) (RetainedPacket.atlasLaws S) (fun j => P038.TargetCoefficientEnergy.Fibre 4 ((OriginalNativeColour S) j)) (RetainedTargetReconstruction.reconstructionTransport S) (RetainedTargetReconstruction.reconstructionTransportLaws S) (RetainedTargetReconstruction.reconstructionTransport_smooth S) η (RetainedTargetReconstruction.reconstructionInverse S hS i) (RetainedTargetReconstruction.reconstructionInverse_smooth S hS i) (fixedCoordinates S hS i) φ := by
  apply SchwartzMap.ext
  intro z
  change (fixedCoordinates S hS i) (P038.TargetChartCore.nativeField (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i η.carrier
      (RetainedTargetReconstruction.reconstructCoreStage S hS η φ) z) =
    (fixedCoordinates S hS i) (P038CutoffDeckPacket.field (originalNativeAtlas S) (fun j => P038.TargetCoefficientEnergy.Fibre 4 ((OriginalNativeColour S) j)) (RetainedTargetReconstruction.reconstructionTransport S) η (RetainedTargetReconstruction.reconstructionInverse S hS i) φ z)
  exact congrArg (fixedCoordinates S hS i)
    (RetainedTargetReconstruction.reconstructCoreStage_readback S hS η φ z)

theorem reconstructCoreStage_graph (m : ℕ) (φ : SchwartzGraphCore 4 12 m) :
    rawChart S hS i η.carrier η.compact_carrier η.carrier_subset m
      (RetainedTargetReconstruction.reconstructCoreStage S hS η φ) =
      RawCutoffDeckPacket.graph (originalNativeAtlas S) (RetainedPacket.atlasLaws S) (fun j => P038.TargetCoefficientEnergy.Fibre 4 ((OriginalNativeColour S) j)) (RetainedTargetReconstruction.reconstructionTransport S) (RetainedTargetReconstruction.reconstructionTransportLaws S) (RetainedTargetReconstruction.reconstructionTransport_smooth S) η (RetainedTargetReconstruction.reconstructionInverse S hS i) (RetainedTargetReconstruction.reconstructionInverse_smooth S hS i) (fixedCoordinates S hS i) m φ :=
  congrArg (fun f : SchwartzMap (NativeE 4) (NativeE 21) =>
    ((show SchwartzGraphCore 4 21 m from f) : SchwartzGraphCompletion 4 21 m))
    (reconstructCoreStage_schwartz S hS η φ)


#print axioms reconstructCoreStage_graph
end P053.RetainedTargetLocalized

end -- close original noncomputable section

/- Original unverified source: P053RetainedTargetReconstructionBound.lean. Named declarations retained. -/
#check "P053RetainedTargetReconstructionBound_BLOCK_BEGIN"
/-! The actual retained inverse-frame/deck packet is bounded from the
original Euclidean Hm test completion into the original physical Hm.
All bounds are derived from finite coefficients and the original norm. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped Topology ContDiff ENNReal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeFiniteJets NativeEuclideanL2 NativeCompactMultipliers NativeSobolevCompletion P038.Cutoffs
namespace P053.RetainedTargetLocalized
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
  {i : (originalNativeAtlas S).Chart} {K : Set (NativeE 4)}
  (η : NativeCutoff (originalNativeAtlas S) i K)
  (δ : NativeCutoff (originalNativeAtlas S) i η.carrier) (m : ℕ)

include δ in
 theorem reconstruction_global_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ φ : SchwartzGraphCore 4 12 m,
    ‖coreInsertion (E29RetainedI13.targetForm S hS m)
      (RetainedTargetReconstruction.reconstructCoreStage S hS η φ).val‖ ≤
        B * ‖(φ : SchwartzGraphCompletion 4 12 m)‖ := by
  exact ChartNormComposition.reconstruction
    (RetainedTargetReconstruction.reconstructCoreStage S hS η)
    (rawChart S hS i η.carrier η.compact_carrier η.carrier_subset m)
    (physicalInsertion S hS i η.carrier m)
    (fun s => coreInsertion (E29RetainedI13.targetForm S hS m) s.val)
    (RawCutoffDeckPacket.graph (originalNativeAtlas S) (RetainedPacket.atlasLaws S)
    (fun j => P038.TargetCoefficientEnergy.Fibre 4 ((OriginalNativeColour S) j))
    (RetainedTargetReconstruction.reconstructionTransport S)
    (RetainedTargetReconstruction.reconstructionTransportLaws S)
    (RetainedTargetReconstruction.reconstructionTransport_smooth S)
    η (RetainedTargetReconstruction.reconstructionInverse S hS i)
    (RetainedTargetReconstruction.reconstructionInverse_smooth S hS i) (fixedCoordinates S hS i) m)
    (fun φ : SchwartzGraphCore 4 12 m => ‖(φ : SchwartzGraphCompletion 4 12 m)‖)
    1 (by norm_num)
    (raw_two_sided S hS i η.carrier η.compact_carrier η.carrier_subset δ m)
    (fun s => le_of_eq (one_mul _).symm)
    (reconstructCoreStage_graph S hS η m)
    (RawCutoffDeckPacket.graph_bound (originalNativeAtlas S) (RetainedPacket.atlasLaws S)
    (fun j => P038.TargetCoefficientEnergy.Fibre 4 ((OriginalNativeColour S) j))
    (RetainedTargetReconstruction.reconstructionTransport S)
    (RetainedTargetReconstruction.reconstructionTransportLaws S)
    (RetainedTargetReconstruction.reconstructionTransport_smooth S)
    η (RetainedTargetReconstruction.reconstructionInverse S hS i)
    (RetainedTargetReconstruction.reconstructionInverse_smooth S hS i) (fixedCoordinates S hS i) m)

def reconstructGlobalCore : SchwartzGraphCore 4 12 m →ₗ[ℝ]
    completedCore (E29RetainedI13.targetForm S hS m) :=
  (coreInsertion (E29RetainedI13.targetForm S hS m)).comp
    ((Stage S hS i η.carrier).subtype.comp
      (RetainedTargetReconstruction.reconstructCoreStage S hS η))

/-- Extension of exactly that original core packet map. -/
def reconstructGlobal : SchwartzGraphCompletion 4 12 m →L[ℝ]
    completedCore (E29RetainedI13.targetForm S hS m) :=
  P038.OriginalReconstructionExtension.complete (reconstructGlobalCore S hS η m)

include δ in
 theorem reconstructGlobal_core (φ : SchwartzGraphCore 4 12 m) :
    reconstructGlobal S hS η m (φ : SchwartzGraphCompletion 4 12 m) =
      coreInsertion (E29RetainedI13.targetForm S hS m)
        (RetainedTargetReconstruction.reconstructCoreStage S hS η φ).val := by
  have h := reconstruction_global_bound S hS η δ m
  exact P038.OriginalReconstructionExtension.complete_core
    (reconstructGlobalCore S hS η m) h.choose h.choose_spec.2 φ

#print axioms reconstruction_global_bound
#print axioms reconstructGlobal_core
end P053.RetainedTargetLocalized

end -- close original noncomputable section
