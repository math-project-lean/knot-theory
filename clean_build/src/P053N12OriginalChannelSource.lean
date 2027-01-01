import P053N12OriginalNativeChannel

/-! Exact full-native rank-one density in the already constructed I13
weighted section/distribution channel. The map is the existing physical
core insertion followed by the existing linear isometric graph transport.
No carrier, measure, connection, norm, weight or full-chart core is replaced.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000
open Set Function MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P039OriginalChannelDensity
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion
open NativeTargetJets NativePositiveWeights NativePhysicalWeakAction NativeSobolevInclusions
open NativeCompactTestStages I13OriginalGlobalPairing I13OriginalGlobalTransport
open P036OriginalTargetDensity

universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v}) (m : ℕ)

/-- The actual finite-jet norm completion and the actual weighted physical
section/distribution graph are related by I13's same linear isometry. -/
def sourceCompletionTransport :
    completedCore (globalFiniteJetPreInner (R := D.ordered 1)
      D.atlasLaws D.connection D.metric D.reference_smooth D.lc_smooth
      D.actual_first_covariant m D.measure) ≃ₗᵢ[ℝ] D.SourceSpace m :=
  sourceTransport D.atlasLaws D.connection D.metric D.reference_smooth D.lc_smooth
    D.actual_first_covariant D.measure (D.ordered 1) D.weight m

@[simp] theorem sourceInsertion_eq_transport (s : D.SourceCore) :
    D.sourceInsertion m s = sourceCompletionTransport D m
      (coreInsertion (globalFiniteJetPreInner (R := D.ordered 1)
        D.atlasLaws D.connection D.metric D.reference_smooth D.lc_smooth
        D.actual_first_covariant m D.measure) s) := rfl

/-- The norm and therefore the topology used by density are the original
I13 finite-jet completion norm, carried by its proved graph isometry. -/
theorem sourceInsertion_norm_sq (s : D.SourceCore) :
    ‖D.sourceInsertion m s‖ ^ 2 =
      (globalFiniteJetPreInner (R := D.ordered 1)
        D.atlasLaws D.connection D.metric D.reference_smooth D.lc_smooth
        D.actual_first_covariant m D.measure).inner s s := by
  rw [sourceInsertion_eq_transport, (sourceCompletionTransport D m).norm_map]
  exact coreInsertion_norm_sq _ s

/-- The same full-native compact core is dense in the actual weighted
source graph of every original channel and every finite Sobolev order.
The proof explicitly uses continuity and surjectivity of the same I13
isometry, and density of the original finite-jet null-quotient completion. -/
theorem sourceInsertion_denseRange : DenseRange (D.sourceInsertion m) := by
  exact (sourceCompletionTransport D m).surjective.denseRange.comp
    (coreInsertion_denseRange (globalFiniteJetPreInner (R := D.ordered 1)
      D.atlasLaws D.connection D.metric D.reference_smooth D.lc_smooth
      D.actual_first_covariant m D.measure))
    (sourceCompletionTransport D m).continuous

/-- The transport's distribution component retains the original positive
weight; its action is exactly I13's proved physical core-weight law. -/
theorem sourceInsertion_physical_weight (s : D.SourceCore) :
    (D.sourceInsertion m s).val.2 =
      sourceRealization D.atlasLaws D.connection D.metric D.reference_smooth
        D.lc_smooth D.actual_first_covariant D.measure (D.ordered 1) m
        (coreInsertion (globalFiniteJetPreInner (R := D.ordered 1)
          D.atlasLaws D.connection D.metric D.reference_smooth D.lc_smooth
          D.actual_first_covariant m D.measure)
          (coreEquiv (D.ordered 1).toNativeLinearTransport D.weight s)) :=
  source_core_weight D.atlasLaws D.connection D.metric D.reference_smooth D.lc_smooth
    D.actual_first_covariant D.measure (D.ordered 1) D.weight m s

#print axioms sourceCompletionTransport
#print axioms sourceInsertion_norm_sq
#print axioms sourceInsertion_denseRange
#print axioms sourceInsertion_physical_weight
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P039OriginalChannelDensity
