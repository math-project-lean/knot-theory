import P053N12OriginalChannelCoreInsertions
import I13OriginalWeightReadback

/-! Literal I13 multiplication by the supplied positive channel weight.
These are compact-core linear equivalences, not bounded multipliers on
an unweighted whole space. Both genuine target slots use the same weight. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043WeightedChannelCores
open P036OriginalTargetDensity NativePositiveWeights NativeFiniteJets
open NativeSobolevCompletion NativeExteriorCompletion NativeExteriorJets NativeTargetJets
open I13OriginalGlobalTransport
universe u v
variable (Q : OriginalNativeAnalyticChannel.{u,v})

def sourceWeight : Q.SourceCore ≃ₗ[ℝ] Q.SourceCore :=
  coreEquiv (Q.ordered 1).toNativeLinearTransport Q.weight

def targetWeight : Q.TargetCore ≃ₗ[ℝ] Q.TargetCore :=
  targetEquiv (Q.ordered 0) Q.alternating2 Q.hodge Q.weight

theorem sourceWeight_value (s : Q.SourceCore) (i : Q.atlas.Chart) (z : Q.atlas.Model) :
    (sourceWeight Q s).val i z = Q.weight.val (Q.atlas.projection i z) • s.val i z := rfl

theorem sourceWeight_inverse_value (s : Q.SourceCore) (i : Q.atlas.Chart) (z : Q.atlas.Model) :
    ((sourceWeight Q).symm s).val i z = (Q.weight.val (Q.atlas.projection i z))⁻¹ • s.val i z := rfl

theorem targetWeight_scalar (s : Q.TargetCore) (i : Q.atlas.Chart) (z : Q.atlas.Model) :
    (targetWeight Q s).1.val i z = Q.weight.val (Q.atlas.projection i z) • s.1.val i z := rfl

theorem targetWeight_two (s : Q.TargetCore) (i : Q.atlas.Chart) (z : Q.atlas.Model) :
    (targetWeight Q s).2.val.val i z = Q.weight.val (Q.atlas.projection i z) • s.2.val.val i z := rfl

theorem targetWeight_two_ordered (s : Q.TargetCore) :
    alternatingCoreToOrdered Q.alternating2 (Q.ordered 2) ((targetWeight Q s).2.val) =
      coreEquiv (Q.ordered 2).toNativeLinearTransport Q.weight
        (alternatingCoreToOrdered Q.alternating2 (Q.ordered 2) s.2.val) :=
  I13OriginalPhysicalPairing.alternating_ordered_weight Q.alternating2 (Q.ordered 2) Q.hodge Q.weight s.2

theorem sourceInsertion_physical_weight (m : ℕ) (s : Q.SourceCore) :
    (Q.sourceInsertion m s).val.2 =
      sourceRealization Q.atlasLaws Q.connection Q.metric Q.reference_smooth Q.lc_smooth
        Q.actual_first_covariant Q.measure (Q.ordered 1) m
        (coreInsertion (globalFiniteJetPreInner (R := Q.ordered 1) Q.atlasLaws Q.connection
          Q.metric Q.reference_smooth Q.lc_smooth Q.actual_first_covariant m Q.measure)
          (sourceWeight Q s)) :=
  P039OriginalChannelDensity.sourceInsertion_physical_weight Q m s

theorem targetInsertion_physical_weight (m : ℕ) (s : Q.TargetCore) :
    (Q.targetInsertion m s).val.2 =
      targetRealization Q.atlasLaws Q.connection Q.metric Q.reference_smooth Q.lc_smooth
        Q.actual_first_covariant Q.measure (Q.ordered 0) Q.alternating2 (Q.ordered 2) Q.hodge m
        (coreInsertion (globalExteriorFiniteJetPreInner Q.atlasLaws Q.connection Q.metric
          Q.reference_smooth Q.lc_smooth Q.actual_first_covariant m Q.measure
          (Q.ordered 0) Q.alternating2 (Q.ordered 2) Q.hodge) (targetWeight Q s)) :=
  target_core_weight Q.atlasLaws Q.connection Q.metric Q.reference_smooth Q.lc_smooth
    Q.actual_first_covariant Q.measure (Q.ordered 0) Q.alternating2 (Q.ordered 2) Q.hodge Q.weight m s

#print axioms sourceWeight
#print axioms targetWeight
#print axioms sourceInsertion_physical_weight
#print axioms targetInsertion_physical_weight
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043WeightedChannelCores
