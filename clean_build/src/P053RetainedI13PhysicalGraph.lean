import P053RetainedSignedLocalization
import P053HeterogeneousRetainedCalls
import P053RetainedSignedI13

/- Original unverified source: P053RetainedPhysicalGraph.lean. Named declarations retained. -/
#check "P053RetainedPhysicalGraph_BLOCK_BEGIN"
/-! Original retained full physical graph, tested on every original genuine
compact target core, implies the very same E27 chart equation. Every I06
frame, metric coefficient, packet and signed duality is an actual producer. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped Topology ContDiff InnerProductSpace Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeFiniteJets NativeEuclideanL2 NativeSobolevCompletion NativePositiveWeights P038.Cutoffs P038.SignedFourier
namespace P053.RetainedPhysicalGraph
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]

/-- This is the full original smooth-target graph, at every signed order. -/
def WeakGraph (w : BaseWeight (originalNativeAtlas S)) (s : ℤ)
    (u : PhysicalSigned.Carrier (E29RetainedI13.orderedForm S hS 1) s)
    (Pu : PhysicalSigned.Carrier (E29RetainedI13.targetForm S hS) s) : Prop :=
  ∀ a : E29RetainedI13.targetCore S hS,
    PhysicalSigned.distribution (E29RetainedI13.orderedForm S hS 1) (RetainedSignedI13.sourceDown S hS)
      s u (weightedAdjoint S hS w a) =
    PhysicalSigned.distribution (E29RetainedI13.targetForm S hS) (RetainedSignedI13.targetDown S hS) s Pu a

 theorem full_graph_to_same_E27 {i : (originalNativeAtlas S).Chart} {K : Set (NativeE 4)}
    (c : NestedCutoffs (originalNativeAtlas S) i K) (w : BaseWeight (originalNativeAtlas S)) (s : ℤ)
    (u : PhysicalSigned.Carrier (E29RetainedI13.orderedForm S hS 1) s)
    (Pu : PhysicalSigned.Carrier (E29RetainedI13.targetForm S hS) s)
    (hPu : WeakGraph S hS w s u Pu) :
    E27.OriginalGraph c (leading S hS i) (leading_smooth S hS i)
      (zero S hS w i) (zero_smooth S hS w i) s
      (RetainedSignedLocalization.sourceLocal S hS c.outer s u)
      (RetainedSignedLocalization.targetLocal S hS c.outer s Pu) := by
  apply RawComputedNativeAdjoint.full_physical_graph_to_E27
    (A := originalNativeAtlas S) (F := OriginalNativeColour S)
    (B := originalNativeAdjoint S) (metric := originalNativeMetric S hS)
    (C := originalUnifiedCoefficient S hS)
    (R0 := RetainedPacket.ordered S 0) (Ra := RetainedPacket.alternating S)
    (R1 := RetainedPacket.ordered S 1) (R2 := RetainedPacket.ordered S 2)
    (H := RetainedHodge.hodgeTwo S hS)
    (hCs := originalUnifiedCoefficient_smooth S hS)
    (hCa := RetainedConnection.original_colour_arrow S hS)
    (hCd := RetainedConnection.original_colour_deck S hS)
    (hLift := originalNativeAtlas_lift_complete S) (c := c) (w := w)
    (source := RetainedFrame.originalPhysicalSource S hS i)
    (sourceInverse := RetainedFrame.originalPhysicalSourceInverse S hS i)
    (targetInverse := RetainedFrame.originalPhysicalTargetInverse S hS i)
    (packetInverse := RetainedTargetReconstruction.reconstructionInverse S hS i)
    (source_inverse := RetainedFrame.originalPhysicalSource_inverse_source S hS i)
    (packet_inverse := fun z v => by
      change (continuousMultilinearCurryFin0 ℝ (NativeE 4) ((OriginalNativeColour S) i)
        ((RetainedTargetReconstruction.reconstructionInverse S hS i z v).1),
        (RetainedTargetReconstruction.reconstructionInverse S hS i z v).2) = _
      exact ((continuousMultilinearCurryFin0 ℝ (NativeE 4) ((OriginalNativeColour S) i)).toContinuousLinearEquiv.prodCongr
        (ContinuousLinearEquiv.refl ℝ (NativeAlternating 4 2 ((OriginalNativeColour S) i)))).apply_symm_apply _)
    (source_smooth := RetainedFrame.originalPhysicalSource_smooth S hS i)
    (target_smooth := RetainedFrame.originalPhysicalTargetInverse_smooth S hS i)
    (packet_smooth := RetainedTargetReconstruction.reconstructionInverse_smooth S hS i)
    (sourceReconstruct := RetainedSourceReconstruction.reconstructCoreStage S hS c.outer)
    (targetReconstruct := RetainedTargetReconstruction.reconstructCoreStage S hS c.outer)
    (source_readback := RetainedSourceReconstruction.reconstructCoreStage_readback S hS c.outer)
    (target_readback := fun f => by
      funext z
      have h := congrArg (DeckReconstruction.pairRead (originalNativeAtlas S) (OriginalNativeColour S) i)
        (RetainedTargetReconstruction.reconstructCoreStage_readback S hS c.outer f z)
      exact h)
    (sourcePair := PhysicalSigned.distribution (E29RetainedI13.orderedForm S hS 1)
      (RetainedSignedI13.sourceDown S hS) s)
    (targetPair := PhysicalSigned.distribution (E29RetainedI13.targetForm S hS)
      (RetainedSignedI13.targetDown S hS) s)
    (s := s)
    (localizeSource := RetainedSignedLocalization.sourceLocal S hS c.outer s)
    (localizeTarget := RetainedSignedLocalization.targetLocal S hS c.outer s)
    (source_duality := RetainedSignedLocalization.source_localization_duality S hS c.outer s)
    (target_duality := RetainedSignedLocalization.target_localization_duality S hS c.outer s)
    u Pu hPu

#print axioms weightedAdjoint_original
#print axioms principal_det
#print axioms full_graph_to_same_E27
end P053.RetainedPhysicalGraph

end -- close original noncomputable section

/- Original unverified source: P053RetainedI13PhysicalGraph.lean. Named declarations retained. -/
#check "P053RetainedI13PhysicalGraph_BLOCK_BEGIN"
/-! The literal original retained native I13 weak graph, at every signed
order and every original positive weight, supplies the same actual E27
chart equation. Weight conjugation is derived from the original native
test equivalences, not imposed as an extra chart graph assumption. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped Topology ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeFiniteJets NativeSobolevCompletion NativePositiveWeights P038.Cutoffs
namespace P053.RetainedI13PhysicalGraph
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
  [T2Space (Completion.Ambient d)]

def adjoint : E29RetainedI13.targetCore S hS →ₗ[ℝ] E29RetainedI13.sourceCore S :=
  RawDeckConnection.coreAdjoint (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) (originalNativeMetric S hS) (originalUnifiedCoefficient S hS)
    (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 1)
    (RetainedHodge.hodgeTwo S hS) (originalUnifiedCoefficient_smooth S hS)
    (RetainedConnection.original_colour_arrow S hS) (RetainedConnection.original_colour_deck S hS)

theorem adjoint_original (a : E29RetainedI13.targetCore S hS)
    (i : (originalNativeAtlas S).Chart) (z : NativeE 4)
    (hz : z ∈ (originalNativeAtlas S).domain i) :
    (adjoint S hS a).val i z =
      P038Geometry.nativeNormalizedAdjoint (originalNativeMetric S hS)
        (originalNativeConnection S hS) i
        (fun y => (a.1.val i y Fin.elim0,a.2.val.val i y)) z := by
  have h := RawDeckConnection.coreAdjoint_readback
    (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S)
    (originalNativeMetric S hS) (originalUnifiedCoefficient S hS)
    (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 1)
    (RetainedHodge.hodgeTwo S hS) (originalUnifiedCoefficient_smooth S hS)
    (RetainedConnection.original_colour_arrow S hS) (RetainedConnection.original_colour_deck S hS)
    a i z hz
  exact h.trans (ConnectionEquality.nativeNormalizedAdjoint_eq
    (RetainedPhysicalGraph.connection S hS) (originalNativeConnection S hS) i z rfl
    (RetainedConnection.original_tangent S hS i z hz) (originalNativeMetric S hS) _)

def NativeWeakGraph (w : BaseWeight (originalNativeAtlas S)) (s : ℤ)
    (U : RetainedSignedI13.SourceCarrier S hS w s)
    (PU : RetainedSignedI13.TargetCarrier S hS w s) : Prop :=
  ∀ a : E29RetainedI13.targetCore S hS,
    (RetainedSignedI13.sourceNative S hS w s U).val (adjoint S hS a) =
      (RetainedSignedI13.targetNative S hS w s PU).val a

theorem native_graph_to_physical (w : BaseWeight (originalNativeAtlas S)) (s : ℤ)
    (U : RetainedSignedI13.SourceCarrier S hS w s)
    (PU : RetainedSignedI13.TargetCarrier S hS w s)
    (hPu : NativeWeakGraph S hS w s U PU) :
    RetainedPhysicalGraph.WeakGraph S hS w s
      ((RetainedSignedI13.sourceUnitary S hS w s).symm U)
      ((RetainedSignedI13.targetUnitary S hS w s).symm PU) := by
  intro a
  let a₀ := (targetEquiv (RetainedPacket.ordered S 0) (RetainedPacket.alternating S)
    (RetainedHodge.hodgeTwo S hS) w).symm a
  have hs := RetainedSignedI13.source_unitary_native_read S hS w s
    ((RetainedSignedI13.sourceUnitary S hS w s).symm U) (adjoint S hS a₀)
  have ht := RetainedSignedI13.target_unitary_native_read S hS w s
    ((RetainedSignedI13.targetUnitary S hS w s).symm PU) a₀
  have hu := congrArg
    (fun v => (RetainedSignedI13.sourceNative S hS w s v).val (adjoint S hS a₀))
    ((RetainedSignedI13.sourceUnitary S hS w s).apply_symm_apply U)
  have hf := congrArg (fun v => (RetainedSignedI13.targetNative S hS w s v).val a₀)
    ((RetainedSignedI13.targetUnitary S hS w s).apply_symm_apply PU)
  have ha := congrArg
    (PhysicalSigned.distribution (E29RetainedI13.targetForm S hS)
      (RetainedSignedI13.targetDown S hS) s
      ((RetainedSignedI13.targetUnitary S hS w s).symm PU))
    ((targetEquiv (RetainedPacket.ordered S 0) (RetainedPacket.alternating S)
      (RetainedHodge.hodgeTwo S hS) w).apply_symm_apply a)
  exact hs.symm.trans (hu.trans ((hPu a₀).trans (hf.symm.trans (ht.trans ha))))

theorem native_graph_to_same_E27 {i : (originalNativeAtlas S).Chart}
    {K : Set (NativeE 4)} (c : NestedCutoffs (originalNativeAtlas S) i K)
    (w : BaseWeight (originalNativeAtlas S)) (s : ℤ)
    (U : RetainedSignedI13.SourceCarrier S hS w s)
    (PU : RetainedSignedI13.TargetCarrier S hS w s)
    (hPu : NativeWeakGraph S hS w s U PU) :
    E27.OriginalGraph c (RetainedPhysicalGraph.leading S hS i)
      (RetainedPhysicalGraph.leading_smooth S hS i)
      (RetainedPhysicalGraph.zero S hS w i) (RetainedPhysicalGraph.zero_smooth S hS w i) s
      (RetainedSignedLocalization.sourceLocal S hS c.outer s
        ((RetainedSignedI13.sourceUnitary S hS w s).symm U))
      (RetainedSignedLocalization.targetLocal S hS c.outer s
        ((RetainedSignedI13.targetUnitary S hS w s).symm PU)) :=
  RetainedPhysicalGraph.full_graph_to_same_E27 S hS c w s _ _
    (native_graph_to_physical S hS w s U PU hPu)

#print axioms adjoint_original
#print axioms native_graph_to_physical
#print axioms native_graph_to_same_E27
end P053.RetainedI13PhysicalGraph

end -- close original noncomputable section
