import KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
import KnotHolonomy.ContractRevision20261110.SourceActualCapMetricMatch001
import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMatchedCover

/-!
The descended tensor on the literal outgoing ordinary piece agrees with
the original physical collar tensor on the SAME selected matching V.
Both changes of tangent coordinates are actual manifold derivatives.
The matching width refines the existing two-cap cover without changing X.
This is an actual metric compatibility input to global gluing, not a
construction of the global closed operator.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetricMatch001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceCapFullDiskTransition
open SourceCapFilledChartedSpace SourceCapFilledDeckSmooth SourceCapMatchedCollarMetric
open SourceActualCapPuncturedCollar SourceActualCapInteriorCollar SourceActualCapCollarMetric
open SourceActualCapAttachment SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open SourceActualCapProjectionMetric001 SourceActualCapOrdinaryMetric001 SourceActualCapMetricMatch001
open SourceActualTwoCapMatchedCover

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capPuncturedToOutgoing (q : capPuncturedCollarOpen x d) : outgoingComplementOpen x d :=
  ⟨⟨q.val,capInteriorCollar_inside_ball x d (capPuncturedToInterior x d q)⟩,q.property.2⟩

theorem capPuncturedToOutgoing_smooth :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (capPuncturedToOutgoing x d) := by
  apply (ContMDiff.subtypeVal_comp_iff (outgoingComplementOpen x d) _).mp
  apply (ContMDiff.subtypeVal_comp_iff (capAttachmentBall x d) _).mp
  exact contMDiff_subtype_val

theorem capPuncturedToOutgoing_closedBall :
    actualOutgoingClosedBallPoint x d ∘ capPuncturedToOutgoing x d =
      capPuncturedClosedBallPoint x d := rfl

variable (n : ℕ) (hn : 0 < n) {omega : ℝ}
  (S : ASDSetup.Raw d.disk n omega) (hS : S.GeometryConditions) (anchor : Circle)
  (g : ∀ z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (hdeck : letI := capFilledChartedSpace x d n hn
    ∀ z : CapFilledCarrier x d n, ∀ u v : TangentSpace (𝓡∂ 4) z,
      g (capFilledPositiveDeck x d n z)
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z u)
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z v) = g z u v)
  (W : Set (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
  (hg : ∀ z ∈ W, g z = capMatchedCollarTensor x d n hn S anchor z)
  (hVW : capBranchedProjection x d n ⁻¹' (V : Set ClosedBall4) ⊆ W)

include hS hdeck hg hVW in
theorem actualOutgoingMetric_pullback_original_collar
    (q : capPuncturedCollarOpen x d) (hqV : capPuncturedClosedBallPoint x d q ∈ V)
    (u v : TangentSpace (𝓡 4) q) :
    actualOutgoingMetricTensor x d n hn g (capPuncturedToOutgoing x d q)
      (mfderiv (𝓡 4) (𝓡 4) (capPuncturedToOutgoing x d) q u)
      (mfderiv (𝓡 4) (𝓡 4) (capPuncturedToOutgoing x d) q v) =
        capMetricTensor x d S q u v := by
  have hA := (actualOutgoingClosedBallPoint_smooth x d (capPuncturedToOutgoing x d q))
    |>.mdifferentiableAt (by simp)
  have hB := (capPuncturedToOutgoing_smooth x d q).mdifferentiableAt (by simp)
  have hD : (mfderiv (𝓡 4) (𝓡∂ 4) (actualOutgoingClosedBallPoint x d)
      (capPuncturedToOutgoing x d q)).comp
      (mfderiv (𝓡 4) (𝓡 4) (capPuncturedToOutgoing x d) q) =
        mfderiv (𝓡 4) (𝓡∂ 4) (capPuncturedClosedBallPoint x d) q := by
    rw [←mfderiv_comp q hA hB,capPuncturedToOutgoing_closedBall]
  rw [actualOutgoingMetricTensor_apply]
  change capDownstairsMetric x d n hn g (capPuncturedClosedBallPoint x d q)
    (((mfderiv (𝓡 4) (𝓡∂ 4) (actualOutgoingClosedBallPoint x d)
      (capPuncturedToOutgoing x d q)).comp
      (mfderiv (𝓡 4) (𝓡 4) (capPuncturedToOutgoing x d) q)) u)
    (((mfderiv (𝓡 4) (𝓡∂ 4) (actualOutgoingClosedBallPoint x d)
      (capPuncturedToOutgoing x d q)).comp
      (mfderiv (𝓡 4) (𝓡 4) (capPuncturedToOutgoing x d) q)) v) = _
  rw [hD]
  exact capDownstairsMetric_original_collar x d n hn S g hdeck hS anchor W V hg hVW q hqV u v

include hS hdeck hg hVW in
theorem exists_sameV_original_metric_refinement
    (hV : ∀ y : ClosedBall4, ‖y.val‖ = 1 → y ∈ V) :
    ∃ beta : ℝ, 0 < beta ∧ beta < capAttachmentWidth x d ∧
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ beta →
        range (outgoingComplementInclusion x d S.completion) ∪
          range (incomingComplementInclusion x d S.completion) ∪
            range (retainedOriginalComplementInclusion x d S.completion gamma) = univ ∧
        ∀ (q : capPuncturedCollarOpen x d)
          (r : retainedOriginalComplementOpen x d S.completion gamma),
          outgoingComplementInclusion x d S.completion (capPuncturedToOutgoing x d q) =
            retainedOriginalComplementInclusion x d S.completion gamma r →
          ∀ u v : TangentSpace (𝓡 4) q,
            actualOutgoingMetricTensor x d n hn g (capPuncturedToOutgoing x d q)
              (mfderiv (𝓡 4) (𝓡 4) (capPuncturedToOutgoing x d) q u)
              (mfderiv (𝓡 4) (𝓡 4) (capPuncturedToOutgoing x d) q v) =
                capMetricTensor x d S q u v := by
  obtain ⟨beta,hpos,hsmall,_,hcover,_,hmatch⟩ :=
    exists_sameV_twoCap_refinement x d S.completion V hV
  refine ⟨beta,hpos,hsmall,?_⟩
  intro gamma hgamma hgb
  refine ⟨hcover gamma hgamma hgb,?_⟩
  intro q r he u v
  have hm := hmatch gamma hgb (capPuncturedToOutgoing x d q) r he
  obtain ⟨y,hy,heq⟩ := hm
  have hyq : y = capPuncturedClosedBallPoint x d q := Subtype.ext heq
  apply actualOutgoingMetric_pullback_original_collar x d n hn S hS anchor g hdeck W V hg hVW q
  exact hyq ▸ hy

#print axioms actualOutgoingMetric_pullback_original_collar
#print axioms exists_sameV_original_metric_refinement
end KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetricMatch001
