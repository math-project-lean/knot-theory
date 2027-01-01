import OriginalOutgoingProjectionLength
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110
open SourceActualCapProjectionMetric001 SourceActualCapOrdinaryMetric001 SourceActualTwoCapComplement

theorem originalOutgoingOrdinary_speed
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (c : ℝ → outgoingComplementOpen x d) (t : ℝ)
    (sc : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 c t) :
    ambientSpeed (𝓡∂ 4) (capDownstairsMetric x d n hn g) (actualOutgoingClosedBallPoint x d ∘ c) t =
      ambientSpeed (𝓡 4) (actualOutgoingMetricTensor x d n hn g) c t := by
  have D := mfderiv_comp t ((actualOutgoingClosedBallPoint_smooth x d).mdifferentiable (by simp) (c t))
    (sc.mdifferentiableAt (by simp))
  have D1 := congrArg (fun L=>L 1) D
  unfold ambientSpeed ambientVelocity
  dsimp only
  rw [D1]
  exact congrArg Real.sqrt (actualOutgoingMetricTensor_apply x d n hn g (c t)
    (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) c t 1) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) c t 1)).symm

theorem originalOutgoingOrdinary_joinedLength
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (U : Set (outgoingComplementOpen x d)) (a b : outgoingComplementOpen x d) (l : ℝ)
    (path : ambientPathLength (𝓡 4) (actualOutgoingMetricTensor x d n hn g) U a b l) :
    ambientPathLength (𝓡∂ 4) (capDownstairsMetric x d n hn g)
      (actualOutgoingClosedBallPoint x d '' U) (actualOutgoingClosedBallPoint x d a) (actualOutgoingClosedBallPoint x d b) l := by
  induction path with
  | leg c sm inside =>
    have reg : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 (actualOutgoingClosedBallPoint x d ∘ c) t :=
      fun t ht=>((actualOutgoingClosedBallPoint_smooth x d).of_le (by simp) _).comp t (sm t ht)
    have eq : (∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) (capDownstairsMetric x d n hn g) (actualOutgoingClosedBallPoint x d ∘ c) t) =
        ∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) (actualOutgoingMetricTensor x d n hn g) c t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact originalOutgoingOrdinary_speed x d n hn g c t (sm t ht)
    rw [←eq]
    exact ambientPathLength.leg _ reg (fun t ht=>⟨c t,inside ht,rfl⟩)
  | join _ _ ih jh => exact ih.join jh
#print axioms originalOutgoingOrdinary_speed
#print axioms originalOutgoingOrdinary_joinedLength
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
