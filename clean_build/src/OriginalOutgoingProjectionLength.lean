import OriginalOutgoingRelativeNativeBudget
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFullDiskTransition
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapPuncturedProjection
open SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001

def originalOutgoingDeckMetricInvariant
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) : Prop :=
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ z u v,g (capFilledPositiveDeck x d n z)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z u)
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capFilledPositiveDeck x d n) z v)=g z u v

theorem originalOutgoingProjection_speed
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hdeck : originalOutgoingDeckMetricInvariant x d n hn g)
    (c : ℝ → CapFilledCarrier x d n) (t : ℝ)
    (hc : c t∈range (capCoverInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 c t →
    ambientSpeed (𝓡∂ 4) (capDownstairsMetric x d n hn g) (capBranchedProjection x d n ∘ c) t =
      ambientSpeed (𝓡∂ 4) g c t := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro sc
  obtain ⟨e,he⟩ := hc
  have sp := capBranchedProjection_smoothAt_cover x d n hn e
  rw [he] at sp
  have D := mfderiv_comp t (sp.mdifferentiableAt (by simp)) (sc.mdifferentiableAt (by simp))
  have D1 := congrArg (fun L=>L 1) D
  have hp := capDownstairsMetric_actual_pullback x d n hn g hdeck e
    (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) c t 1) (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) c t 1)
  rw [he] at hp
  unfold ambientSpeed ambientVelocity
  dsimp only
  rw [D1]
  exact congrArg Real.sqrt hp

theorem originalOutgoingProjection_joinedLength
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hdeck : originalOutgoingDeckMetricInvariant x d n hn g)
    (U : Set (CapFilledCarrier x d n)) (hU : U⊆range (capCoverInclusion x d n))
    (a b : CapFilledCarrier x d n) (l : ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ambientPathLength (𝓡∂ 4) g U a b l →
    ambientPathLength (𝓡∂ 4) (capDownstairsMetric x d n hn g)
      (capBranchedProjection x d n '' U) (capBranchedProjection x d n a) (capBranchedProjection x d n b) l := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro path
  induction path with
  | leg c sm inside =>
    have reg : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 (capBranchedProjection x d n ∘ c) t := by
      intro t ht
      obtain ⟨e,he⟩ := hU (inside ht)
      have sp := capBranchedProjection_smoothAt_cover x d n hn e
      rw [he] at sp
      exact (sp.of_le (by simp)).comp t (sm t ht)
    have eq : (∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) (capDownstairsMetric x d n hn g) (capBranchedProjection x d n ∘ c) t) =
        ∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g c t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact originalOutgoingProjection_speed x d n hn g hdeck c t (hU (inside ht)) (sm t ht)
    rw [←eq]
    exact ambientPathLength.leg _ reg (fun t ht=>⟨c t,inside ht,rfl⟩)
  | join _ _ ih jh => exact ih.join jh
#print axioms originalOutgoingProjection_speed
#print axioms originalOutgoingProjection_joinedLength
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
