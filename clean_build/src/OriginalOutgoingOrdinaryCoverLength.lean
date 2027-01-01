import OriginalOutgoingOrdinaryCover
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceSmoothTensorPullback
open KnotHolonomy.ContractRevision20261110
open SourceActualCapProjectionMetric001 SourceActualCapOrdinaryMetric001 SourceActualTwoCapComplement

def originalOutgoingOrdinaryRestriction
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    originalOutgoingOrdinaryUpstairsOpen x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact smoothTensorPullback (𝓡∂ 4) (𝓡∂ 4) Subtype.val g

theorem originalOutgoingOrdinaryRestriction_speed
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (c : ℝ → originalOutgoingOrdinaryUpstairsOpen x d n) (t : ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 c t →
    ambientSpeed (𝓡∂ 4) g (Subtype.val ∘ c) t =
      ambientSpeed (𝓡∂ 4) (originalOutgoingOrdinaryRestriction x d n hn g) c t := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro sc
  have D := mfderiv_comp t ((contMDiff_subtype_val (n:=1) (c t)).mdifferentiableAt (by simp)) (sc.mdifferentiableAt (by simp))
  have D1 := congrArg (fun L=>L 1) D
  unfold ambientSpeed ambientVelocity
  dsimp only
  rw [D1]
  rfl

theorem originalOutgoingOrdinaryCover_speed
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hdeck : originalOutgoingDeckMetricInvariant x d n hn g)
    (c : ℝ → originalOutgoingOrdinaryUpstairsOpen x d n) (t : ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 c t →
    ambientSpeed (𝓡 4) (actualOutgoingMetricTensor x d n hn g) (originalOutgoingOrdinaryProjection x d n ∘ c) t =
      ambientSpeed (𝓡∂ 4) (originalOutgoingOrdinaryRestriction x d n hn g) c t := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro sc
  have si : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 (Subtype.val ∘ c) t := (contMDiff_subtype_val (c t)).comp t sc
  have sp : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (originalOutgoingOrdinaryProjection x d n ∘ c) t :=
    (((originalOutgoingOrdinaryProjection_smooth x d n hn).of_le (by simp)) (c t)).comp t sc
  have hp := originalOutgoingProjection_speed x d n hn g hdeck (Subtype.val ∘ c) t (c t).property.1 si
  have ho := originalOutgoingOrdinary_speed x d n hn g (originalOutgoingOrdinaryProjection x d n ∘ c) t sp
  have hi := originalOutgoingOrdinaryRestriction_speed x d n hn g c t sc
  exact ho.symm.trans (hp.trans hi)

theorem originalOutgoingOrdinaryCover_joinedLength
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hdeck : originalOutgoingDeckMetricInvariant x d n hn g)
    (U : Set (originalOutgoingOrdinaryUpstairsOpen x d n))
    (a b : originalOutgoingOrdinaryUpstairsOpen x d n) (l : ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ambientPathLength (𝓡∂ 4) (originalOutgoingOrdinaryRestriction x d n hn g) U a b l →
    ambientPathLength (𝓡 4) (actualOutgoingMetricTensor x d n hn g)
      (originalOutgoingOrdinaryProjection x d n '' U) (originalOutgoingOrdinaryProjection x d n a)
      (originalOutgoingOrdinaryProjection x d n b) l := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro path
  induction path with
  | leg c sm inside =>
    have reg : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (originalOutgoingOrdinaryProjection x d n ∘ c) t :=
      fun t ht=>(((originalOutgoingOrdinaryProjection_smooth x d n hn).of_le (by simp)) (c t)).comp t (sm t ht)
    have eq : (∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) (actualOutgoingMetricTensor x d n hn g) (originalOutgoingOrdinaryProjection x d n ∘ c) t) =
        ∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) (originalOutgoingOrdinaryRestriction x d n hn g) c t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact originalOutgoingOrdinaryCover_speed x d n hn g hdeck c t (sm t ht)
    rw [←eq]
    exact ambientPathLength.leg _ reg (fun t ht=>⟨c t,inside ht,rfl⟩)
  | join _ _ ih jh => exact ih.join jh
#print axioms originalOutgoingOrdinaryRestriction_speed
#print axioms originalOutgoingOrdinaryCover_speed
#print axioms originalOutgoingOrdinaryCover_joinedLength
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
