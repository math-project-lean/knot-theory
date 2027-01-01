import OriginalOutgoingOrdinaryCoverLength
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceSmoothTensorPullback
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001

def originalOpenCapRestriction
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) : U → E4 →L[ℝ] E4 →L[ℝ] ℝ := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact smoothTensorPullback (𝓡∂ 4) (𝓡∂ 4) Subtype.val g

theorem originalOpenCapRestriction_joinedLength
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (V : Set U) (a b : U) (l : ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ambientPathLength (𝓡∂ 4) (originalOpenCapRestriction x d n hn U g) V a b l →
    ambientPathLength (𝓡∂ 4) g (Subtype.val '' V) a.val b.val l := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro path
  induction path with
  | leg c sm inside =>
    have reg : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 (Subtype.val ∘ c) t :=
      fun t ht=>(contMDiff_subtype_val (c t)).comp t (sm t ht)
    have eq : (∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (Subtype.val ∘ c) t) =
        ∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) (originalOpenCapRestriction x d n hn U g) c t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have D := mfderiv_comp t ((contMDiff_subtype_val (n:=1) (c t)).mdifferentiableAt (by simp)) ((sm t ht).mdifferentiableAt (by simp))
      have D1 := congrArg (fun L=>L 1) D
      unfold ambientSpeed ambientVelocity
      dsimp only
      rw [D1]
      rfl
    rw [←eq]
    exact ambientPathLength.leg _ reg (fun t ht=>⟨c t,inside ht,rfl⟩)
  | join _ _ ih jh => exact ih.join jh

theorem originalOutgoingPuncturedProjection_joinedLength
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hdeck : originalOutgoingDeckMetricInvariant x d n hn g)
    (V : Set (originalOutgoingPuncturedOpen x d n)) (a b : originalOutgoingPuncturedOpen x d n) (l : ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ambientPathLength (𝓡∂ 4) (originalOpenCapRestriction x d n hn (originalOutgoingPuncturedOpen x d n) g) V a b l →
    ambientPathLength (𝓡∂ 4) (capDownstairsMetric x d n hn g)
      (capBranchedProjection x d n '' (Subtype.val '' V)) (capBranchedProjection x d n a.val) (capBranchedProjection x d n b.val) l := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro path
  have sub : (Subtype.val '' V) ⊆ range (capCoverInclusion x d n) := by
    rintro z ⟨q,hq,rfl⟩
    exact q.property
  exact originalOutgoingProjection_joinedLength x d n hn g hdeck (Subtype.val '' V) sub a.val b.val l
    (originalOpenCapRestriction_joinedLength x d n hn (originalOutgoingPuncturedOpen x d n) g V a b l path)
#print axioms originalOpenCapRestriction_joinedLength
#print axioms originalOutgoingPuncturedProjection_joinedLength
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
