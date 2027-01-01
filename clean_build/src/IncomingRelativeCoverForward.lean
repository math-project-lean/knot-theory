import IncomingCoverLength
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming715
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualTwoCapComplement SourceActualIncomingUnknotCollar001
open SourceActualIncomingNativeCapDescent001 SourceActualIncomingOrdinaryCover001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingMetricRestriction001 SourceActualIncomingMetricDescent001
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw d.disk n omega) (hn : 0<n)

theorem actualCover_relativeForward (T:Set incomingComplementOpen) {a b : incomingComplementOpen} {l : ℝ}
    (h : ambientPathLength (𝓡 4) (incomingUpstairsTensor x d S hn) ((actualIncomingNativeCapProjection n) ⁻¹' T) a b l) :
    ambientPathLength (𝓡 4) (incomingDownstairsTensor x d S hn) T
      (actualIncomingNativeCapProjection n a) (actualIncomingNativeCapProjection n b) l := by
  induction h with
  | leg c sm inside =>
    have reg : ∀ t ∈ Icc (0:ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1
        (actualIncomingNativeCapProjection n ∘ c) t := by
      intro t ht
      exact ((actual_cover_contMDiffAt hn (c t)).of_le (by simp)).comp t (sm t ht)
    have eq : (∫ t in (0:ℝ)..1, ambientSpeed (𝓡 4) (incomingDownstairsTensor x d S hn)
        (actualIncomingNativeCapProjection n ∘ c) t) =
        ∫ t in (0:ℝ)..1, ambientSpeed (𝓡 4) (incomingUpstairsTensor x d S hn) c t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact actual_cover_speed x d S hn c t (sm t ht)
    rw [←eq]
    exact ambientPathLength.leg _ reg (fun _ ht=>inside ht)
  | join _ _ ih jh => exact ih.join jh
theorem actualCover_relativeIntrinsic_le (T:Set incomingComplementOpen) (a b:incomingComplementOpen) :
    ambientIntrinsic (𝓡 4) (incomingDownstairsTensor x d S hn) T (actualIncomingNativeCapProjection n a) (actualIncomingNativeCapProjection n b) ≤
    ambientIntrinsic (𝓡 4) (incomingUpstairsTensor x d S hn) ((actualIncomingNativeCapProjection n) ⁻¹' T) a b := by
  apply le_iInf
  intro j
  exact iInf_le (fun s:{l:ℝ // ambientPathLength (𝓡 4) (incomingDownstairsTensor x d S hn) T _ _ l}=>ENNReal.ofReal s.val)
    ⟨j.val,actualCover_relativeForward x d S hn T j.property⟩
#print axioms actualCover_relativeIntrinsic_le
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming715
