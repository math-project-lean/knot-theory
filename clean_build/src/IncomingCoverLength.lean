import KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricDescent001
import OriginalLengthInfimumCriterion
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

include hn in
theorem actual_cover_contMDiffAt (p : incomingComplementOpen) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (actualIncomingNativeCapProjection n) p := by
  let e := actualIncomingOrdinaryProjectionChart n hn p
  have hs := actualIncomingOrdinaryProjectionChart_source n hn p
  have sm := (e.contMDiffOn_toFun p hs).contMDiffAt (e.open_source.mem_nhds hs)
  rw [actualIncomingOrdinaryProjectionChart_toFun] at sm
  exact sm

theorem actual_cover_speed (c : ℝ → incomingComplementOpen) (t : ℝ)
    (sm : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 c t) :
    ambientSpeed (𝓡 4) (incomingDownstairsTensor x d S hn) (actualIncomingNativeCapProjection n ∘ c) t =
      ambientSpeed (𝓡 4) (incomingUpstairsTensor x d S hn) c t := by
  have D := mfderiv_comp t ((actual_cover_contMDiffAt hn (c t)).mdifferentiableAt (by simp))
    (sm.mdifferentiableAt (by simp))
  have D1 := congrArg (fun L => L 1) D
  unfold ambientSpeed ambientVelocity
  dsimp only
  rw [D1]
  exact congrArg Real.sqrt (incomingDownstairsTensor_actual_pullback x d S hn (c t)
    (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) c t 1) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) c t 1))

theorem actual_cover_joined_length {a b : incomingComplementOpen} {l : ℝ}
    (h : ambientPathLength (𝓡 4) (incomingUpstairsTensor x d S hn) univ a b l) :
    ambientPathLength (𝓡 4) (incomingDownstairsTensor x d S hn) univ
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
    exact ambientPathLength.leg _ reg (fun _ _ => mem_univ _)
  | join _ _ ih jh => exact ih.join jh
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming715
