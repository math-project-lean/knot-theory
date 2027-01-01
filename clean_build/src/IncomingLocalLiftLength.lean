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


theorem actual_local_inverse_speed (a : incomingComplementOpen) (c : ℝ → incomingComplementOpen) (t : ℝ)
    (sm : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 c t)
    (ht : c t ∈ (actualIncomingOrdinaryProjectionChart n hn a).target) :
    ambientSpeed (𝓡 4) (incomingUpstairsTensor x d S hn)
      ((actualIncomingOrdinaryProjectionChart n hn a).symm ∘ c) t =
      ambientSpeed (𝓡 4) (incomingDownstairsTensor x d S hn) c t := by
  let e := actualIncomingOrdinaryProjectionChart n hn a
  let lift := e.symm ∘ c
  have reg : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 lift t :=
    (((e.contMDiffOn_invFun _ ht).contMDiffAt (e.open_target.mem_nhds ht)).of_le (by simp)).comp t sm
  have post : (actualIncomingNativeCapProjection n ∘ lift) =ᶠ[𝓝 t] c := by
    filter_upwards [sm.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht)] with s hs
    change actualIncomingNativeCapProjection n (e.symm (c s)) = c s
    rw [←actualIncomingOrdinaryProjectionChart_apply n hn a]
    exact e.right_inv hs
  rw [←actual_cover_speed x d S hn lift t reg]
  have hd := post.mfderiv_eq (I:=𝓘(ℝ,ℝ)) (I':=𝓡 4)
  let J := fun (q : incomingComplementOpen) (L : ℝ →L[ℝ] E4) =>
    Real.sqrt (incomingDownstairsTensor x d S hn q (L 1) (L 1))
  exact congrArg₂ J post.self_of_nhds hd

theorem actual_local_inverse_joined_length (a : incomingComplementOpen) {b c : incomingComplementOpen} {l : ℝ}
    (path : ambientPathLength (𝓡 4) (incomingDownstairsTensor x d S hn)
      (actualIncomingOrdinaryProjectionChart n hn a).target b c l) :
    ambientPathLength (𝓡 4) (incomingUpstairsTensor x d S hn) univ
      ((actualIncomingOrdinaryProjectionChart n hn a).symm b)
      ((actualIncomingOrdinaryProjectionChart n hn a).symm c) l := by
  let e := actualIncomingOrdinaryProjectionChart n hn a
  induction path with
  | leg c sm inside =>
    have reg : ∀ t ∈ Icc (0:ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (e.symm ∘ c) t := by
      intro t ht
      exact (((e.contMDiffOn_invFun _ (inside ht)).contMDiffAt (e.open_target.mem_nhds (inside ht))).of_le (by simp)).comp t (sm t ht)
    have eq : (∫ t in (0:ℝ)..1, ambientSpeed (𝓡 4) (incomingUpstairsTensor x d S hn) (e.symm ∘ c) t) =
        ∫ t in (0:ℝ)..1, ambientSpeed (𝓡 4) (incomingDownstairsTensor x d S hn) c t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact actual_local_inverse_speed x d S hn a c t (sm t ht) (inside ht)
    rw [←eq]
    exact ambientPathLength.leg _ reg (fun _ _ => mem_univ _)
  | join _ _ ih jh => exact ih.join jh
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming715
