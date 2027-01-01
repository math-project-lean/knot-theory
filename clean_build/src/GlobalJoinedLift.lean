import SmoothGlobalLift
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming716
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualTwoCapComplement SourceActualIncomingUnknotCollar001
open SourceActualIncomingNativeCapDescent001 SourceActualIncomingOrdinaryCover001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingFiniteCover001
open SourceActualIncomingMetricRestriction001 SourceActualIncomingMetricDescent001

open Incoming715
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw d.disk n omega) (hn : 0<n)

theorem actual_downstairs_leg_lift
    (cg : Continuous (fun z : TangentBundle (𝓡 4) incomingComplementOpen =>
      incomingDownstairsTensor x d S hn z.proj z.2 z.2))
    (T : Set incomingComplementOpen) (c : ℝ → incomingComplementOpen)
    (reg : ∀ t∈Icc (0:ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 c t)
    (stay : MapsTo c (Icc (0:ℝ) 1) T) (a : incomingComplementOpen)
    (ha : actualIncomingNativeCapProjection n a=c 0) :
    ∃ b, actualIncomingNativeCapProjection n b=c 1 ∧
      ambientPathLength (𝓡 4) (incomingUpstairsTensor x d S hn)
        (actualIncomingNativeCapProjection n ⁻¹' T) a b
        (∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) (incomingDownstairsTensor x d S hn) c t) := by
  have sm := smoothReparam_globalC1 (𝓡 4) c reg
  have h0 : actualIncomingNativeCapProjection n a = smoothReparam c 0 := by
    simpa only [smoothReparam,Function.comp_apply,Real.smoothTransition.zero] using ha
  obtain ⟨L,start,proj,smooth⟩ := actual_global_smooth_lift hn (smoothReparam c) sm a h0
  have ep : (actualIncomingNativeCapProjection n ∘ L) = smoothReparam c := funext proj
  have costs : (∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) (incomingUpstairsTensor x d S hn) L t) =
      ∫ t in (0:ℝ)..1,ambientSpeed (𝓡 4) (incomingDownstairsTensor x d S hn) c t := by
    rw [←smoothReparam_physicalLength_eq (𝓡 4) (incomingDownstairsTensor x d S hn) cg c reg]
    apply intervalIntegral.integral_congr
    intro t _
    have e := actual_cover_speed x d S hn L t (smooth t)
    rw [ep] at e
    exact e.symm
  refine ⟨L 1,?_,?_⟩
  · simpa only [smoothReparam,Function.comp_apply,Real.smoothTransition.one] using proj 1
  · have inside : MapsTo L (Icc (0:ℝ) 1) (actualIncomingNativeCapProjection n ⁻¹' T) := by
      intro t _
      change actualIncomingNativeCapProjection n (L t) ∈ T
      rw [proj]
      exact stay ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩
    have leg := ambientPathLength.leg (I:=𝓡 4) (G:=incomingUpstairsTensor x d S hn) L (fun t _=>smooth t) inside
    rwa [start,costs] at leg

theorem actual_downstairs_joined_lift
    (cg : Continuous (fun z : TangentBundle (𝓡 4) incomingComplementOpen =>
      incomingDownstairsTensor x d S hn z.proj z.2 z.2))
    (T : Set incomingComplementOpen) {b c : incomingComplementOpen} {l : ℝ}
    (path : ambientPathLength (𝓡 4) (incomingDownstairsTensor x d S hn) T b c l)
    (a : incomingComplementOpen) (ha : actualIncomingNativeCapProjection n a=b) :
    ∃ z, actualIncomingNativeCapProjection n z=c ∧
      ambientPathLength (𝓡 4) (incomingUpstairsTensor x d S hn)
        (actualIncomingNativeCapProjection n ⁻¹' T) a z l := by
  induction path generalizing a with
  | leg c reg stay => exact actual_downstairs_leg_lift x d S hn cg T c reg stay a ha
  | join _ _ ih jh =>
    obtain ⟨z,hz,pz⟩ := ih a ha
    obtain ⟨w,hw,pw⟩ := jh z hz
    exact ⟨w,hw,pz.join pw⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming716
