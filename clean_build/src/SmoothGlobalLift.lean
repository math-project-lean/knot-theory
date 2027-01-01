import IncomingLocalLiftLength
import Reparam710LengthEquality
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
variable {n : ℕ} (hn : 0<n)

include hn in
theorem actual_global_smooth_lift (c : ℝ → incomingComplementOpen)
    (sm : ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) 1 c) (a : incomingComplementOpen)
    (ha : actualIncomingNativeCapProjection n a = c 0) :
    ∃ L : ℝ → incomingComplementOpen, L 0=a ∧
      (∀ t,actualIncomingNativeCapProjection n (L t)=c t) ∧
      ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) 1 L := by
  let f : C(ℝ,incomingComplementOpen) := ⟨c,sm.continuous⟩
  obtain ⟨L,⟨start,proj⟩,_⟩ :=
    (actualIncomingNativeCapProjection_isCoveringMap n hn).existsUnique_continuousMap_lifts f 0 a ha
  refine ⟨L,start,fun t=>congrFun proj t,?_⟩
  intro t
  let e := actualIncomingOrdinaryProjectionChart n hn (L t)
  have hs := actualIncomingOrdinaryProjectionChart_source n hn (L t)
  have ht : c t ∈ e.target := by
    rw [←show actualIncomingNativeCapProjection n (L t)=c t from congrFun proj t,
      ←actualIncomingOrdinaryProjectionChart_apply n hn (L t)]
    exact e.map_source hs
  have reg : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (e.symm ∘ c) t :=
    (((e.contMDiffOn_invFun _ ht).contMDiffAt (e.open_target.mem_nhds ht)).of_le (by simp)).comp t (sm t)
  have eq : (e.symm ∘ c) =ᶠ[𝓝 t] (L : ℝ → incomingComplementOpen) := by
    filter_upwards [L.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hs)] with s h
    change e.symm (c s)=L s
    rw [←show actualIncomingNativeCapProjection n (L s)=c s from congrFun proj s,
      ←actualIncomingOrdinaryProjectionChart_apply n hn (L t)]
    exact e.left_inv h
  exact reg.congr_of_eventuallyEq eq.symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming716
