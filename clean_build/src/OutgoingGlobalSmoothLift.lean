import OutgoingGlobalTopologicalLift
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing717
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFullDiskTransition
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapPuncturedProjection
open SourceActualCapEvenlyCovered
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)


theorem original_outgoing_global_smooth_lift
    (c : ℝ → ClosedBall4) (stay : ∀ t,c t ∈ capPuncturedBallOpen x d)
    (a : CapFilledCarrier x d n) (ha : capBranchedProjection x d n a=c 0) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 c →
    ∃ L : ℝ → CapFilledCarrier x d n, L 0=a ∧
      (∀ t,capBranchedProjection x d n (L t)=c t) ∧
      ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 L := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro sm
  obtain ⟨L,start,proj⟩ := original_outgoing_global_continuous_lift x d n hn ⟨c,sm.continuous⟩ stay a ha
  refine ⟨L,start,proj,?_⟩
  intro t
  have mem : L t ∈ range (capCoverInclusion x d n) := by
    rw [capCoverInclusion_range_eq_projection_complement]
    change capBranchedProjection x d n (L t) ∈ capPuncturedBallOpen x d
    rw [proj]; exact stay t
  obtain ⟨q,hq⟩ := mem
  let e := capProjectionLocalDiffeomorph x d n hn q
  have hs : L t ∈ e.source := by
    rw [capProjectionLocalDiffeomorph_source,←hq]
    exact capFilledCoverChart_mem_source x d n q
  have value (s : ℝ) (h : L s ∈ e.source) : e (L s) = c s := by
    have hc : L s ∈ (capFilledCoverChart x d n q).source := by
      rwa [capProjectionLocalDiffeomorph_source] at h
    exact (capProjectionLocalDiffeomorph_value x d n hn q (L s) hc).trans (proj s)
  have ht : c t ∈ e.target := (value t hs) ▸ e.map_source hs
  have reg : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 (e.symm ∘ c) t :=
    (((e.contMDiffOn_invFun _ ht).contMDiffAt (e.open_target.mem_nhds ht)).of_le (by simp)).comp t (sm t)
  have eq : (e.symm ∘ c) =ᶠ[𝓝 t] (L : ℝ → CapFilledCarrier x d n) := by
    filter_upwards [L.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hs)] with s h
    change e.symm (c s)=L s
    rw [←value s h]
    exact e.left_inv h
  exact reg.congr_of_eventuallyEq eq.symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing717
