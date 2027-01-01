import OutgoingGlobalTopologicalLift
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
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


theorem original775_given_cap_curve_C1
    (L : ℝ → CapFilledCarrier x d n) (t : ℝ)
    (mem : L t∈range (capCoverInclusion x d n)) (ct : ContinuousAt L t) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 (capBranchedProjection x d n ∘ L) t →
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 L t := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro sm
  obtain ⟨q,hq⟩ := mem
  let e := capProjectionLocalDiffeomorph x d n hn q
  have hs : L t ∈ e.source := by
    rw [capProjectionLocalDiffeomorph_source,←hq]
    exact capFilledCoverChart_mem_source x d n q
  have value (s : ℝ) (h : L s ∈ e.source) : e (L s) = (capBranchedProjection x d n (L s)) := by
    have hc : L s ∈ (capFilledCoverChart x d n q).source := by
      rwa [capProjectionLocalDiffeomorph_source] at h
    exact (capProjectionLocalDiffeomorph_value x d n hn q (L s) hc).trans rfl
  have ht : (capBranchedProjection x d n (L t)) ∈ e.target := (value t hs) ▸ e.map_source hs
  have reg : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 (e.symm ∘ (capBranchedProjection x d n ∘ L)) t :=
    (((e.contMDiffOn_invFun _ ht).contMDiffAt (e.open_target.mem_nhds ht)).of_le (by simp)).comp t sm
  have eq : (e.symm ∘ (capBranchedProjection x d n ∘ L)) =ᶠ[𝓝 t] L := by
    filter_upwards [ct.preimage_mem_nhds (e.open_source.mem_nhds hs)] with s h
    change e.symm ((capBranchedProjection x d n (L s)))=L s
    rw [←value s h]
    exact e.left_inv h
  exact reg.congr_of_eventuallyEq eq.symm
#print axioms original775_given_cap_curve_C1
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing717
