import KnotHolonomy.ContractRevision20261109.SourceCapMetricPuncturedCompatibility

/-! Density is proved in the SAME filled topology from the actual normal
disk and actual full-chart map. It includes the cap boundary and does not
differentiate the radius-preserving branched projection at normal zero. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapPuncturedDensity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapNativeTubeDiffeomorph
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capSmoothNormalDisk_puncture_dense :
    Dense {v : capSmoothNormalDisk x d | v.val ≠ 0} := by
  have h : Dense ({(0 : E2)}ᶜ) := dense_compl_singleton 0
  exact h.preimage (capSmoothNormalDisk x d).isOpen.isOpenMap_subtype_val

theorem capCoverInclusion_dense (n : ℕ) : Dense (range (capCoverInclusion x d n)) := by
  intro z
  cases z with
  | inl a => exact subset_closure ⟨a,rfl⟩
  | inr p =>
      let f : capSmoothNormalDisk x d → CapFilledCarrier x d n :=
        fun v => capFullChartMap x d n p (capContractibleChartPoint x d p,v)
      have hf : Continuous f := (capFullChartMap_continuous x d n p).comp
        (continuous_const.prodMk continuous_id)
      have hsub : {v : capSmoothNormalDisk x d | v.val ≠ 0} ⊆
          f ⁻¹' closure (range (capCoverInclusion x d n)) := by
        intro v hv
        apply subset_closure
        change f v ∈ range (capCoverInclusion x d n)
        dsimp [f,capFullChartMap]
        rw [dif_neg hv]
        exact mem_range_self _
      have hall := closure_minimal hsub (isClosed_closure.preimage hf)
      have hz := hall ((capSmoothNormalDisk_puncture_dense x d)
        ⟨0,mem_ball_self (capLocalNativeRadius_pos x d)⟩)
      simpa only [mem_preimage,f,capFullChartMap_axis,capBranchInclusion,capContractibleChartPoint] using hz

theorem capCoverInclusion_dense_in_open (n : ℕ)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n)) :
    Dense {z : U | z.val ∈ range (capCoverInclusion x d n)} :=
  (capCoverInclusion_dense x d n).preimage U.isOpen.isOpenMap_subtype_val

theorem capCoverInclusion_dense_tangent_open (n : ℕ) (hn : 0 < n)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    Dense {z : TangentBundle (𝓡∂ 4) U |
      z.proj.val ∈ range (capCoverInclusion x d n)} := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact (capCoverInclusion_dense_in_open x d n U).preimage
    (FiberBundle.isOpenMap_proj _ _)

#print axioms capCoverInclusion_dense
#print axioms capCoverInclusion_dense_tangent_open
end KnotHolonomy.ContractRevision20261109.SourceCapPuncturedDensity
