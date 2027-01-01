import KnotHolonomy.ContractRevision20261109.SourceCapFilledTubeDiffeomorph

/-! The literal projection of the SAME filled cap is a local smooth
equivalence away from the branch locus. No smoothness of q_n at zero is
asserted. Both source and target retain their actual half-space models. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapPuncturedProjection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCyclicCover SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFilledChartedSpace SourceCapCoverChartReadback SourceCapFilledSmoothManifold
open SourceActualBallSmoothAtlas SourceActualBallSmoothInclusion

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem capFilledCoverChart_maximal (e : CapCyclicComplementCover x d n) :
    letI := capFilledChartedSpace x d n hn
    capFilledCoverChart x d n e ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (CapFilledCarrier x d n) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact IsManifold.subset_maximalAtlas ⟨Sum.inl e,rfl⟩

def capFilledCoverDiffeomorph (e : CapCyclicComplementCover x d n) :
    letI := capFilledChartedSpace x d n hn
    PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4)
      (CapFilledCarrier x d n) (EuclideanHalfSpace 4) ∞ := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact
    { toPartialEquiv := (capFilledCoverChart x d n e).toPartialEquiv
      open_source := (capFilledCoverChart x d n e).open_source
      open_target := (capFilledCoverChart x d n e).open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (capFilledCoverChart_maximal x d n hn e)
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas (capFilledCoverChart_maximal x d n hn e) }

def capBaseCoverDiffeomorph (e : CapCyclicComplementCover x d n) :
    PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ClosedBall4 (EuclideanHalfSpace 4) ∞ :=
  { toPartialEquiv := (capCoverBaseChart x d n e).toPartialEquiv
    open_source := (capCoverBaseChart x d n e).open_source
    open_target := (capCoverBaseChart x d n e).open_target
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (capCoverBaseChart_maximal x d n e)
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas (capCoverBaseChart_maximal x d n e) }

def capProjectionLocalDiffeomorph (e : CapCyclicComplementCover x d n) :
    letI := capFilledChartedSpace x d n hn
    PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (CapFilledCarrier x d n) ClosedBall4 ∞ := by
  letI := capFilledChartedSpace x d n hn
  exact (capFilledCoverDiffeomorph x d n hn e).trans (capBaseCoverDiffeomorph x d n e).symm

theorem capProjectionLocalDiffeomorph_source (e : CapCyclicComplementCover x d n) :
    (capProjectionLocalDiffeomorph x d n hn e).source = (capFilledCoverChart x d n e).source := by
  ext z
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h,capFilledCoverChart_target_subset x d n e
      ((capFilledCoverChart x d n e).map_source h)⟩

theorem capProjectionLocalDiffeomorph_value (e : CapCyclicComplementCover x d n)
    (z : CapFilledCarrier x d n) (hz : z ∈ (capFilledCoverChart x d n e).source) :
    capProjectionLocalDiffeomorph x d n hn e z = capBranchedProjection x d n z := by
  change (capCoverBaseChart x d n e).symm (capFilledCoverChart x d n e z) = _
  rw [capFilledCoverChart_projection_value x d n e z hz]
  exact (capCoverBaseChart x d n e).left_inv
    (capFilledCoverChart_projection_source x d n e z hz)

theorem capBranchedProjection_eventually_local (e : CapCyclicComplementCover x d n)
    (z : CapFilledCarrier x d n) (hz : z ∈ (capFilledCoverChart x d n e).source) :
    capBranchedProjection x d n =ᶠ[𝓝 z] capProjectionLocalDiffeomorph x d n hn e := by
  filter_upwards [(capFilledCoverChart x d n e).open_source.mem_nhds hz] with y hy
  exact (capProjectionLocalDiffeomorph_value x d n hn e y hy).symm

theorem capBranchedProjection_smoothAt_cover (e : CapCyclicComplementCover x d n) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (capBranchedProjection x d n) (capCoverInclusion x d n e) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hz : capCoverInclusion x d n e ∈ (capProjectionLocalDiffeomorph x d n hn e).source := by
    rw [capProjectionLocalDiffeomorph_source]
    exact capFilledCoverChart_mem_source x d n e
  have hs := ((capProjectionLocalDiffeomorph x d n hn e).contMDiffOn_toFun _ hz).contMDiffAt
    ((capProjectionLocalDiffeomorph x d n hn e).open_source.mem_nhds hz)
  exact hs.congr_of_eventuallyEq (capBranchedProjection_eventually_local x d n hn e _
    (capFilledCoverChart_mem_source x d n e))

theorem capBranchedProjection_derivative_bijective_cover (e : CapCyclicComplementCover x d n) :
    letI := capFilledChartedSpace x d n hn
    Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (capBranchedProjection x d n) (capCoverInclusion x d n e)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let f := capProjectionLocalDiffeomorph x d n hn e
  have hd : f.toOpenPartialHomeomorph.MDifferentiable (𝓡∂ 4) (𝓡∂ 4) :=
    ⟨f.contMDiffOn_toFun.mdifferentiableOn (by simp),f.contMDiffOn_invFun.mdifferentiableOn (by simp)⟩
  have hz : capCoverInclusion x d n e ∈ f.source := by
    change capCoverInclusion x d n e ∈ (capProjectionLocalDiffeomorph x d n hn e).source
    rw [capProjectionLocalDiffeomorph_source]
    exact capFilledCoverChart_mem_source x d n e
  rw [(capBranchedProjection_eventually_local x d n hn e _
    (capFilledCoverChart_mem_source x d n e)).mfderiv_eq]
  exact hd.mfderiv_bijective hz

theorem capBranchedProjection_smoothOn_puncture :
    letI := capFilledChartedSpace x d n hn
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (capBranchedProjection x d n)
      (range (capCoverInclusion x d n)) := by
  letI := capFilledChartedSpace x d n hn
  rintro z ⟨e,rfl⟩
  exact (capBranchedProjection_smoothAt_cover x d n hn e).contMDiffWithinAt

theorem capBranchedProjection_ambient_smoothAt_cover (e : CapCyclicComplementCover x d n) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,E4) ∞
      (fun z => (capBranchedProjection x d n z).val) (capCoverInclusion x d n e) := by
  letI := capFilledChartedSpace x d n hn
  exact actualBallSubtype_contMDiff.contMDiffAt.comp _
    (capBranchedProjection_smoothAt_cover x d n hn e)

#print axioms capBranchedProjection_smoothOn_puncture
#print axioms capBranchedProjection_derivative_bijective_cover
end KnotHolonomy.ContractRevision20261109.SourceCapPuncturedProjection
