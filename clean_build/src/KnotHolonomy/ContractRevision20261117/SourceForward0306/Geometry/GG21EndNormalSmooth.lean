import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry ASDNormalConventions
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveAxisPoint
open KnotHolonomy.Family.KnotTubeMap
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (anchor : Circle)


theorem originalPositiveEndTube_openEnd_readback (v : Model 2) :
    originalEndTube (d := d) true (positiveEndCoordinates anchor) v =
      Completion.outerOpenEnd d (tubeMap K (anchor,v),(⟨2,by change (0:ℝ)<2; norm_num⟩ : Completion.PositiveTime)) := by
  simp [originalEndTube,positiveEndCoordinates,Completion.outerOpenEnd,
    Completion.positiveTimeToEndTime,Circle.exp_arg]

theorem originalPositiveEndTube_smooth :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff 𝓘(ℝ,Model 2) (𝓡 4) ∞
      (originalEndTube (d := d) true (positiveEndCoordinates anchor)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have h1 : ContMDiff 𝓘(ℝ,Model 2) KnotHolonomy.Family.KnotTubeMap.sourceModel ∞
      (fun v : Model 2 => (anchor,v)) := contMDiff_const.prodMk contMDiff_id
  have h2 := (tubeMap_contMDiff K).comp h1
  have h3 : ContMDiff 𝓘(ℝ,Model 2) Completion.ambientEndModel ∞
      (fun v : Model 2 => (tubeMap K (anchor,v),(⟨2,by change (0:ℝ)<2; norm_num⟩ : Completion.PositiveTime))) :=
    h2.prodMk contMDiff_const
  have h4 := S.completion.outerOpenEnd_immersion.contMDiff.comp h3
  have he : originalEndTube (d := d) true (positiveEndCoordinates anchor) =
      fun v => Completion.outerOpenEnd d (tubeMap K (anchor,v),(⟨2,by change (0:ℝ)<2; norm_num⟩ : Completion.PositiveTime)) := by
    funext v
    exact originalPositiveEndTube_openEnd_readback (d := d) anchor v
  rw [he]
  exact h4

theorem originalNormalSliceCoordinates_smoothAt :
    ContDiffAt ℝ ∞ (originalNormalSliceCoordinates S anchor) 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hi := (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.smooth_inverse.contMDiffAt
    ((S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.chart.open_target.mem_nhds
      (originalPositiveEndTube_zero_target S anchor))
  have h := hi.comp 0 (originalPositiveEndTube_smooth S anchor).contMDiffAt
  exact contMDiffAt_iff_contDiffAt.mp h

theorem originalPositiveEndTube_eventually_target :
    ∀ᶠ v in 𝓝 (0 : Model 2), originalEndTube (d := d) true (positiveEndCoordinates anchor) v ∈
      (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.chart.target := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (originalPositiveEndTube_smooth S anchor).continuous.continuousAt.eventually
    ((S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.chart.open_target.mem_nhds
      (originalPositiveEndTube_zero_target S anchor))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison.originalPositiveEndTube_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison.originalNormalSliceCoordinates_smoothAt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison.originalPositiveEndTube_eventually_target
