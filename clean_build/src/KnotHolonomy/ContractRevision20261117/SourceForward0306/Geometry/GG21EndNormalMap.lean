import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalSmooth
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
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


def originalEndNormalMap (v : Model 2) : Model 2 := normalProjection (originalNormalSliceCoordinates S anchor v)

theorem originalEndNormalMap_zero : originalEndNormalMap S anchor 0=0 := by
  rw [originalEndNormalMap,originalNormalSliceCoordinates_zero]
  exact positiveAxisPoint_normal_zero S anchor

theorem originalEndNormalMap_hasFDerivAt :
    HasFDerivAt (originalEndNormalMap S anchor) (originalNormalDerivativeBlock S anchor) 0 := by
  have hs := (originalNormalSliceCoordinates_smoothAt S anchor).differentiableAt (by simp)
  exact normalProjection.hasFDerivAt.comp 0 hs.hasFDerivAt

theorem originalNormalSliceCoordinates_smoothAt_of_target (v : Model 2)
    (hv : originalEndTube (d := d) true (positiveEndCoordinates anchor) v ∈
      (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.chart.target) :
    ContDiffAt ℝ ∞ (originalNormalSliceCoordinates S anchor) v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hi := (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.smooth_inverse.contMDiffAt
    ((S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.chart.open_target.mem_nhds hv)
  exact contMDiffAt_iff_contDiffAt.mp (hi.comp v (originalPositiveEndTube_smooth S anchor).contMDiffAt)

theorem originalEndNormalMap_smoothAt_of_target (v : Model 2)
    (hv : originalEndTube (d := d) true (positiveEndCoordinates anchor) v ∈
      (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.chart.target) :
    ContDiffAt ℝ ∞ (originalEndNormalMap S anchor) v :=
  normalProjection.contDiff.contDiffAt.comp v (originalNormalSliceCoordinates_smoothAt_of_target S anchor v hv)

theorem originalEndNormalMap_smooth_ball :
    ∃ r : ℝ, 0<r ∧ ContDiffOn ℝ ∞ (originalEndNormalMap S anchor) (Metric.ball 0 r) := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (originalPositiveEndTube_eventually_target S anchor)
  refine ⟨r,hr,?_⟩
  intro v hv
  exact (originalEndNormalMap_smoothAt_of_target S anchor v (hs hv)).contDiffWithinAt

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison.originalEndNormalMap_hasFDerivAt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison.originalEndNormalMap_smooth_ball
