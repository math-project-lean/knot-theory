import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNativeCoordinates
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLiftSmooth

set_option synthInstance.maxHeartbeats 1000000
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def coverCoordinateDomain (p : Completion.Surface d) (q : ASDGeometry.Complement S.completion) : Set (Model 4) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart ∩
    coverBaseExtension S p q ⁻¹' (extChartAt (𝓡 4) q).source

theorem coverCoordinateDomain_open (p : Completion.Surface d) (q : ASDGeometry.Complement S.completion) :
    IsOpen (coverCoordinateDomain S p q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hx0 : x ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart := hx.1
  have h0 := (S.atlas.charts p).offAxis_open.mem_nhds hx0
  have h1 := (coverBaseExtension_smoothAt S p q ⟨x,hx0⟩).continuousAt
    ((by simpa only [extChartAt_source] using (chartAt (Model 4) q).open_source : IsOpen (extChartAt (𝓡 4) q).source).mem_nhds hx.2)
  exact inter_mem h0 h1

theorem coverCoordinateDomain_center (p : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :
    z.val ∈ coverCoordinateDomain S p (coverPoint nu (S.atlas.charts p).chart z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  refine ⟨z.property,?_⟩
  change coverBaseExtension S p (coverPoint nu (S.atlas.charts p).chart z) z.val ∈
    (extChartAt (𝓡 4) (coverPoint nu (S.atlas.charts p).chart z)).source
  rw [coverBaseExtension_apply]
  exact mem_extChartAt_source _

theorem coverCoordinates_contDiffOn (p : Completion.Surface d) (q : ASDGeometry.Complement S.completion) :
    ContDiffOn ℝ ∞ (coverCoordinates S p q) (coverCoordinateDomain S p q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro x hx
  have hc : coverPoint nu (S.atlas.charts p).chart ⟨x,hx.1⟩ ∈ (extChartAt (𝓡 4) q).source := by
    rw [← coverBaseExtension_apply S p q ⟨x,hx.1⟩]
    exact hx.2
  exact (coverCoordinates_smoothAt S p q ⟨x,hx.1⟩ hc).contDiffWithinAt

theorem actualCoverCoefficients_contDiffOn_coordinates (hS : S.GeometryConditions)
    (p : Completion.Surface d) (q : ASDGeometry.Complement S.completion) :
    ContDiffOn ℝ ∞ (actualReferenceCoverCoefficients S hS p) (coverCoordinateDomain S p q) := by
  apply (actualReferenceCoverCoefficients_condition S hS p).1.mono
  intro x hx
  exact hx.1.1

theorem actualLocalLift_contDiffOn_coordinates (p : Completion.Surface d)
    (q : ASDGeometry.Complement S.completion) (T : Section S.bundle)
    (hT : SmoothSection S.bundle S.adjoint T) :
    ContDiffOn ℝ ∞ (localLift S.bundle (S.atlas.charts p) T) (coverCoordinateDomain S p q) := by
  exact (actual_localLift_contDiffOn S p T hT).mono (fun _ hx => hx.1)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative.coverCoordinateDomain_open
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative.coverCoordinateDomain_center
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative.coverCoordinates_contDiffOn
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative.actualLocalLift_contDiffOn_coordinates
