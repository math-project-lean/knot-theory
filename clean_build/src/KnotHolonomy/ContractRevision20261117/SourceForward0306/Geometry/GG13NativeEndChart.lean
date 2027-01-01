import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndReferenceAction
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixCurvature
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeEndChart
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020
open NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- The genuine ambient native chart, restricted only to the physical end
where the original end law holds. This is not a new chart or base map. -/
def nativeEndChartDomain (side : Bool) (q : ASDGeometry.Complement S.completion) :
    Set (Model 4) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (extChartAt (𝓡 4) q).target ∩
    (extChartAt (𝓡 4) q).symm ⁻¹' (physicalEndOpen S.completion side : Set _)

def nativeEndChartBoundary (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) : Model 4 →
      KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact endBoundary S.completion side anchor ∘ (extChartAt (𝓡 4) q).symm

theorem nativeEndChartDomain_open (side : Bool)
    (q : ASDGeometry.Complement S.completion) : IsOpen (nativeEndChartDomain S side q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hi := (contMDiffOn_extChartAt_symm (n := ∞) q z hz.1).continuousWithinAt.continuousAt
    ((isOpen_extChartAt_target q).mem_nhds hz.1)
  exact inter_mem ((isOpen_extChartAt_target q).mem_nhds hz.1)
    (hi.preimage_mem_nhds ((physicalEndOpen S.completion side).isOpen.mem_nhds hz.2))

theorem nativeEndChartBoundary_smooth (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffOn (𝓡 4) (𝓡 3) ∞ (nativeEndChartBoundary S side anchor q)
      (nativeEndChartDomain S side q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro z hz
  have hi := (contMDiffOn_extChartAt_symm (n := ∞) q z hz.1).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz.1)
  have hg := endBoundary_contMDiffAt S.completion side anchor
    ((extChartAt (𝓡 4) q).symm z) hz.2
  exact (hg.comp z hi).contMDiffWithinAt

theorem original_native_end_matrix_curvature_zero
    (hAb : EndpointIndexContracts.AbelianBoundary S) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ z ∈ nativeEndChartDomain S side q, ∀ v w : Model 4,
      matrixFormCurvature (coordinatePullback (𝓡 3) (S.boundary side).val
        (nativeEndChartBoundary S side anchor q)) z v w = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro z hz v w
  exact original_boundary_pullback_flat S hAb side (nativeEndChartBoundary S side anchor q)
    (nativeEndChartDomain S side q) (nativeEndChartDomain_open S side q)
    (nativeEndChartBoundary_smooth S side anchor q) z hz v w

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeEndChart
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeEndChart.nativeEndChartDomain_open
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeEndChart.nativeEndChartBoundary_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13NativeEndChart.original_native_end_matrix_curvature_zero
