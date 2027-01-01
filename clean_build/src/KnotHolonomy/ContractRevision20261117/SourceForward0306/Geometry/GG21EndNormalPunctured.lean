import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalSmooth
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18OverlapMaps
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


include S in
theorem originalPositiveEndTube_not_surface (v : Model 2)
    (hv : (anchor,v) ∈ KnotHolonomy.Family.KnotTubularNeighborhood.tubeDomainOpen K)
    (hn : v ≠ 0) :
    originalEndTube (d := d) true (positiveEndCoordinates anchor) v ∉
      Set.range (Completion.surfaceMap d) := by
  rw [originalPositiveEndTube_openEnd_readback]
  intro hs
  have hh : (tubeMap K (anchor,v),(⟨2,by change (0:ℝ)<2; norm_num⟩ : Completion.PositiveTime)) ∈
      Completion.outerOpenEnd d ⁻¹' Set.range (Completion.surfaceMap d) := hs
  rw [S.completion.outerOpenEnd_surface_preimage] at hh
  exact KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.tubePoint_not_knot K (anchor,v) hv hn hh

theorem originalNormalSliceCoordinates_nonzero (v : Model 2)
    (hv : (anchor,v) ∈ KnotHolonomy.Family.KnotTubularNeighborhood.tubeDomainOpen K)
    (hn : v ≠ 0)
    (ht : originalEndTube (d := d) true (positiveEndCoordinates anchor) v ∈
      (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart.chart.target) :
    normalProjection (originalNormalSliceCoordinates S anchor v) ≠ 0 := by
  let C := (S.atlas.charts (positiveAxisSurface (d := d) anchor)).chart
  have hx := C.chart.map_target ht
  intro hz
  have h2 : originalNormalSliceCoordinates S anchor v 2 = 0 := by
    have hh := congrArg (fun w : Model 2 => w 0) hz
    simpa [normalProjection, EuclideanSpace.inner_single_left,EuclideanSpace.basisFun_apply] using hh
  have h3 : originalNormalSliceCoordinates S anchor v 3 = 0 := by
    have hh := congrArg (fun w : Model 2 => w 1) hz
    simpa [normalProjection, EuclideanSpace.inner_single_left,EuclideanSpace.basisFun_apply] using hh
  have hs := (C.surface_iff _ hx).mpr ⟨h2,h3⟩
  rw [C.chart.right_inv ht] at hs
  exact originalPositiveEndTube_not_surface S anchor v hv hn hs

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison.originalNormalSliceCoordinates_nonzero
