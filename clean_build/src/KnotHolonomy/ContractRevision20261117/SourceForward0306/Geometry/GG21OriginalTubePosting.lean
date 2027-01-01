import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OutgoingEndDomain
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingProduct
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartPosting
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalPunctured
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalMap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartCoordinates
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OriginalTubeInChart
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingOriginalRadius
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OriginalTubePosting
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply NativeEndParameterGeometry
open GG13 GG14 GG17 GG21PositiveAxisPoint GG21OutgoingEndDomain GG21PositiveNormalWinding

open GG21FullChartDomain GG21FullChartPosting GG21EndNormalComparison
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

open GG21FullChartCoordinates
open GG21OriginalTubeInChart GG20
open KnotHolonomy.Family KnotTubularNeighborhood KnotTubeMap KnotBoundaryTorus
open DifferentialGeometry.Topology GG19
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (anchor : Circle)

theorem endBoundary_actualProduct (a0 : physicalEndOpen S.completion true)
    (p : ActualPuncturedEndSource (K:=K) true) :
    endBoundary S.completion true a0 (physicalEndFromProduct S.completion true p).val=p.1 := by
  have h := congrArg Prod.fst (physicalEndToFrom S.completion true p)
  simpa only [physicalEndToProduct,endBoundary,Function.comp_apply,physicalEndRetraction,
    dif_pos (physicalEndFromProduct S.completion true p).property] using h

variable (r : ℝ) (hr : 0<r) (hsmall : r<tubeSliceRadius S anchor)

theorem originalTubeInProduct_endBoundary (a0 : physicalEndOpen S.completion true) (c : Circle) :
    boundaryPosting S anchor a0 (originalTubeInProduct S anchor r hr hsmall c) =
      originalRadiusMeridian K anchor r hr (hsmall.trans (tubeSliceRadius_lt S anchor)) c := by
  let p : ActualPuncturedEndSource (K:=K) true :=
    (originalRadiusMeridian K anchor r hr (hsmall.trans (tubeSliceRadius_lt S anchor)) c,
      ⟨2,by change (0:ℝ)<2; norm_num⟩)
  have he : physicalPosting S anchor (originalTubeInProduct S anchor r hr hsmall c) =
      (physicalEndFromProduct S.completion true p).val := by
    apply Subtype.ext
    rw [originalTubeInProduct_physical_readback,originalPositiveEndTube_openEnd_readback]
    change Completion.outerOpenEnd d (tubeMap K (anchor,nativeCircleVector r c),_) =
      Completion.outerOpenEnd d ((originalRadiusMeridian K anchor r hr _ c).val,_)
    rw [originalRadiusMeridian_readback]
    rfl
  change endBoundary S.completion true a0 (physicalPosting S anchor (originalTubeInProduct S anchor r hr hsmall c))=_
  rw [he]
  exact endBoundary_actualProduct S a0 p

theorem originalTubeInProduct_exterior_class (a0 : physicalEndOpen S.completion true) :
    integralSingularHomologyMap 1 ((boundaryPosting S anchor a0).comp
      (originalTubeInProduct S anchor r hr hsmall)) positiveCircleClass =
      originalExteriorPositiveMeridianClass K anchor := by
  have he : (boundaryPosting S anchor a0).comp (originalTubeInProduct S anchor r hr hsmall) =
      originalRadiusMeridian K anchor r hr (hsmall.trans (tubeSliceRadius_lt S anchor)) := by
    apply ContinuousMap.ext
    intro c
    exact originalTubeInProduct_endBoundary S anchor r hr hsmall a0 c
  rw [he]
  exact originalRadiusMeridian_homology_positive K anchor r hr (hsmall.trans (tubeSliceRadius_lt S anchor))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OriginalTubePosting
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OriginalTubePosting.endBoundary_actualProduct
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OriginalTubePosting.originalTubeInProduct_exterior_class
