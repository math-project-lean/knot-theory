import GP031061GenuineBranchPatch
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceUnknotNormalCoordinates
open Geometry.GG01.IncomingSign
open KnotHolonomy.Dots.Development.FlatCorrespondence
local notation "J" => SurfaceAngleTimeModel
local notation "RP" => 𝓘(ℝ,ℝ×ℝ)


local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2


open KnotHolonomy.Geometry.SurfaceLocalGeometry

open Filter Topology
open scoped Topology
set_option quotPrecheck false
local notation "S" => (sourceCapSurface x).core.carrier
local notation "SC" => OpenPartialHomeomorph S HalfPlane




theorem planeFrameDet (w : SigmaFrame) :
    LinearMap.det (writtenTimeAngleFrame (w 0) (w 1)).toLinearMap = cartesianArea (fun i => planeXY (w i)) := by
  rw [det_eq_coordinate_formula,cartesianArea_value]
  simp [writtenTimeAngleFrame,PiLp.proj_apply,normalVector_apply_zero,normalVector_apply_one,tangentVector_apply_zero,tangentVector_apply_one,planeXY]
theorem pushWrittenFrame (L : Plane →L[ℝ] Plane) (w : SigmaFrame) :
    writtenTimeAngleFrame (L (w 0)) (L (w 1)) = L.comp (writtenTimeAngleFrame (w 0) (w 1)) := by
  ext1 v
  simp [writtenTimeAngleFrame]
theorem capNativeChart_factor (e : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (z : outgoingParameterOpen x d) (hz : z.val ∈ e.source) :
    mfderiv boundaryModel I2 (capNativeChart x d e) z =
      (seifertChartCol x e z.val).comp (mfderiv boundaryModel boundaryModel (Subtype.val : outgoingParameterOpen x d → S) z) := by
  exact mfderiv_comp z ((OpenPartialHomeomorph.contMDiffAt_extend ((sourceCapSurface x).core.orientation.smooth he) hz).mdifferentiableAt (by simp)) ((contMDiff_subtype_val (n:=∞) z).mdifferentiableAt (by simp))
theorem capNativeArea_change (e f : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (hf : f ∈ (sourceCapSurface x).core.orientation.charts) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ e.source ∩ f.source) (w : SigmaFrame) :
    ∃ k > (0:ℝ), capNativeArea x d f z w = k * capNativeArea x d e z w := by
  let T := transitionDerivative e f ((e.extend boundaryModel) z.val)
  obtain ⟨pos,hh⟩ := trueChartChain x e f he hf z.val hz
  let E : SigmaFrame := fun i => mfderiv boundaryModel I2 (capNativeChart x d e) z (w i)
  let F : SigmaFrame := fun i => mfderiv boundaryModel I2 (capNativeChart x d f) z (w i)
  have hf' (i) : F i = T (E i) := by
    dsimp only [E,F]; rw [capNativeChart_factor x d e he z hz.1,capNativeChart_factor x d f hf z hz.2]; exact hh _
  refine ⟨LinearMap.det T.toLinearMap,pos,?_⟩
  change cartesianArea (fun i => planeXY (F i)) = _ * cartesianArea (fun i => planeXY (E i))
  rw [←planeFrameDet F,←planeFrameDet E,hf' 0,hf' 1,pushWrittenFrame T E]
  exact LinearMap.det_comp _ _
theorem correctedOutRay_chart (r : ℝ) (e : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (z : outgoingParameterOpen x d) (hz : z.val ∈ e.source) (w : SigmaFrame) :
    correctedOutRay x d r z w ↔ 0 < r * capNativeArea x d e z w := by
  refine ⟨?_,fun h => ⟨e,he,hz,h⟩⟩
  rintro ⟨f,hf,hs,hp⟩
  obtain ⟨k,hk,eq⟩ := capNativeArea_change x d f e hf he z ⟨hs,hz⟩ w
  rw [eq,mul_left_comm]; exact mul_pos hk hp
#print axioms correctedOutRay_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061
