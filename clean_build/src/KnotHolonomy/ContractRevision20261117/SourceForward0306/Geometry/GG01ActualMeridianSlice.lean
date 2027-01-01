import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01OriginalAtlasSignedInput
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingLocal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13
open ASDNormalConventions GG21PositiveNormalDictionary
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNormalOrientation
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalBlock
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hPositive : PositiveNormalConvention S) (p : Completion.Surface d.disk)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
open KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
open KnotHolonomy.Family.KnotTubeMap
open scoped ContDiff Manifold
open GG21PositiveNormalWinding GG19 DifferentialGeometry.Topology
def actualMeridianSlice (side : Bool) (z v : Model 2) := normalProjection ((C).chart.symm (originalEndTube (d:=d.disk) side z v))
theorem actualMeridianSlice_differential (side : Bool) (z : Model 2) (hz : 0<z 1)
    (hp : originalEndTube (d:=d.disk) side z 0 ∈ (C).chart.target) :
    let N := endNormalTransitionInFrame S.completion C (originalEndTube (d:=d.disk)) side z
    HasFDerivAt (actualMeridianSlice x d n S p side z) N 0 ∧ Injective N ∧
    actualMeridianSlice x d n S p side z 0=0 ∧
    ∃ R>0,ContinuousOn (actualMeridianSlice x d n S p side z) (Metric.ball 0 R) := by
  let T := originalEndTubeChartMap S.completion C side z hz
  have sm := originalEndTubeChartMap_contDiffAt S.completion C side z hz hp
  have sh : ContDiffAt ℝ ∞ (fun v : Model 2 => T (z,v)) 0 := sm.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have eq : (fun v : Model 2=>T (z,v))=(fun v=>(C).chart.symm (originalEndTube (d:=d.disk) side z v)) :=
    funext (originalEndTubeChartMap_fiber S.completion C side z hz)
  rw [eq] at sh
  have fd := sh.differentiableAt (by simp)
  have hd := normalProjection.hasFDerivAt.comp 0 fd.hasFDerivAt
  refine ⟨hd,originalEndNormalTransitionInFrame_injective S.completion C side z hz hp,?_,?_⟩
  · apply actualNormalProjection_eq_zero_of_coords
    apply ((C).surface_iff _ ((C).chart.map_target hp)).mp
    rw [(C).chart.right_inv hp]
    refine ⟨surfaceEndPoint (d:=d.disk) side z,?_⟩
    cases side <;> simp only [originalEndTube,surfaceEndPoint,Bool.false_eq_true,ite_false,ite_true,
      tubeMap_zero,Completion.surfaceMap_innerEnd,Completion.surfaceMap_outerEnd]
  · have ss : ContDiffAt ℝ ∞ (actualMeridianSlice x d n S p side z) 0 := normalProjection.contDiff.contDiffAt.comp 0 sh
    obtain ⟨V,ho,hV,hh⟩ := ss.contDiffOn' (m:=1) (by simp) (by simp)
    obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hV)
    exact ⟨R,hR,hh.continuousOn.mono (fun v hv=>⟨by simp,hsub hv⟩)⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualMeridianSlice_differential
