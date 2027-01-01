import Incoming872ActualCosts
import Incoming873HonestChartImage
import Unit866Equivalence

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open GG13 GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option maxHeartbeats 500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology


open SourceActualCapNativeCoverTransition SourceFiniteFourier
open SourceActualIncomingMetricDeck001


open SourceActualIncomingUnknotCollar001





open SourceActualIncomingBallNative001 SourceOpenCollarGluing


open SourceActualIncomingMetricDeck001

open SourceActualIncomingGlobalMetric001
open SourceOpenInclusionSmooth001
open GC03 GC06

theorem incoming878_coordinate_image_open (center:incomingCapBall) (e:Coord 4≃L[ℝ]E4)
 (O:Set (Coord 4)) (op:IsOpen O) (sub:O⊆(incoming872CoordinateChart center e).source) :
 IsOpen ((incoming872CoordinateChart center e) '' O) := by
 let j:=incoming872CoordinateChart center e
 let f:=openInclusionPartialDiffeomorph 𝓘(ℝ,E4) incomingCapBall center
 have im:j '' O=(fun z:incomingCapBall=>e.symm z.val) ⁻¹' O := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    have mem:e y∈f.target := (sub hy).2
    have inv:=f.right_inv mem
    change (j y).val=e y at inv
    change e.symm (j y).val∈O
    rw [inv,e.symm_apply_apply];exact hy
  · intro hz
    refine ⟨e.symm z.val,hz,?_⟩
    change (incoming863InverseChart center) (e (e.symm z.val))=z
    rw [e.apply_symm_apply]
    exact openInclusionPartialDiffeomorph_inverse 𝓘(ℝ,E4) incomingCapBall center z
 change IsOpen (j '' O)
 rw [im]
 exact op.preimage (e.symm.continuous.comp continuous_subtype_val)

theorem incoming878_coordinate_center (center:incomingCapBall) (e:Coord 4≃L[ℝ]E4) :
 incoming872CoordinateChart center e (e.symm center.val)=center := by
 change (incoming863InverseChart center) (e (e.symm center.val))=center
 rw [e.apply_symm_apply]
 exact openInclusionPartialDiffeomorph_inverse 𝓘(ℝ,E4) incomingCapBall center center
#print axioms incoming878_coordinate_image_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
