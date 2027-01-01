import Incoming809Topology
import Incoming863ChartGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry Geometry.GG02 Geometry.GG01 Geometry.GG13 Geometry.GG25Canonical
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
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001


open GG01 GG25Canonical GG13 GG13CoverNative ASDNormalConventions

open GC03
open Geometry.GP01 KnotHolonomy.Geometry Completion
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013 ASDGeometry
open Geometry.GG17 Geometry.GG13CoverNative Geometry.GG20 Geometry.GG24
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open SourceActualCapInteriorModel SourceActualCapInteriorMembership
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
open KnotHolonomy.FullContracts20261013.ASDAdjoint


open SourceActualIncomingMetricDeck001 SourceActualIncomingBallCover001

def incoming949Projection (center:incomingCapBall) : E4→ActualTwoCapAttachment x d S.completion :=
 fun z=>Geometry.GP942.Rescue809.incomingInclusion x d S.completion
   (incomingNativeBallMap n (incoming863InverseChart center z))

theorem incoming949_chart_exact (center:incomingCapBall) :
 let j:=incoming863InverseChart center
 j.source=(incomingCapBall:Set E4) ∧ j.target=univ ∧
 (∀z∈j.source,(j z).val=z) := by
 intro j
 obtain ⟨src,tgt,_⟩:=incoming863_chart_geometry center
 refine ⟨src,tgt,?_⟩
 intro z hz
 change j.symm (j z)=z
 exact j.left_inv hz

theorem incoming949_projection_continuous (center:incomingCapBall) :
 ContinuousOn (incoming949Projection x d n S center) (incoming863InverseChart center).source := by
 exact ((Geometry.GP942.Rescue809.incomingInclusion_open x d S.completion).continuous.comp
   (incomingNativeBallMap n).continuous).continuousOn.comp
   (incoming863InverseChart center).continuousOn (fun _ _=>Set.mem_univ _)

theorem incoming949_projection_open (hn:0<n) (center:incomingCapBall)
 (U:Set E4) (ho:IsOpen U) (hs:U⊆(incoming863InverseChart center).source) :
 IsOpen (incoming949Projection x d n S center '' U) := by
 have h:= (Geometry.GP942.Rescue809.incomingInclusion_open x d S.completion).isOpenMap _
   (actualIncomingBall_openMap n hn _ ((incoming863InverseChart center).isOpen_image_of_subset_source ho hs))
 change @IsOpen _ (Geometry.GP942.Rescue809.quotientTopology x d S.completion)
   ((fun z=>Geometry.GP942.Rescue809.incomingInclusion x d S.completion (incomingNativeBallMap n (incoming863InverseChart center z))) '' U)
 simpa only [Set.image_image,Function.comp_def] using h

theorem incoming949_projection_integer_fibres (hn:0<n) (center:incomingCapBall) (u v:E4) :
 incoming949Projection x d n S center u=incoming949Projection x d n S center v ↔
 ∃k:ℤ,incoming863InverseChart center u=incomingMetricDeck n k (incoming863InverseChart center v) := by
 change Geometry.GP942.Rescue809.incomingInclusion x d S.completion _ =
   Geometry.GP942.Rescue809.incomingInclusion x d S.completion _ ↔ _
 rw [(Geometry.GP942.Rescue809.incomingInclusion_open x d S.completion).injective.eq_iff]
 exact actualIncomingBallProjection_fibre_int n hn _ _

theorem incoming949_projection_range (hn:0<n) (center:incomingCapBall) :
 incoming949Projection x d n S center '' (incoming863InverseChart center).source =
 range (Geometry.GP942.Rescue809.incomingInclusion x d S.completion) := by
 let j:=incoming863InverseChart center
 apply Set.Subset.antisymm
 · rintro _ ⟨z,_hz,rfl⟩
   exact ⟨_,rfl⟩
 · rintro _ ⟨q,rfl⟩
   obtain ⟨v,hv⟩:=incomingNativeBallMap_surjective n hn q
   have mem:v∈j.target:=by rw [(incoming863_chart_geometry center).2.1];trivial
   refine ⟨j.symm v,j.map_target mem,?_⟩
   change Geometry.GP942.Rescue809.incomingInclusion x d S.completion (incomingNativeBallMap n (j (j.symm v)))=_
   rw [j.right_inv mem,hv]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
