import OriginalFrame809OrdinaryReadback
import OriginalFrame809FiniteOrbit
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalFrame809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.RetainedRepair809
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
open SourceActualCapCyclicCover



open SourceActualBallSmoothAtlas SourceActualBallSmoothInclusion SourceCapFilledChartEmbedding
open SourceCapHalfspaceModel SourceInteriorEuclideanCharts SourceCapFilledChartedSpace


open SourceSmoothCollarInclusions SourceActualTwoCapSmooth001




def retained809OrdinaryWeight (q:capAttachmentOriginalPiece x d S.completion):E4→ℝ:=by
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 letI:=S.completion.ambientT2
 exact NativeParameterTopForm.nativeOrientationParameterCoefficient S.completion.ambientOrientation
  (retained949OrdinaryParameter x d n S q)

theorem retained809_ordinary_weight_data (q:capAttachmentOriginalPiece x d S.completion):
 ContinuousOn (retained809OrdinaryWeight x d n S q) (retained949RegularChart x d n S q).domain ∧
 ∀z∈(retained949RegularChart x d n S q).domain,retained809OrdinaryWeight x d n S q z≠0:=by
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 letI:=S.completion.ambientT2
 have data:=retained949_ordinary_density_data x d n S q
 have sub:(retained949RegularChart x d n S q).domain⊆(retained949OrdinaryParameter x d n S q).source:=by
  intro z hz
  exact (retained949_ordinary_parameter_readback x d n S q z hz).1
 exact ⟨data.1.continuousOn.mono sub,fun z hz=>data.2 z (sub hz)⟩
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983

theorem retained809_ordinary_positive_base (q:capAttachmentOriginalPiece x d S.completion)
 (v:E4) (hv:v∈(retained949RegularChart x d n S q).domain):
 let C:=retained949RegularChart x d n S q
 let w:=retained809OrdinaryWeight x d n S q
 ∃V:TopologicalSpace.Opens (ActualTwoCapAttachment x d S.completion),C.projection v∈V ∧
 ∀z∈C.domain,C.projection z∈V→0<axis953Sign (w v)*w z:=by
 intro C w
 have data:=retained809_ordinary_weight_data x d n S q
 let W:Set E4:=C.domain ∩ (fun z=>axis953Sign (w v)*w z) ⁻¹' Ioi 0
 have cont:ContinuousOn (fun z=>axis953Sign (w v)*w z) C.domain:=continuousOn_const.mul data.1
 have op:IsOpen W:=cont.isOpen_inter_preimage C.domain_open isOpen_Ioi
 have vm:v∈W:=⟨hv,axis953_sign_at_center (data.2 v hv)⟩
 have fix:∀g,C.deck g v=v:=fun _=>rfl
 obtain ⟨V,oV,hit,safe⟩:=native972_shrink_around_orbit C v hv W op (fun g=>by rw [fix g];exact vm)
 exact ⟨⟨V,oV⟩,hit,fun z hz hp=>(safe z hz hp).2⟩
#print axioms retained809_ordinary_positive_base
#print axioms retained809_ordinary_weight_data
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalFrame809
