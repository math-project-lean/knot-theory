import Retained809OriginalXregPiece
import Retained809NormalLocalDiffeo
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.RetainedRepair809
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
open GG06.Rescue809 GG25Canonical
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


theorem retained949_singular_regular_Xreg (hn:0<n) (p:Completion.Surface d.disk)
 (z:E4) (hz:z∈retained949Domain x d n S p)
 (reg:retained949Map x d n S p ⟨z,hz⟩∉actualTwoCapDivisor x d S.completion) :
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 ∃P:PartialDiffeomorph (𝓡 4) (𝓡 4) E4 (ActualTwoCapComplement x d S.completion) ∞,
 z∈P.source ∧ ∀t∈P.source,∀hd:t∈retained949Domain x d n S p,
   (P t).val=retained949Map x d n S p ⟨t,hd⟩ := by
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 let C:=(S.atlas.charts p).chart
 let F:=uniformizingMap S.completion n C
 have off:normalProjection z≠0 := by
  intro h
  apply reg
  exact (retained809_original_axis x d n S p ⟨z,hz⟩).mpr ((GG13.normalProjection_eq_zero_iff z).mp h)
 obtain ⟨N,nz,nval,noff⟩:=retained949_normal_local_diffeo n hn z off
 let D:PartialDiffeomorph (𝓡 4) (𝓡 4) E4 (Completion.Ambient d.disk) ∞ :=
  { C.chart with contMDiffOn_toFun:=C.smooth
                 contMDiffOn_invFun:=C.smooth_inverse }
 let A:=N.trans D
 have az:z∈A.source:=by
  refine ⟨nz,?_⟩
  change N z∈C.chart.source
  rw [nval z nz]
  exact hz.1
 have aval (t:E4) (ht:t∈A.source):A t=F t := by
  change C.chart (N t)=C.chart (normalUniformizingCoordinates n t)
  rw [nval t ht.1]
 let r:capAttachmentOriginalPiece x d S.completion:=⟨F z,hz.2⟩
 have pr:retained949Map x d n S p ⟨z,hz⟩=
   rightInclusion (actualTwoCapOverlap x d S.completion) r:=rfl
 have rr:r∈originalComplementOpen x d S.completion := by
  change r.val∉range (Completion.surfaceMap d.disk)
  exact (not_congr (actualTwoCapDivisor_original_readback x d S.completion r)).mp (pr ▸ reg)
 let q:originalComplementOpen x d S.completion:=⟨r,rr⟩
 obtain ⟨B,bq,bval⟩:=retained949_original_Xreg_piece x d n S q
 have ab:A z∈B.source:=by
  rw [aval z az]
  exact bq
 refine ⟨A.trans B,⟨az,ab⟩,?_⟩
 intro t ht hd
 obtain ⟨c,hc,he⟩:=bval (A t) ht.2
 let rt:capAttachmentOriginalPiece x d S.completion:=⟨F t,hd.2⟩
 have eq:c=rt:=Subtype.ext (hc.trans (aval t ht.1))
 have ep:retained949Map x d n S p ⟨t,hd⟩=
   rightInclusion (actualTwoCapOverlap x d S.completion) rt:=rfl
 exact he.trans ((congrArg _ eq).trans ep.symm)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.RetainedRepair809
