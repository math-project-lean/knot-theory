import Triple1021DenseRestrictionV2
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1021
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




open GG02.OriginalFrame809 GG06.Reentry981 GG02.Reentry983
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry998
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07SelectedDirect822
open GG02.NormalizedFamily809
open GG02.OriginalWeight809 GG02.Outgoing809

open GG02.Reentry1001 GG02.Reentry1003 GG02.Reentry1004 GG02.Reentry1005
open GG02.Reentry1009 GG02.Reentry1010 GG02.Reentry1012 GG02.Reentry1013
open GG02.Reentry1015 GG02.Reentry1016 GG02.Reentry1018 GG02.Reentry1019



open KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry1021

theorem selected1021_literal_extension (hn:0<n) (A:GG06Data x d n S hn)
 (i:Fin A.finite.size) (U:Set E4) (op:IsOpen U) (sub:U⊆(A.chart i).domain)
 (f g:E4→E4) (cf:ContinuousOn f U) (cg:ContinuousOn g U)
 (literal:∀z∈U,(A.chart i).projection z∉actualTwoCapDivisor x d S.completion→f z=g z):
 EqOn f g U:=by
 let V:Set (A.chart i).domain:=Subtype.val ⁻¹' U
 have oV:IsOpen V:=op.preimage continuous_subtype_val
 have ff:ContinuousOn (fun z:(A.chart i).domain=>f z.val) V:=
  cf.comp continuous_subtype_val.continuousOn (fun _ hz=>hz)
 have gg:ContinuousOn (fun z:(A.chart i).domain=>g z.val) V:=
  cg.comp continuous_subtype_val.continuousOn (fun _ hz=>hz)
 have eq:=literal1021_dense_restriction (A.regular_dense i) oV ff gg
   (fun z hz hr=>literal z.val hz hr)
 intro z hz
 exact eq (show (⟨z,sub hz⟩:(A.chart i).domain)∈V from hz)

/-- A genuine third branch agrees with the composed two arrows on the full common
open restriction once its literal punctured branch choice agrees there. No equality
between independently selected singular lifts is asserted. -/
theorem selected1021_full_triple (hn:0<n) (A:GG06Data x d n S hn)
 (F G H:Native950Arrow (fun k=>(A.chart k).domain) (fun k=>(A.chart k).projection))
 (fg:F.targetChart=G.sourceChart) (_fh:F.sourceChart=H.sourceChart)
 (U:Set E4) (op:IsOpen U)
 (sf:U⊆F.map.source) (sg:∀z∈U,F.map z∈G.map.source) (sh:U⊆H.map.source)
 (literal:∀z∈U,(A.chart F.sourceChart).projection z∉actualTwoCapDivisor x d S.completion→
   G.map (F.map z)=H.map z):
 EqOn (fun z=>G.map (F.map z)) H.map U ∧
 ContDiffOn ℝ ∞ (fun z=>G.map (F.map z)) U ∧ ContDiffOn ℝ ∞ H.map U ∧
 (∀z∈U,0<(fderiv ℝ (fun z=>G.map (F.map z)) z).det) ∧
 (∀z∈U,0<(fderiv ℝ H.map z).det):=by
 have smooth:ContDiffOn ℝ ∞ (fun z=>G.map (F.map z)) U:=
  G.smooth.comp (F.smooth.mono sf) sg
 have comp_src:U⊆(F.compose G fg).map.source:=fun z hz=>⟨sf hz,sg z hz⟩
 refine ⟨?_,smooth,H.smooth.mono sh,?_,fun z hz=>H.orientation z (sh hz)⟩
 · exact selected1021_literal_extension x d n S hn A F.sourceChart U op
     (fun z hz=>F.source_subset (sf hz)) _ _ smooth.continuousOn
     (H.smooth.mono sh).continuousOn literal
 · intro z hz
   exact (F.compose G fg).orientation z (comp_src hz)
#print axioms selected1021_literal_extension
#print axioms selected1021_full_triple
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1021
