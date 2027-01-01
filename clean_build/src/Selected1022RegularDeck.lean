import Selected1022RegularGerm
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1022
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



open GG02.Reentry1020


theorem selected1022_regular_deck_positive (hn:0<n) (A:GG06Data x d n S hn)
 (gmetric:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (D5:GG05Data x d n S hn gmetric A.beta)
 (i:Fin A.finite.size) (g:ZMod (A.chart i).order) (z:E4)
 (hz:z∈(A.chart i).domain)
 (reg:(A.chart i).projection z∉actualTwoCapDivisor x d S.completion):
 0<(fderiv ℝ ((A.chart i).deck g) z).det:=by
 let C:=A.chart i
 let y:=C.deck g z
 have hy:y∈C.domain:=C.deck_mem g z hz
 have eq:C.projection z=C.projection y:=(C.deck_projection g z hz).symm
 obtain ⟨F,hs,ht,zF,hit⟩:=selected1020_all_pairs x d n S hn A gmetric D5 i i z y hz hy eq
 have cf:ContinuousAt (C.deck g) z:=
  (C.deck_smooth g).continuousOn.continuousAt (C.domain_open.mem_nhds hz)
 have cg:ContinuousAt F.map z:=F.map.continuousOn.continuousAt (F.map.open_source.mem_nhds zF)
 have yr:C.projection y∉actualTwoCapDivisor x d S.completion:=by rw [←eq];exact reg
 have both:∀ᶠu in nhds z,C.deck g u∈C.domain ∧ F.map u∈C.domain ∧
   C.projection (C.deck g u)=C.projection (F.map u):=by
  filter_upwards [C.domain_open.mem_nhds hz,F.map.open_source.mem_nhds zF] with u hu hF
  have tr:=F.target_subset (F.map.map_source hF)
  rw [ht] at tr
  refine ⟨C.deck_mem g u hu,tr,?_⟩
  have pe:=F.projection_eq u hF
  rw [hs,ht] at pe
  exact (C.deck_projection g u hu).trans pe.symm
 have germ:=selected1022_regular_equal_germ x d n S hn A i y hy yr (C.deck g) F.map z cf cg rfl hit both
 rw [germ.fderiv_eq]
 exact F.orientation z zF
#print axioms selected1022_regular_deck_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1022
