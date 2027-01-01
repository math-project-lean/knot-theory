import Selected1020Caps
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1020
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



theorem selected1020_all_pairs (hn:0<n) (A:GG06Data x d n S hn)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (D5:GG05Data x d n S hn g A.beta)
 (i j:Fin A.finite.size) (z w:E4)
 (hz:z∈(A.chart i).domain) (hw:w∈(A.chart j).domain)
 (same:(A.chart i).projection z=(A.chart j).projection w):
 Selected1020Pair x d n S hn A i j z w:=by
 rcases hi:A.finite.index i with q|c|⟨p,a⟩|⟨r,b⟩ <;>
  rcases hj:A.finite.index j with q'|c'|⟨p',a'⟩|⟨r',b'⟩
 · exact selected1005_outgoing_arrow x d n S hn A i j q q' hi hj z w hz hw same
 · exact (selected1020_caps_ne x d n S hn A i j q c' hi hj z w hz hw same).elim
 · apply selected1020_pair_symm x d n S hn A j i w z
   by_cases axis:(A.chart j).projection w∈actualTwoCapDivisor x d S.completion
   · exact selected1009_outgoing_axis_arrow x d n S hn A g D5 j i p' a' q hj hi w z hw hz same.symm axis
   · exact selected1015_outgoing_regular_arrow x d n S hn A j i p' a' q hj hi w z hw hz same.symm axis
 · exact selected1020_pair_symm x d n S hn A j i w z
     (selected1018_ordinary_outgoing_arrow x d n S hn A j i r' b' q hj hi w z hw hz same.symm)
 · exact (selected1020_caps_ne x d n S hn A j i q' c hj hi w z hw hz same.symm).elim
 · exact selected1010_incoming_all_arrow x d n S hn A i j c c' hi hj z w hz hw same
 · apply selected1020_pair_symm x d n S hn A j i w z
   by_cases axis:(A.chart j).projection w∈actualTwoCapDivisor x d S.completion
   · exact selected1001_incoming_axis_arrow x d n S hn A g D5 j i p' a' c hj hi w z hw hz same.symm axis
   · exact selected1016_incoming_regular_arrow x d n S hn A j i p' a' c hj hi w z hw hz same.symm axis
 · exact selected1020_pair_symm x d n S hn A j i w z
     (selected1019_ordinary_incoming_arrow x d n S hn A j i r' b' c hj hi w z hw hz same.symm)
 · by_cases axis:(A.chart i).projection z∈actualTwoCapDivisor x d S.completion
   · exact selected1009_outgoing_axis_arrow x d n S hn A g D5 i j p a q' hi hj z w hz hw same axis
   · exact selected1015_outgoing_regular_arrow x d n S hn A i j p a q' hi hj z w hz hw same axis
 · by_cases axis:(A.chart i).projection z∈actualTwoCapDivisor x d S.completion
   · exact selected1001_incoming_axis_arrow x d n S hn A g D5 i j p a c' hi hj z w hz hw same axis
   · exact selected1016_incoming_regular_arrow x d n S hn A i j p a c' hi hj z w hz hw same axis
 · exact selected1003_retained_arrow x d n S hn A i j p p' a a' hi hj z w hz hw same
 · have reg:(A.chart i).projection z∉actualTwoCapDivisor x d S.completion:=by
     rw [same]
     exact selected1020_ordinary_regular x d n S hn A j r' b' hj w hw
   exact selected1013_mixed_positive_arrow x d n S hn A i j p a r' b' hi hj z w hz hw same reg
 · exact selected1018_ordinary_outgoing_arrow x d n S hn A i j r b q' hi hj z w hz hw same
 · exact selected1019_ordinary_incoming_arrow x d n S hn A i j r b c' hi hj z w hz hw same
 · have reg:(A.chart j).projection w∉actualTwoCapDivisor x d S.completion:=by
     rw [←same]
     exact selected1020_ordinary_regular x d n S hn A i r b hi z hz
   exact selected1020_pair_symm x d n S hn A j i w z
     (selected1013_mixed_positive_arrow x d n S hn A j i p' a' r b hj hi w z hw hz same.symm reg)
 · exact selected1012_ordinary_positive_arrow x d n S hn A i j r r' b b' hi hj z w hz hw same
     (selected1020_ordinary_regular x d n S hn A i r b hi z hz)
#print axioms selected1020_all_pairs
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1020
