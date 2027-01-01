import Outgoing1021DictionaryTriple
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



open GG02.Reentry1002 GG02.OriginalWeight809 GG02.Outgoing809

def outgoing1021SelectedDictionary (hn:0<n) (q r:actual962FullPiece x d n) (k:Fin n):E4→E4:=
 fun z=>retained950NativeGauge
   (actual950OutgoingWeight x d n hn r (outgoing809SignData x d n S hn r).center)
  (actual950OutgoingOverlap x d n hn q r k
   ((retained950NativeGauge
    (actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center)).symm z))

theorem outgoing1021_selected_dictionary_smoothAt (hn:0<n)
 (q r:actual962FullPiece x d n) (k:Fin n) (z:E4)
 (hz:((retained950NativeGauge
    (actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center)).symm z)
     ∈(actual950OutgoingOverlap x d n hn q r k).source):
 ContDiffAt ℝ ∞ (outgoing1021SelectedDictionary x d n S hn q r k) z:=by
 let ga:=retained950NativeGauge (actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center)
 let gb:=retained950NativeGauge (actual950OutgoingWeight x d n hn r (outgoing809SignData x d n S hn r).center)
 let P:=actual950OutgoingOverlap x d n hn q r k
 have hp:ContDiffAt ℝ ∞ P (ga.symm z):=
  (actual950_outgoing_overlap_smooth x d n hn q r k).1.contDiffAt (P.open_source.mem_nhds hz)
 exact gb.contDiff.contDiffAt.comp z (hp.comp z ga.symm.contDiff.contDiffAt)

/-- The third dictionary uses the directly specified q→s original chart and
coherent finite deck sum, not an alias for the composite. Literal regular
cancellation is supplied by the original physical middle chart and finite deck
period, and the actual selected chart's dense regular locus propagates it. -/
theorem outgoing1021_selected_full_triple (hn:0<n) (A:GG06Data x d n S hn)
 (i:Fin A.finite.size) (q r s:actual962FullPiece x d n)
 (_hi:A.finite.index i=Sum.inl q) (k l:Fin n)
 (U:Set E4) (op:IsOpen U) (sub:U⊆(A.chart i).domain)
 (sources:∀z∈U,
   let u:=(retained950NativeGauge
    (actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center)).symm z
   u∈(actual950OutgoingOverlap x d n hn q r k).source ∧
   actual950OutgoingOverlap x d n hn q r k u∈(actual950OutgoingOverlap x d n hn r s l).source ∧
   u∈(actual950OutgoingOverlap x d n hn q s (outgoing1021BranchSum n hn k l)).source):
 let T12:=outgoing1021SelectedDictionary x d n S hn q r k
 let T23:=outgoing1021SelectedDictionary x d n S hn r s l
 let T13:=outgoing1021SelectedDictionary x d n S hn q s (outgoing1021BranchSum n hn k l)
 EqOn (fun z=>T23 (T12 z)) T13 U ∧
 ContDiffOn ℝ ∞ (fun z=>T23 (T12 z)) U ∧ ContDiffOn ℝ ∞ T13 U:=by
 dsimp only
 let T12:=outgoing1021SelectedDictionary x d n S hn q r k
 let T23:=outgoing1021SelectedDictionary x d n S hn r s l
 let T13:=outgoing1021SelectedDictionary x d n S hn q s (outgoing1021BranchSum n hn k l)
 have sm12:∀z∈U,ContDiffAt ℝ ∞ T12 z:=fun z hz=>
  outgoing1021_selected_dictionary_smoothAt x d n S hn q r k z (sources z hz).1
 have sm23:∀z∈U,ContDiffAt ℝ ∞ T23 (T12 z):=by
  intro z hz
  apply outgoing1021_selected_dictionary_smoothAt x d n S hn r s l (T12 z)
  change (retained950NativeGauge _).symm ((retained950NativeGauge _)
   (actual950OutgoingOverlap x d n hn q r k ((retained950NativeGauge _).symm z)))∈_
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (sources z hz).2.1
 have sm13:∀z∈U,ContDiffAt ℝ ∞ T13 z:=fun z hz=>
  outgoing1021_selected_dictionary_smoothAt x d n S hn q s (outgoing1021BranchSum n hn k l) z (sources z hz).2.2
 have sm:ContDiffOn ℝ ∞ (fun z=>T23 (T12 z)) U:=
  fun z hz=>((sm23 z hz).comp z (sm12 z hz)).contDiffWithinAt
 have sd:ContDiffOn ℝ ∞ T13 U:=fun z hz=>(sm13 z hz).contDiffWithinAt
 refine ⟨?_,sm,sd⟩
 apply selected1021_literal_extension x d n S hn A i U op sub _ _ sm.continuousOn sd.continuousOn
 intro z hz _regular
 change retained950NativeGauge _ (actual950OutgoingOverlap x d n hn r s l
   ((retained950NativeGauge _).symm ((retained950NativeGauge _)
    (actual950OutgoingOverlap x d n hn q r k ((retained950NativeGauge _).symm z)))))=
  retained950NativeGauge _ (actual950OutgoingOverlap x d n hn q s (outgoing1021BranchSum n hn k l)
    ((retained950NativeGauge _).symm z))
 rw [ContinuousLinearEquiv.symm_apply_apply,
   outgoing1021_original_dictionary_triple x d n hn q r s k l _ (sources z hz).1]

#print axioms outgoing1021_selected_dictionary_smoothAt
#print axioms outgoing1021_selected_full_triple
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1021
