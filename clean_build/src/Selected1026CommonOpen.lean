import Reference1026ChangesV2
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1026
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



open Filter


open KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry1026
open GG02.Reentry1021

theorem selected1026_reference_common_open (hn:0<n) (D:GG07Data x d n S hn)
 (E F G:D.native.Arrow) (ef:E.sourceChart=F.sourceChart) (eg:E.sourceChart=G.sourceChart)
 (z:E4) (he:z∈E.map.source) (hf:z∈F.map.source) (hg:z∈G.map.source):
 let P:=reference1026Change E F ef
 let Q:=reference1026Change F G (ef.symm.trans eg)
 let H:=reference1026Change E G eg
 ∃V:Set E4,IsOpen V ∧ E.map z∈V ∧ V⊆P.map.source ∧
 (∀u∈V,P.map u∈Q.map.source) ∧ V⊆H.map.source ∧
 EqOn (fun u=>Q.map (P.map u)) H.map V ∧
 ContDiffOn ℝ ∞ (fun u=>Q.map (P.map u)) V ∧ ContDiffOn ℝ ∞ H.map V ∧
 (∀u∈V,0<(fderiv ℝ (fun u=>Q.map (P.map u)) u).det) ∧
 (∀u∈V,0<(fderiv ℝ H.map u).det):=by
 dsimp only
 let P:=reference1026Change E F ef
 let Q:=reference1026Change F G (ef.symm.trans eg)
 let H:=reference1026Change E G eg
 let U:Set E4:=E.map.source∩(F.map.source∩G.map.source)
 let V:Set E4:=E.map '' U
 have oU:IsOpen U:=E.map.open_source.inter (F.map.open_source.inter G.map.open_source)
 have oV:IsOpen V:=E.map.isOpen_image_of_subset_source oU inter_subset_left
 have ps:V⊆P.map.source:=by
  rintro u ⟨t,ht,rfl⟩
  exact reference1026_change_mem E F ef t ht.1 ht.2.1
 have hs:V⊆H.map.source:=by
  rintro u ⟨t,ht,rfl⟩
  exact reference1026_change_mem E G eg t ht.1 ht.2.2
 have qs:∀u∈V,P.map u∈Q.map.source:=by
  rintro u ⟨t,ht,rfl⟩
  rw [reference1026_change_apply E F ef t ht.1]
  exact reference1026_change_mem F G (ef.symm.trans eg) t ht.2.1 ht.2.2
 have literal:∀u∈V,(D.charts.chart P.sourceChart).projection u∉actualTwoCapDivisor x d S.completion→
   Q.map (P.map u)=H.map u:=by
  rintro u ⟨t,ht,rfl⟩ _regular
  exact reference1026_literal_triple E F G ef eg t ht.1 ht.2.1
 have full:=selected1021_full_triple x d n S hn D.charts P Q H rfl rfl V oV ps qs hs literal
 exact ⟨V,oV,⟨z,⟨he,hf,hg⟩,rfl⟩,ps,qs,hs,full⟩
#print axioms selected1026_reference_common_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1026
