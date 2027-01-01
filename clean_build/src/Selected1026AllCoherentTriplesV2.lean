import Selected1026CommonOpen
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


/-- Uniform coherent local dictionaries for every actual selected triple,
including all mixed and singular configurations. The three reference lifts are
obtained separately from the actual completed lift supplier. Direct transitions
are independently expressed through their respective pair of reference maps;
the third is not defined as the two-step composite. -/
theorem selected1026_all_actual_coherent_triples (hn:0<n) (D:GG07Data x d n S hn)
 (i j k:Fin D.charts.finite.size) (z w v:E4)
 (hz:z∈(D.charts.chart i).domain) (hw:w∈(D.charts.chart j).domain) (hv:v∈(D.charts.chart k).domain)
 (zw:(D.charts.chart i).projection z=(D.charts.chart j).projection w)
 (zv:(D.charts.chart i).projection z=(D.charts.chart k).projection v):
 ∃P Q H:D.native.Arrow,
 D.native.sourceChart P=i ∧ D.native.targetChart P=j ∧
 D.native.sourceChart Q=j ∧ D.native.targetChart Q=k ∧
 D.native.sourceChart H=i ∧ D.native.targetChart H=k ∧
 z∈P.map.source ∧ P.map z=w ∧ w∈Q.map.source ∧ Q.map w=v ∧ z∈H.map.source ∧ H.map z=v ∧
 ∃V:Set E4,IsOpen V ∧ z∈V ∧ V⊆P.map.source ∧
 (∀u∈V,P.map u∈Q.map.source) ∧ V⊆H.map.source ∧
 EqOn (fun u=>Q.map (P.map u)) H.map V ∧
 ContDiffOn ℝ ∞ (fun u=>Q.map (P.map u)) V ∧ ContDiffOn ℝ ∞ H.map V ∧
 (∀u∈V,0<(fderiv ℝ (fun u=>Q.map (P.map u)) u).det) ∧
 (∀u∈V,0<(fderiv ℝ H.map u).det):=by
 obtain ⟨E,es,et,he,ehit⟩:=D.laws.lift_complete i i z z hz hz rfl
 obtain ⟨F,fs,ft,hf,fhit⟩:=D.laws.lift_complete i j z w hz hw zw
 obtain ⟨G,gs,gt,hg,ghit⟩:=D.laws.lift_complete i k z v hz hv zv
 change E.sourceChart=i at es
 change F.sourceChart=i at fs
 change G.sourceChart=i at gs
 change E.targetChart=i at et
 change F.targetChart=j at ft
 change G.targetChart=k at gt
 change E.map z=z at ehit
 change F.map z=w at fhit
 change G.map z=v at ghit
 let ef:E.sourceChart=F.sourceChart:=es.trans fs.symm
 let eg:E.sourceChart=G.sourceChart:=es.trans gs.symm
 let P:=reference1026Change E F ef
 let Q:=reference1026Change F G (ef.symm.trans eg)
 let H:=reference1026Change E G eg
 have zp:z∈P.map.source:=by
  rw [←ehit]
  exact reference1026_change_mem E F ef z he hf
 have pw:P.map z=w:=by
  calc P.map z=P.map (E.map z):=congrArg P.map ehit.symm
       _=F.map z:=reference1026_change_apply E F ef z he
       _=w:=fhit
 have wq:w∈Q.map.source:=by
  rw [←fhit]
  exact reference1026_change_mem F G (ef.symm.trans eg) z hf hg
 have qv:Q.map w=v:=by
  calc Q.map w=Q.map (F.map z):=congrArg Q.map fhit.symm
       _=G.map z:=reference1026_change_apply F G (ef.symm.trans eg) z hf
       _=v:=ghit
 have zh:z∈H.map.source:=by
  rw [←ehit]
  exact reference1026_change_mem E G eg z he hg
 have hval:H.map z=v:=by
  calc H.map z=H.map (E.map z):=congrArg H.map ehit.symm
       _=G.map z:=reference1026_change_apply E G eg z he
       _=v:=ghit
 obtain ⟨V,oV,zV,ps,qs,hs,full⟩:=selected1026_reference_common_open x d n S hn D E F G ef eg z he hf hg
 rw [ehit] at zV
 exact ⟨P,Q,H,et,ft,ft,gt,et,gt,zp,pw,wq,qv,zh,hval,V,oV,zV,ps,qs,hs,full⟩
#print axioms selected1026_all_actual_coherent_triples
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1026
