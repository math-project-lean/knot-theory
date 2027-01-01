import Mixed1013GermPositive
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1013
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
theorem selected1013_mixed_positive_arrow (hn:0<n) (A:GG06Data x d n S hn)
 (i j:Fin A.finite.size)
 (p:Completion.Surface d.disk) (a:retained949Domain x d n S p)
 (q:capAttachmentOriginalPiece x d S.completion)
 (b:(retained949RegularChart x d n S q).domain)
 (hi:A.finite.index i=Sum.inr (Sum.inr (Sum.inl ⟨p,a⟩)))
 (hj:A.finite.index j=Sum.inr (Sum.inr (Sum.inr ⟨q,b⟩))) (z w:E4)
 (hz:z∈(A.chart i).domain) (hw:w∈(A.chart j).domain)
 (same:(A.chart i).projection z=(A.chart j).projection w)
 (reg:(A.chart i).projection z∉actualTwoCapDivisor x d S.completion):
 ∃F:Native950Arrow (fun k=>(A.chart k).domain) (fun k=>(A.chart k).projection),
 F.sourceChart=i ∧ F.targetChart=j ∧ z∈F.map.source ∧ F.map z=w :=by
 have ci:A.chart i=retained809NormalizedChart x d n S hn A.beta p a:=by
  simp only [GG06Data.chart,hi,normalized809Family]
 have cj:A.chart j=retained809OrdinaryNormalizedChart x d n S A.beta q b:=by
  simp only [GG06Data.chart,hj,normalized809Family]
 obtain ⟨R,_zr,hit,_wt,_inv,V,oV,zV,sub,inside⟩:=selected_regular_overlap x d n S hn A i j z w hz hw same reg
 have fw:ContDiffOn ℝ ∞ R R.source:=contMDiffOn_iff_contDiffOn.mp R.contMDiffOn_toFun
 have bw:ContDiffOn ℝ ∞ R.symm R.target:=contMDiffOn_iff_contDiffOn.mp R.contMDiffOn_invFun
 have pos:∀v∈V,0<(fderiv ℝ R v).det:=by
  intro v hv
  apply mixed1013_normalized_germ_positive x d n S hn A.beta p a q b R v V oV hv
  · exact (fw.contDiffAt (R.open_source.mem_nhds (sub hv))).differentiableAt (by simp)
  · have h:=inside v hv
    rw [ci,cj] at h
    have hr:(retained809OrdinaryNormalizedChart x d n S A.beta q b).projection (R v)∉actualTwoCapDivisor x d S.completion:=by
     change (retained949RegularChart x d n S q).projection
       ((retained950NativeGauge (retained809OrdinaryWeight x d n S q b.val)).symm (R v))∉_
     exact retained949_regular_target x d n S q
       ((retained949RegularCoordinate x d n S q).map_source h.2.1.1)
    exact fun bad=>hr (h.2.2 ▸ bad)
  · intro u hu
    have h:=inside u hu
    rw [ci,cj] at h
    exact h
 have rs:V⊆(A.chart i).domain:=fun u hu=>(inside u hu).1
 have rt:∀u∈V,R.toOpenPartialHomeomorph u∈(A.chart j).domain:=fun u hu=>(inside u hu).2.1
 have fV:ContDiffOn ℝ ∞ R.toOpenPartialHomeomorph V:=fw.mono sub
 have bV:ContDiffOn ℝ ∞ R.toOpenPartialHomeomorph.symm (R.toOpenPartialHomeomorph '' V):=by
  apply bw.mono
  rintro y ⟨u,hu,rfl⟩
  exact R.toOpenPartialHomeomorph.map_source (sub hu)
 have eq:∀u∈V,(A.chart j).projection (R.toOpenPartialHomeomorph u)=(A.chart i).projection u:=
  fun u hu=>(inside u hu).2.2.symm
 let F:Native950Arrow (fun k=>(A.chart k).domain) (fun k=>(A.chart k).projection):=Native950Arrow.ofLocalMap i j R.toOpenPartialHomeomorph V rs rt fV bV eq pos
 have src:F.map.source=V:=Native950Arrow.ofLocalMap_domain (domain:=fun k=>(A.chart k).domain) (projection:=fun k=>(A.chart k).projection) i j R.toOpenPartialHomeomorph V sub rs rt fV bV eq pos oV
 exact ⟨F,rfl,rfl,src.symm ▸ zV,hit⟩
#print axioms selected1013_mixed_positive_arrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1013
