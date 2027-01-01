import Selected1001OriginalTupleV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1003
open GG02.G5R812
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
attribute [local reducible] axisBox fullDisk punctBox axisPlane
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open GC03
open SourceActualIncomingBallNative001
open GG02.Reentry994 GG02.Reentry992 GG02.Reentry993 GG02.Reentry983 GG02.Reentry990
open GG06.Rescue809 GG02.OriginalFrame809 GG02.OriginalBeta809 GG02.Reentry984
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open GG02.Reentry996 GG02.Reentry993
open GG02.Reentry999 GG02.Reentry997
open GG02.Reentry995 GG02.G5R812
open GG02.Reentry1000
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry998
open GG02.NormalizedFamily809
open GG02.Reentry985
theorem retained1003_normalized_pair (hn:0<n) (β:ℝ)
 (p q:Completion.Surface d.disk) (bp:retained949Domain x d n S p)
 (bq:retained949Domain x d n S q) (v u:Model 4)
 (hv:v∈(retained809NormalizedChart x d n S hn β p bp).domain)
 (hu:u∈(retained809NormalizedChart x d n S hn β q bq).domain)
 (same:(retained809NormalizedChart x d n S hn β p bp).projection v=
  (retained809NormalizedChart x d n S hn β q bq).projection u):
 ∃R:OpenPartialHomeomorph (Model 4) (Model 4),
 v∈R.source ∧ R v=u ∧
 R.source⊆(retained809NormalizedChart x d n S hn β p bp).domain ∧
 R.target⊆(retained809NormalizedChart x d n S hn β q bq).domain ∧
 ContDiffOn ℝ ∞ R R.source ∧ ContDiffOn ℝ ∞ R.symm R.target ∧
 (∀z∈R.source,0<(fderiv ℝ R z).det) ∧
 (∀z∈R.source,(retained809NormalizedChart x d n S hn β q bq).projection (R z)=
   (retained809NormalizedChart x d n S hn β p bp).projection z) :=by
 let C:=retained809NormalizedChart x d n S hn β p bp
 let D:=retained809NormalizedChart x d n S hn β q bq
 let ga:=retained950NativeGauge (retained984Weight x d n S p bp.val)
 let gb:=retained950NativeGauge (retained984Weight x d n S q bq.val)
 obtain ⟨hz,hvp,_hzbeta,gza⟩:=retained996_readback x d n S hn β p bp v hv
 obtain ⟨hw,hup,_hwbeta,gwb⟩:=retained996_readback x d n S hn β q bq u hu
 let z:retained949Domain x d n S p:=⟨ga.symm v,hz⟩
 let w:retained949Domain x d n S q:=⟨gb.symm u,hw⟩
 have eqraw:(retained949Chart x d n hn S p bp).projection z.val=
   (retained949Chart x d n hn S q bq).projection w.val:=by
  change Registry809.native949Extend (retained949Map x d n S p) bp z.val=
    Registry809.native949Extend (retained949Map x d n S q) bq w.val
  rw [Registry809.native949_extend_apply,Registry809.native949_extend_apply]
  exact hvp.symm.trans (same.trans hup)
 obtain ⟨P,mem,value,fw,bw,pos,_inv,_src,_tar,proj⟩:=
  registered985_both_positive_partial x d n S hn p q bp bq z w eqraw
 have zv:retained950NativeGauge (retained984Weight x d n S p z.val) z.val=v:=by
  rw [←gza]
  exact ga.apply_symm_apply v
 have wu:retained950NativeGauge (retained984Weight x d n S q w.val) w.val=u:=by
  rw [←gwb]
  exact gb.apply_symm_apply u
 rw [zv] at mem value
 rw [wu] at value
 let U:=P.source∩(C.domain∩P ⁻¹' D.domain)
 have ou:IsOpen U:=by
  have h:=P.continuousOn.isOpen_inter_preimage P.open_source D.domain_open
  simpa only [inter_assoc,inter_comm,inter_left_comm] using C.domain_open.inter h
 have vu:v∈U:=⟨mem,hv,by change P v∈D.domain;rw [value];exact hu⟩
 let R:=P.restr U
 have rs:R.source=U:=by
  change P.source∩interior U=U
  rw [ou.interior_eq]
  exact inter_eq_right.mpr inter_subset_left
 have vr:v∈R.source:=rs.symm ▸ vu
 refine ⟨R,vr,value,?_,?_,fw.mono (fun _ h=>h.1),bw.mono (fun _ h=>h.1),?_,?_⟩
 · intro y hy
   exact (interior_subset hy.2).2.1
 · intro y hy
   have h: P (P.symm y)∈D.domain:=(interior_subset hy.2).2.2
   rwa [P.right_inv hy.1] at h
 · intro y hy
   exact pos y hy.1
 · intro y hy
   have h:=proj y hy.1
   change (retained949Chart x d n hn S q bq).projection (gb.symm (P y))=
     (retained949Chart x d n hn S p bp).projection (ga.symm y)
   change retained950NativeGauge (retained984Weight x d n S p bp.val)=_ at gza
   change retained950NativeGauge (retained984Weight x d n S q bq.val)=_ at gwb
   have ea:ga=retained950NativeGauge (retained984Weight x d n S p z.val):=gza
   have eb:gb=retained950NativeGauge (retained984Weight x d n S q w.val):=gwb
   exact (congrArg (fun e:Model 4≃L[ℝ]Model 4=>(retained949Chart x d n hn S q bq).projection (e.symm (P y))) eb).trans
    (h.trans (congrArg (fun e:Model 4≃L[ℝ]Model 4=>(retained949Chart x d n hn S p bp).projection (e.symm y)) ea).symm)
#print axioms retained1003_normalized_pair
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1003
