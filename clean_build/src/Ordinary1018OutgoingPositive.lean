import Ordinary1018OutgoingIncidence
import Ordinary1017ActualIncidenceRatio
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1018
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
open GG02.Reentry996 GG02.Reentry984
open GG02.Reentry1014 GG02.Reentry1002 GG02.OriginalWeight809 GG02.Outgoing809
open GG02.OutgoingFields809 GG02.Reentry1017
theorem ordinary1018_outgoing_positive (hn:0<n) (β:ℝ)
 (r0:capAttachmentOriginalPiece x d S.completion)
 (a:(retained949RegularChart x d n S r0).domain)
 (q:actual962FullPiece x d n) (P:E4→E4) (z:E4)
 (V:Set E4) (oV:IsOpen V) (zV:z∈V) (hp:DifferentiableAt ℝ P z)
 (inside:∀u∈V,u∈(retained809OrdinaryNormalizedChart x d n S β r0 a).domain ∧
   P u∈(outgoing809NormalizedChart x d n S hn q).domain ∧
   (retained809OrdinaryNormalizedChart x d n S β r0 a).projection u=
   (outgoing809NormalizedChart x d n S hn q).projection (P u)):
 0<(fderiv ℝ P z).det :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=S.completion.ambientT2
 let wa:=retained809OrdinaryWeight x d n S r0 a.val
 let wb:=actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center
 let ga:=retained950NativeGauge wa
 let gb:=retained950NativeGauge wb
 let za:=ga.symm z
 let F:E4→E4:=fun u=>gb.symm (P (ga u))
 let W:=actual950OutgoingPhysicalProjection x d n hn q
 let f:=W ∘ F
 have az:ga za=z:=ga.apply_symm_apply z
 have df:DifferentiableAt ℝ F za:=
  gb.symm.differentiableAt.comp za ((az.symm ▸ hp).comp za ga.differentiableAt)
 have ft:F za=gb.symm (P z):=by change gb.symm (P (ga za))=_;rw [az]
 have src:za∈(retained949OrdinaryParameter x d n S r0).source:=
  (retained949_ordinary_parameter_readback x d n S r0 za (inside z zV).1.1).1
 have reg:(retained809OrdinaryNormalizedChart x d n S β r0 a).projection z∉actualTwoCapDivisor x d S.completion:=by
  change (retained949RegularChart x d n S r0).projection za∉_
  exact retained949_regular_target x d n S r0 ((retained949RegularCoordinate x d n S r0).map_source (inside z zV).1.1)
 let U:Set E4:=ga ⁻¹' V
 have oU:IsOpen U:=oV.preimage ga.continuous
 have zaU:za∈U:=by change ga za∈V;rw [az];exact zV
 have witness:∀u∈U,∃c:capAttachmentBall x d,∃r:capAttachmentOriginalPiece x d S.completion,
   c.val=f u ∧ r.val=retained949OrdinaryParameter x d n S r0 u ∧
   Geometry.GP942.Rescue809.outgoingInclusion x d S.completion c=
    rightInclusion (actualTwoCapOverlap x d S.completion) r:=by
  intro u hu
  obtain ⟨c,r,cv,rv,eq⟩:=ordinary1018_outgoing_incidence x d n S hn β r0 a q (ga u) (P (ga u))
    (inside (ga u) hu).1 (inside (ga u) hu).2.1 (inside (ga u) hu).2.2
  change r.val=retained949OrdinaryParameter x d n S r0 (ga.symm (ga u)) at rv
  rw [ga.symm_apply_apply] at rv
  exact ⟨c,r,cv,rv,eq⟩
 obtain ⟨c,hc,ratio⟩:=outgoing1017_ordinary_projection_ratio x d n S r0 za f U oU zaU src witness
 have raw:F za∈(actual966ChartAt x d n S hn q).domain:=by rw [ft];exact (inside z zV).2.1.1
 have ndiv:actual962SameX x d n S hn q (F za)∉actualTwoCapDivisor x d S.completion:=by
  have h:=(inside z zV).2.2 ▸ reg
  change (actual966ChartAt x d n S hn q).projection (gb.symm (P z))∉_ at h
  rw [actual950_family_projection] at h
  exact ft.symm ▸ h
 have cov:actual962Chart x d n hn q (F za)∈range (capCoverInclusion x d n):=
  (actual966_nondivisor_iff x d n S hn q (F za) (actual950_family_domain x d n S hn q _ raw).2).mp ndiv
 have targetoff:actual962Chart x d n hn q (F za)∉range (capBranchInclusion x d n):=by
  obtain ⟨e,he⟩:=cov
  rw [←he]
  rintro ⟨b,hb⟩
  cases hb
 have target:=actual950_native_projection_regular x d n hn q (F za) (actual950_family_domain x d n S hn q _ raw).1 targetoff
 have chain:(fderiv ℝ f za).det=(fderiv ℝ W (F za)).det*(fderiv ℝ F za).det:=by
  change (fderiv ℝ (W ∘ F) za).det=_
  rw [fderiv_comp za target.1 df]
  exact LinearMap.det_comp _ _
 have sourcepos:=retained809_ordinary_normalized_positive x d n S β r0 a z (inside z zV).1
 have wsne:retained809OrdinaryWeight x d n S r0 za≠0:=by
  intro h
  change 0<axis953Sign wa*retained809OrdinaryWeight x d n S r0 za at sourcepos
  rw [h,mul_zero] at sourcepos
  exact lt_irrefl _ sourcepos
 have ds:(fderiv ℝ f za).det= -c*retained809OrdinaryWeight x d n S r0 za:=by
  nlinarith only [ratio]
 have sourcecal:retained809OrdinaryWeight x d n S r0 za*(fderiv ℝ f za).det<0:=by
  rw [ds]
  have neg:-c*(retained809OrdinaryWeight x d n S r0 za)^2<0:=
   mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (sq_pos_of_ne_zero wsne)
  nlinarith only [neg]
 have targetcal:actual950OutgoingWeight x d n hn q (F za)*(fderiv ℝ W (F za)).det<0:=by
  simpa only [actual950OutgoingWeight,outgoing1002_sign_readback] using target.2
 have cal:=scalar950_projection_sign sourcecal targetcal chain
 have targetpos:0<axis953Sign wb*actual950OutgoingWeight x d n hn q (F za):=by
  rw [ft]
  exact outgoing809_normalized_positive x d n S hn q (P z) (inside z zV).2.1
 have pos:=native950_gauged_positive wa wb F za df sourcepos targetpos cal
 have funEq:(fun v=>retained950NativeGauge wb (F ((retained950NativeGauge wa).symm v)))=P:=by
  funext v
  change gb (gb.symm (P (ga (ga.symm v))))=P v
  rw [ga.apply_symm_apply,gb.apply_symm_apply]
 rw [funEq] at pos
 exact az ▸ pos
#print axioms ordinary1018_outgoing_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1018
