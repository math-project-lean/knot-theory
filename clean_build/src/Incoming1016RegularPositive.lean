import Incoming1016IncidenceV2
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1016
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
open SourceActualIncomingCoverDerivative001 SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open GG02.Reentry999
theorem incoming1016_normalized_regular_positive (hn:0<n) (β:ℝ)
 (p:Completion.Surface d.disk) (a:retained949Domain x d n S p)
 (q:incomingCapBall) (P:E4→E4) (z:E4)
 (V:Set E4) (oV:IsOpen V) (zV:z∈V) (hp:DifferentiableAt ℝ P z)
 (reg:(retained809NormalizedChart x d n S hn β p a).projection z∉actualTwoCapDivisor x d S.completion)
 (inside:∀u∈V,u∈(retained809NormalizedChart x d n S hn β p a).domain ∧
   P u∈(incoming949Chart x d n S hn q).domain ∧
   (retained809NormalizedChart x d n S hn β p a).projection u=
   (incoming949Chart x d n S hn q).projection (P u)):
 0<(fderiv ℝ P z).det :=by
 let wa:=retained984Weight x d n S p a.val
 let ga:=retained950NativeGauge wa
 let za:=ga.symm z
 let F:E4→E4:=fun u=>P (ga u)
 let N:=incomingNativeCover n
 let f:=N ∘ F
 have az:ga za=z:=ga.apply_symm_apply z
 have df:DifferentiableAt ℝ F za:=(az.symm ▸ hp).comp za ga.differentiableAt
 have ft:F za=P z:=by change P (ga za)=_;rw [az]
 obtain ⟨hza,_π,_beta,_gauge⟩:=retained996_readback x d n S hn β p a z (inside z zV).1
 have off:normalProjection za≠0:=by
  intro h
  apply reg
  apply (retained996_axis x d n S hn β p a z (inside z zV).1).mpr
  exact (GG13.normalProjection_eq_zero_iff za).mp h
 have src:za∈OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart:=by
  rw [GG13.actualOffAxisSource_eq]
  exact ⟨hza.1,off⟩
 let U:Set E4:=ga ⁻¹' V
 have oU:IsOpen U:=oV.preimage ga.continuous
 have zaU:za∈U:=by change ga za∈V;rw [az];exact zV
 have witness:∀u∈U,∃c:incomingCapBall,∃r:capAttachmentOriginalPiece x d S.completion,
   c.val=f u ∧ r.val=uniformizingMap S.completion n (S.atlas.charts p).chart u ∧
   Geometry.GP942.Rescue809.incomingInclusion x d S.completion c=
    rightInclusion (actualTwoCapOverlap x d S.completion) r:=by
  intro u hu
  obtain ⟨c,r,cv,rv,eq⟩:=incoming1016_actual_incidence x d n S hn β p a q (ga u) (P (ga u))
    (inside (ga u) hu).1 (inside (ga u) hu).2.1 (inside (ga u) hu).2.2
  change r.val=uniformizingMap S.completion n (S.atlas.charts p).chart (ga.symm (ga u)) at rv
  rw [ga.symm_apply_apply] at rv
  exact ⟨c,r,cv,rv,eq⟩
 obtain ⟨c,hc,ratio⟩:=incoming1014_normal_projection_ratio x d n S p za src f U oU zaU witness
 have no:¬(F za 2=0 ∧ F za 3=0):=by
  intro bad
  have ax:(incoming949Chart x d n S hn q).projection (P z)∈actualTwoCapDivisor x d S.completion:=
   (incoming949_original_axis x d n S hn q (P z) (inside z zV).2.1).mpr (ft ▸ bad)
  exact reg ((inside z zV).2.2.symm ▸ ax)
 have norm:incomingNormalCoordinate (F za)≠0:=fun h=>no ((incomingNormalCoordinate_zero_iff _).mp h)
 have readout:unknotNormalReadout (F za)≠0:=fun h=>no ((unknotNormalReadout_eq_zero_iff _).mp h)
 have dn:DifferentiableAt ℝ N (F za):=(incomingNativeCover_smoothAt n norm).differentiableAt (by simp)
 have chain:(fderiv ℝ f za).det=(n:ℝ)*(fderiv ℝ F za).det:=by
  change (fderiv ℝ (N ∘ F) za).det=_
  rw [fderiv_comp za dn df]
  change LinearMap.det ((fderiv ℝ N (F za)).toLinearMap.comp (fderiv ℝ F za).toLinearMap)=_
  rw [LinearMap.det_comp,incoming909_actual_cover_det n (F za) readout]
 have sourcepos:=retained809_normalized_positive x d n S hn β p a z (inside z zV).1
 have wsne:retained984Weight x d n S p za≠0:=by
  intro h
  change 0<axis953Sign wa*retained984Weight x d n S p za at sourcepos
  rw [h,mul_zero] at sourcepos
  exact lt_irrefl _ sourcepos
 have deq:(fderiv ℝ F za).det=c*retained984Weight x d n S p za:=by
  apply mul_left_cancel₀ (ne_of_gt (Nat.cast_pos.mpr hn):(n:ℝ)≠0)
  calc
   (n:ℝ)*(fderiv ℝ F za).det=(fderiv ℝ f za).det:=chain.symm
   _=c*((n:ℝ)*retained984Weight x d n S p za):=by simpa only [one_mul] using ratio
   _=(n:ℝ)*(c*retained984Weight x d n S p za):=by ring
 have cal:0<1*(fderiv ℝ F za).det/retained984Weight x d n S p za:=by
  rw [one_mul,deq,mul_div_cancel_right₀ _ wsne]
  exact hc
 have targetpos:0<axis953Sign 1*(1:ℝ):=by norm_num [axis953Sign]
 have pos:=native950_gauged_positive wa 1 F za df sourcepos targetpos cal
 have g1:(retained950NativeGauge 1:E4→E4)=id:=by
  funext v
  obtain ⟨u,rfl⟩:=GG02.original891SourceFrame.surjective v
  rw [gauge999_native_apply,gauge999_one]
  rfl
 have funEq:(fun v=>retained950NativeGauge 1 (F ((retained950NativeGauge wa).symm v)))=P:=by
  funext v
  rw [g1]
  change P (ga (ga.symm v))=P v
  rw [ga.apply_symm_apply]
 rw [funEq] at pos
 exact az ▸ pos
#print axioms incoming1016_normalized_regular_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1016
