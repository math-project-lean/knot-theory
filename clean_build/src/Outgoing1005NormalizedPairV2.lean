import Native1005GaugePartial
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1005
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
open GG02.Outgoing809 GG02.OriginalWeight809 GG02.Reentry1002
theorem outgoing1005_normalized_pair (hn:0<n) (q r:actual962FullPiece x d n) (v u:E4)
 (hv:v∈(outgoing809NormalizedChart x d n S hn q).domain)
 (hu:u∈(outgoing809NormalizedChart x d n S hn r).domain)
 (same:(outgoing809NormalizedChart x d n S hn q).projection v=
  (outgoing809NormalizedChart x d n S hn r).projection u):
 ∃R:OpenPartialHomeomorph E4 E4,
 v∈R.source ∧ R v=u ∧
 R.source⊆(outgoing809NormalizedChart x d n S hn q).domain ∧
 R.target⊆(outgoing809NormalizedChart x d n S hn r).domain ∧
 ContDiffOn ℝ ∞ R R.source ∧ ContDiffOn ℝ ∞ R.symm R.target ∧
 (∀z∈R.source,0<(fderiv ℝ R z).det) ∧
 (∀z∈R.source,(outgoing809NormalizedChart x d n S hn r).projection (R z)=
   (outgoing809NormalizedChart x d n S hn q).projection z) :=by
 let C:=outgoing809NormalizedChart x d n S hn q
 let D:=outgoing809NormalizedChart x d n S hn r
 let a:=actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center
 let b:=actual950OutgoingWeight x d n hn r (outgoing809SignData x d n S hn r).center
 let ga:=retained950NativeGauge a
 let gb:=retained950NativeGauge b
 have hz:ga.symm v∈(actual966ChartAt x d n S hn q).domain:=hv.1
 have hw:gb.symm u∈(actual966ChartAt x d n S hn r).domain:=hu.1
 have eqraw:(actual966ChartAt x d n S hn q).projection (ga.symm v)=
   (actual966ChartAt x d n S hn r).projection (gb.symm u):=same
 obtain ⟨k,U,oU,zU,subC,subP,maps,hit,proj⟩:=
  actual950_registered_outgoing_local_lift x d n S hn q r (ga.symm v) (gb.symm u) hz hw eqraw
 let P:=actual950OutgoingOverlap x d n hn q r k
 let Q:=gauge1005Partial ga gb P
 have qv:v∈Q.source:=(gauge1005_source ga gb P v).mpr (subP zU)
 have qu:Q v=u:=by
  rw [gauge1005_apply,hit,ContinuousLinearEquiv.apply_symm_apply]
 have smooth:=actual950_outgoing_overlap_smooth x d n hn q r k
 have sm:=gauge1005_smooth ga gb P smooth.1 smooth.2
 let Z:=Q.source∩(C.domain∩(Q ⁻¹' D.domain∩ga.symm ⁻¹' U))
 have oz:IsOpen Z:=by
  have h:=Q.continuousOn.isOpen_inter_preimage Q.open_source D.domain_open
  have h2:=oU.preimage ga.symm.continuous
  simpa only [Z,inter_assoc,inter_comm,inter_left_comm] using (C.domain_open.inter h2).inter h
 have vz:v∈Z:=⟨qv,hv,by change Q v∈D.domain;rw [qu];exact hu,zU⟩
 let R:=Q.restr Z
 have rs:R.source=Z:=by
  change Q.source∩interior Z=Z
  rw [oz.interior_eq]
  exact inter_eq_right.mpr inter_subset_left
 have vr:v∈R.source:=rs.symm ▸ vz
 have subFull:∀z∈U,z∈P.source ∧ actual962Chart x d n hn q z∈actual962FullPiece x d n:=by
  intro z hzU
  exact ⟨subP hzU,(actual950_family_domain x d n S hn q z (subC hzU)).2⟩
 refine ⟨R,vr,qu,?_,?_,sm.1.mono (fun _ h=>h.1),sm.2.mono (fun _ h=>h.1),?_,?_⟩
 · intro z hzR
   exact (interior_subset hzR.2).2.1
 · intro z hzR
   have h:Q (Q.symm z)∈D.domain:=(interior_subset hzR.2).2.2.1
   rwa [Q.right_inv hzR.1] at h
 · intro z hzR
   have hzZ:z∈Z:=interior_subset hzR.2
   have hs:=outgoing809_normalized_positive x d n S hn q z hzZ.2.1
   have ht:=outgoing809_normalized_positive x d n S hn r (Q z) hzZ.2.2.1
   change 0<axis953Sign b*actual950OutgoingWeight x d n hn r (gb.symm (gb (P (ga.symm z)))) at ht
   rw [gb.symm_apply_apply] at ht
   have h:=actual950_outgoing_gauged_positive x d n S hn q r k ⟨U,oU⟩ subFull
     (ga.symm z) hzZ.2.2.2 a b hs ht
   rw [ga.apply_symm_apply] at h
   exact h
 · intro z hzR
   have hzZ:z∈Z:=interior_subset hzR.2
   change (actual966ChartAt x d n S hn r).projection (gb.symm (gb (P (ga.symm z))))=
     (actual966ChartAt x d n S hn q).projection (ga.symm z)
   rw [gb.symm_apply_apply]
   exact proj (ga.symm z) hzZ.2.2.2
#print axioms outgoing1005_normalized_pair
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1005
