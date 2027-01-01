import Outgoing1041RegularPiece
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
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


open SourceActualIncomingMetricRestriction001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapDescent001 SourceActualIncomingNativeCapGauge001
namespace GG08Reentry1041
open SourceActualCapProjectionMetric001
open GG08Reentry1033 Filter SourceCapPuncturedProjection SourceActualCapEvenlyCovered

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983
open Geometry.GG02.Reentry1002 Geometry.GG02.OutgoingFields809

theorem outgoing1041_dictionary_lift (hn : 0 < n) (q : actual962FullPiece x d n) (z : E4)
 (hz : z ∈ (outgoing809NormalizedChart x d n S hn q).domain)
 (reg : (outgoing809NormalizedChart x d n S hn q).projection z ∉ actualTwoCapDivisor x d S.completion) :
 let := S.completion.ambientCharts
 let := S.completion.ambientManifold
 ∀ P : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 (ActualTwoCapComplement x d S.completion) ∞,
 z ∈ P.source →
 (∀ t ∈ P.source, t ∈ (outgoing809NormalizedChart x d n S hn q).domain →
  (P t).val = (outgoing809NormalizedChart x d n S hn q).projection t) →
 let a := actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center
 let r := (retained950NativeGauge a).symm
 ∃ (l : E4 → outgoingComplementOpen x d) (U : Set E4),
 IsOpen U ∧ z ∈ U ∧ MDifferentiableAt (𝓡 4) (𝓡 4) l z ∧
 (∀ t ∈ U, actualOutgoingClosedBallPoint x d (l t) = capBranchedProjection x d n (actual962Chart x d n hn q (r t))) ∧
 (∀ t ∈ U, P t = outgoingComplementInclusion x d S.completion (l t)) := by
 let := S.completion.ambientCharts
 let := S.completion.ambientManifold
 dsimp only
 intro P zp post
 let a := actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center
 let r := (retained950NativeGauge a).symm
 let A := outgoing809NormalizedChart x d n S hn q
 obtain ⟨_,b,bπ,_⟩ := outgoing1041_actual_regular_piece x d n S hn q z hz reg
 let C := outgoingPieceDiffeomorph x d S.completion b
 have ce : (C : outgoingComplementOpen x d → ActualTwoCapComplement x d S.completion) =
  outgoingComplementInclusion x d S.completion := funext (outgoingPieceDiffeomorph_apply x d S.completion b)
 have pb : P z = C b := by
  rw [ce]
  exact Subtype.ext ((post z zp hz).trans bπ.symm)
 have pc : P z ∈ C.target := pb.symm ▸ C.map_source (outgoingPieceDiffeomorph_mem_source x d S.completion b b)
 have cont : ContinuousAt P z := P.contMDiffOn_toFun.continuousOn.continuousAt (P.open_source.mem_nhds zp)
 have nb : (P.source ∩ A.domain ∩ P ⁻¹' C.target) ∈ 𝓝 z :=
  inter_mem (inter_mem (P.open_source.mem_nhds zp) (A.domain_open.mem_nhds hz))
   (cont.preimage_mem_nhds (C.open_target.mem_nhds pc))
 obtain ⟨U,sub,oU,zU⟩ := mem_nhds_iff.mp nb
 let l := C.symm ∘ P
 have hl : MDifferentiableAt (𝓡 4) (𝓡 4) l z :=
  ((C.contMDiffOn_invFun.contMDiffAt (C.open_target.mem_nhds pc)).mdifferentiableAt (by simp)).comp z
   ((P.contMDiffOn_toFun.contMDiffAt (P.open_source.mem_nhds zp)).mdifferentiableAt (by simp))
 have eq : ∀ t ∈ U, P t = outgoingComplementInclusion x d S.completion (l t) := by
  intro t ht
  rw [←ce]
  exact (C.right_inv (sub ht).2).symm
 have regt : ∀ t ∈ U, A.projection t ∉ actualTwoCapDivisor x d S.completion := by
  intro t ht
  rw [←post t (sub ht).1.1 (sub ht).1.2]
  exact (P t).property
 refine ⟨l,U,oU,zU,hl,?_,eq⟩
 intro t ht
 obtain ⟨_,bt,btπ,btp⟩ := outgoing1041_actual_regular_piece x d n S hn q t (sub ht).1.2 (regt t ht)
 have same : l t = bt := C.injOn (outgoingPieceDiffeomorph_mem_source x d S.completion b (l t))
  (outgoingPieceDiffeomorph_mem_source x d S.completion b bt) (by
   rw [ce]
   exact (eq t ht).symm.trans (Subtype.ext ((post t (sub ht).1.1 (sub ht).1.2).trans btπ.symm)))
 rw [same]
 exact btp
#print axioms outgoing1041_dictionary_lift
end GG08Reentry1041
end KnotHolonomy.ContractRevision20261117.SourceForward0306
