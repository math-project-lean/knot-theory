import Outgoing1002JointGate
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1002
open GG02 GG02.Outgoing809 GG02.Repair809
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
/-- Different original outgoing charts, not just two points in one chart. -/
theorem actual950_outgoing_pair_fibre (hn:0<n) (q r:actual962FullPiece x d n)
 (u v:E4)
 (hv:v∈(actual962Chart x d n hn r).source)
 (hup:actual962Chart x d n hn q u∈actual962FullPiece x d n)
 (hvp:actual962Chart x d n hn r v∈actual962FullPiece x d n)
 (same:actual962SameX x d n S hn q u=actual962SameX x d n S hn r v) :
 ∃k:Fin n,
 (capFilledPositiveDeck x d n)^[k.val] (actual962Chart x d n hn q u)=actual962Chart x d n hn r v ∧
 (actual962Chart x d n hn r).symm
  ((capFilledPositiveDeck x d n)^[k.val] (actual962Chart x d n hn q u))=v :=by
 let j:=actual962Chart x d n hn q
 let l:=actual962Chart x d n hn r
 change Geometry.GP942.Rescue809.outgoingInclusion x d S.completion _=
  Geometry.GP942.Rescue809.outgoingInclusion x d S.completion _ at same
 have hp:actual962PiecePoint x d n q (j u)=actual962PiecePoint x d n r (l v):=
  (Geometry.GP942.Rescue809.outgoingInclusion_open x d S.completion).injective same
 have eq:capBranchedProjection x d n (l v)=capBranchedProjection x d n (j u):=by
  apply Subtype.ext
  rw [←actual962_piece_point_val x d n r hvp,←actual962_piece_point_val x d n q hup,hp]
 obtain ⟨k,hk⟩:=(originalFullCapProjection_fiber_iff_orbit x d n hn _ _).mp eq
 exact ⟨k,hk.symm,by rw [←hk];exact l.left_inv hv⟩

/-- All iterates of the genuine filled positive deck are smooth in the original half-space model. -/
theorem actual950_outgoing_iterate_smooth (hn:0<n) (k:ℕ) :
 letI:=capFilledChartedSpace x d n hn
 ContMDiff (𝓡∂4) (𝓡∂4) ∞ ((capFilledPositiveDeck x d n)^[k]) :=by
 let :=capFilledChartedSpace x d n hn
 induction k with
 | zero=>exact contMDiff_id
 | succ k ih=>
  rw [Function.iterate_succ']
  exact (capFilledPositiveDeck_smooth x d n hn).comp ih

/-- The pointwise inverse uses the original n-period, never a root branch assumption. -/
def actual950OutgoingDeckHomeo (hn:0<n) (k:Fin n):
 CapFilledCarrier x d n≃ₜCapFilledCarrier x d n where
 toFun:=(capFilledPositiveDeck x d n)^[k.val]
 invFun:=(capFilledPositiveDeck x d n)^[n-k.val]
 left_inv:=by
  intro v
  rw [←Function.iterate_add_apply,Nat.sub_add_cancel (Nat.le_of_lt k.isLt)]
  exact capFilledPositiveDeck_iterate_period x d n v
 right_inv:=by
  intro v
  rw [←Function.iterate_add_apply,Nat.add_sub_of_le (Nat.le_of_lt k.isLt)]
  exact capFilledPositiveDeck_iterate_period x d n v
 continuous_toFun:=by
  let :=capFilledChartedSpace x d n hn
  exact (actual950_outgoing_iterate_smooth x d n hn k.val).continuous
 continuous_invFun:=by
  let :=capFilledChartedSpace x d n hn
  exact (actual950_outgoing_iterate_smooth x d n hn (n-k.val)).continuous
#print axioms actual950_outgoing_pair_fibre
#print axioms actual950OutgoingDeckHomeo
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1002
