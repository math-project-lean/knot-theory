import Outgoing809Projection
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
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
def actual962Deck (hn:0<n) (q:actual962FullPiece x d n) (a:ZMod n) (v:E4):E4:=
 let j:=actual962Chart x d n hn q
 j.symm ((capFilledPositiveDeck x d n)^[a.val] (j v))

theorem actual962_deck_readback (hn:0<n) (q:actual962FullPiece x d n)
 (fixed:capFilledPositiveDeck x d n q.val=q.val) (a:ZMod n) (v:E4)
 (hv:v∈actual962NativeDomain x d n hn q):
 let j:=actual962Chart x d n hn q
 j (actual962Deck x d n hn q a v)=(capFilledPositiveDeck x d n)^[a.val] (j v) ∧
 actual962Deck x d n hn q a v∈actual962NativeDomain x d n hn q:=by
 intro j
 let F:=capFilledPositiveDeck x d n
 have hw:= (actual962_window_data x d n hn q fixed).2.2.2 a.val hv.2
 have ht: F^[a.val] (j v)∈j.target:=((actual962_window_data x d n hn q fixed).2.2.1 hw).1
 have he:=j.right_inv ht
 refine ⟨he, j.map_target ht,?_⟩
 change j (j.symm (F^[a.val] (j v)))∈actual962AxisWindow x d n hn q
 rwa [he]

theorem actual962_deck_zero (hn:0<n) (q:actual962FullPiece x d n) (v:E4)
 (hv:v∈actual962NativeDomain x d n hn q):actual962Deck x d n hn q 0 v=v:=by
 simpa only [actual962Deck,ZMod.val_zero,Function.iterate_zero,Function.id_def] using (actual962Chart x d n hn q).left_inv hv.1

theorem actual962_deck_add (hn:0<n) (q:actual962FullPiece x d n)
 (fixed:capFilledPositiveDeck x d n q.val=q.val) (a b:ZMod n) (v:E4)
 (hv:v∈actual962NativeDomain x d n hn q):
 actual962Deck x d n hn q (a+b) v=actual962Deck x d n hn q a (actual962Deck x d n hn q b v):=by
 let : NeZero n:=⟨hn.ne'⟩
 let j:=actual962Chart x d n hn q
 let F:=capFilledPositiveDeck x d n
 change j.symm (F^[(a+b).val] (j v))=j.symm (F^[a.val] (j (actual962Deck x d n hn q b v)))
 rw [(actual962_deck_readback x d n hn q fixed b v hv).1,ZMod.val_add,actual962_mod_iterate F n (capFilledPositiveDeck_iterate_period x d n),Function.iterate_add_apply]

theorem actual962_sameX_fibres (hn:0<n) (q:actual962FullPiece x d n)
 (fixed:capFilledPositiveDeck x d n q.val=q.val) (u v:E4)
 (hu:u∈actual962NativeDomain x d n hn q) (hv:v∈actual962NativeDomain x d n hn q):
 actual962SameX x d n S hn q u=actual962SameX x d n S hn q v ↔ ∃a:ZMod n,actual962Deck x d n hn q a u=v:=by
 let : NeZero n:=⟨hn.ne'⟩
 let j:=actual962Chart x d n hn q
 let F:=capFilledPositiveDeck x d n
 have hup:j u∈actual962FullPiece x d n:=((actual962_window_data x d n hn q fixed).2.2.1 hu.2).2
 have hvp:j v∈actual962FullPiece x d n:=((actual962_window_data x d n hn q fixed).2.2.1 hv.2).2
 change Geometry.GP942.Rescue809.outgoingInclusion x d S.completion _=Geometry.GP942.Rescue809.outgoingInclusion x d S.completion _ ↔ _
 rw [(Geometry.GP942.Rescue809.outgoingInclusion_open x d S.completion).injective.eq_iff]
 constructor
 · intro h
   have he:capBranchedProjection x d n (j v)=capBranchedProjection x d n (j u):=by
     apply Subtype.ext
     rw [←actual962_piece_point_val x d n q hvp,←actual962_piece_point_val x d n q hup,h]
   obtain ⟨k,hk⟩:=(originalFullCapProjection_fiber_iff_orbit x d n hn _ _).mp he
   refine ⟨(k.val:ZMod n),?_⟩
   change j.symm (F^[((k.val:ZMod n).val)] (j u))=v
   rw [ZMod.val_natCast_of_lt k.isLt,←hk,j.left_inv hv.1]
 · rintro ⟨a,rfl⟩
   apply Subtype.ext
   rw [actual962_piece_point_val x d n q hup,actual962_piece_point_val x d n q hvp]
   apply congrArg Subtype.val
   symm
   exact (originalFullCapProjection_fiber_iff_orbit x d n hn _ _).mpr
     ⟨⟨a.val,ZMod.val_lt a⟩,(actual962_deck_readback x d n hn q fixed a u hu).1⟩

theorem actual962_sameX_deck_invariant (hn:0<n) (q:actual962FullPiece x d n)
 (fixed:capFilledPositiveDeck x d n q.val=q.val) (a:ZMod n) (v:E4)
 (hv:v∈actual962NativeDomain x d n hn q):
 actual962SameX x d n S hn q (actual962Deck x d n hn q a v)=actual962SameX x d n S hn q v:=
 ((actual962_sameX_fibres x d n S hn q fixed v _ hv (actual962_deck_readback x d n hn q fixed a v hv).2).mpr ⟨a,rfl⟩).symm
#print axioms actual962_sameX_deck_invariant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
