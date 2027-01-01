import Family809RegularRange
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GG01 GG25Canonical

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)
open GG02
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) := originalNativeFilledAttachmentTopology x d S.completion
open SourceActualTwoCapDivisor001 SourceActualTwoCapComplement
local notation "G" => S.completion
local notation "R" => capAttachmentOriginalPiece x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion
local notation "J" => rightInclusion (actualTwoCapOverlap x d S.completion)

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809


abbrev Retained809Index :=
 (Σp:Completion.Surface d.disk,retained949Domain x d n S p) ⊕ R

def retained809Family : Retained809Index x d n S→Native949ChartData X
 | .inl q=>retained949Chart x d n hn S q.1 q.2
 | .inr q=>retained949RegularChart x d n S q

theorem retained809_family_hit (q:R):
 ∃i:Retained809Index x d n S,∃v∈(retained809Family x d n hn S i).domain,
 (retained809Family x d n hn S i).projection v=J q:=by
 rcases retained949_covered x d n hn S q with ⟨p,b,hb⟩|hr
 · exact ⟨.inl ⟨p,b⟩,b.val,b.property,(native949_extend_apply (retained949Map x d n S p) b b).trans hb⟩
 · let j:=retained949RegularCoordinate x d n S q
   have ht:J q∈j.target:=by rw [retained949_regular_range x d n S q];exact hr
   exact ⟨.inr q,j.symm _,j.map_target ht,j.right_inv ht⟩

def retained809Image (i:Retained809Index x d n S):Set X:=
 (retained809Family x d n hn S i).projection '' (retained809Family x d n hn S i).domain

theorem retained809_image_open (i:Retained809Index x d n S):IsOpen (retained809Image x d n hn S i):=
 (retained809Family x d n hn S i).projection_open _ (retained809Family x d n hn S i).domain_open (Subset.refl _)

/-- Finite subfamily on a compact subset of the actual retained piece image.
No assertion that the open retained piece itself is compact or covers all X. -/
theorem retained809_compact_finite (K:Set X) (hK:IsCompact K) (sub:K⊆range J):
 ∃t:Finset (Retained809Index x d n S),∀z∈K,∃i∈t,z∈retained809Image x d n hn S i:=by
 have cover:K⊆⋃i,retained809Image x d n hn S i:=by
   intro z hz
   obtain ⟨q,rfl⟩:=sub hz
   obtain ⟨i,v,hv,he⟩:=retained809_family_hit x d n hn S q
   exact mem_iUnion.mpr ⟨i,v,hv,he⟩
 obtain ⟨t,ht⟩:=hK.elim_finite_subcover (retained809Image x d n hn S) (retained809_image_open x d n hn S) cover
 refine ⟨t,?_⟩
 intro z hz
 obtain ⟨i,hi⟩:=mem_iUnion.mp (ht hz)
 obtain ⟨hmem,hzi⟩:=mem_iUnion.mp hi
 exact ⟨i,hmem,hzi⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
