import P043RotationPhysicalCutoffCover
import P053N12CompactWeightCapCharts
import P043RotationCanonicalSection

/-! The two actual original cap SOURCE families, joined using their proved
disjoint physical images. The same g support is covered by these literal
full cap charts, including both ramification divisors. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapSources
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original
open Geometry.GG02.Outgoing809 Geometry.GG02.Reentry983
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open SourceActualCapAttachment SourceOpenCollarGluing
open P037OriginalSourceSections P026FullBundle P026FullFamilyGroupoid

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

abbrev Index := actual962FullPiece x d n ⊕ incomingCapBall

def index : Index x d n→ Normalized809Index x d n S
  | .inl q => .inl q
  | .inr q => .inr (.inl q)

theorem outgoing_incoming_false {hn : 0<n} {β : ℝ}
    {a : actual962FullPiece x d n} {b : incomingCapBall}
    (A : Arrow x d n S hn β (.inl a) (.inr (.inl b)))
    (z : E4) (hz : z∈A.base.source) : False :=
  GG28Construction.normalized_opposite_caps_ne x d n S hn β a b z (A.base z)
    (A.source hz) (A.target (A.base.map_source hz)) (A.projection z hz).symm

theorem incoming_outgoing_false {hn : 0<n} {β : ℝ}
    {a : incomingCapBall} {b : actual962FullPiece x d n}
    (A : Arrow x d n S hn β (.inr (.inl a)) (.inl b))
    (z : E4) (hz : z∈A.base.source) : False :=
  GG28Construction.normalized_opposite_caps_ne x d n S hn β b a (A.base z) z
    (A.target (A.base.map_source hz)) (A.source hz) (A.projection z hz)

variable {x d n S} {hn : 0<n} {β : ℝ} (D : Family x d n S hn β)
  (outgoing : SourceSection x d n S hn β D (actual962FullPiece x d n) Sum.inl)
  (incoming : SourceSection x d n S hn β D incomingCapBall (fun q=> Sum.inr (Sum.inl q)))

def union : SourceSection x d n S hn β D (Index x d n) (index x d n S) where
  scalar := Sum.elim outgoing.scalar incoming.scalar
  one := Sum.elim outgoing.one incoming.one
  two := Sum.elim outgoing.two incoming.two
  scalar_compatible := by
    intro i j A z hz
    cases i with
    | inl i => cases j with
      | inl j => exact outgoing.scalar_compatible i j A z hz
      | inr j => exact (outgoing_incoming_false x d n S A z hz).elim
    | inr i => cases j with
      | inl j => exact (incoming_outgoing_false x d n S A z hz).elim
      | inr j => exact incoming.scalar_compatible i j A z hz
  one_compatible := by
    intro i j A z hz v
    cases i with
    | inl i => cases j with
      | inl j => exact outgoing.one_compatible i j A z hz v
      | inr j => exact (outgoing_incoming_false x d n S A z hz).elim
    | inr i => cases j with
      | inl j => exact (incoming_outgoing_false x d n S A z hz).elim
      | inr j => exact incoming.one_compatible i j A z hz v
  two_compatible := by
    intro i j A z hz v
    cases i with
    | inl i => cases j with
      | inl j => exact outgoing.two_compatible i j A z hz v
      | inr j => exact (outgoing_incoming_false x d n S A z hz).elim
    | inr i => cases j with
      | inl j => exact (incoming_outgoing_false x d n S A z hz).elim
      | inr j => exact incoming.two_compatible i j A z hz v

theorem union_one_smooth
    (ho : ∀q,ContDiffOn ℝ ∞ (outgoing.one q)
      (normalized809Family x d n S hn β (.inl q)).domain)
    (hi : ∀q,ContDiffOn ℝ ∞ (incoming.one q)
      (normalized809Family x d n S hn β (.inr (.inl q))).domain)
    (i : Index x d n) :
    ContDiffOn ℝ ∞ ((union D outgoing incoming).one i)
      (normalized809Family x d n S hn β (index x d n S i)).domain := by
  cases i with
  | inl i => exact ho i
  | inr i => exact hi i

theorem union_scalar_smooth
    (ho : ∀q,ContDiffOn ℝ ∞ (outgoing.scalar q)
      (normalized809Family x d n S hn β (.inl q)).domain)
    (hi : ∀q,ContDiffOn ℝ ∞ (incoming.scalar q)
      (normalized809Family x d n S hn β (.inr (.inl q))).domain)
    (i : Index x d n) :
    ContDiffOn ℝ ∞ ((union D outgoing incoming).scalar i)
      (normalized809Family x d n S hn β (index x d n S i)).domain := by
  cases i with
  | inl i => exact ho i
  | inr i => exact hi i

theorem union_two_smooth
    (ho : ∀q,ContDiffOn ℝ ∞ (outgoing.two q)
      (normalized809Family x d n S hn β (.inl q)).domain)
    (hi : ∀q,ContDiffOn ℝ ∞ (incoming.two q)
      (normalized809Family x d n S hn β (.inr (.inl q))).domain)
    (i : Index x d n) :
    ContDiffOn ℝ ∞ ((union D outgoing incoming).two i)
      (normalized809Family x d n S hn β (index x d n S i)).domain := by
  cases i with
  | inl i => exact ho i
  | inr i => exact hi i

variable (x d n S) (hn : 0<n) [NeZero n] (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

theorem support_sourceDomain (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn B.D.charts.beta i).domain)
    (hp : (normalized809Family x d n S hn B.D.charts.beta i).projection z∈
      tsupport (P043RotationPhysicalCutoff.gC x d n S hn anchor B)) :
    z∈sourceDomain (hn:=hn) (β:=B.D.charts.beta) (index x d n S) i := by
  obtain ⟨p,hp⟩ := P043RotationPhysicalCutoff.g_support_in_cap x d n S hn anchor B _ hp
  obtain ⟨j,y,hj,hy,he⟩ := P043CompactWeight.cap_normalized_cover x d n hn S p B.D.charts.beta
  have hj' : ∃k : Index x d n,index x d n S k=j := by
    cases j with
    | inl q => exact ⟨.inl q,rfl⟩
    | inr j => cases j with
      | inl q => exact ⟨.inr q,rfl⟩
      | inr r => exact (hj r rfl).elim
  obtain ⟨k,rfl⟩ := hj'
  exact sourceDomain_of_source_point B.D.charts B.g B.sameD5
    (index x d n S) i z k y hz hy (he.trans hp).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapSources
