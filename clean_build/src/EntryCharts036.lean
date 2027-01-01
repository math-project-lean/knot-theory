import TamePrimitive036
import P037IncomingRadialDiffeomorph
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus


open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open P037NativeAtlas P037ActualNative P037OriginalFlat P037IncomingGeometry P037IncomingAuxiliary
open Geometry.GG41Original GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open SourcePositiveMetricGram
open Manifold
open scoped Manifold
open P037IncomingShort
open P037Postings
open Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
universe u

open SourceActualCapSphereRegularity SourceOpenCollarGluing
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (β : ℝ) (hb : 0 < β) (hw : β ≤ capAttachmentWidth x d)
local notation "NN" => ActualIncomingNativeCap x d
local notation "c₁" => P037IncomingShort.chartedSpace x d β hb hw
local notation "h₁" => P037IncomingShort.smoothManifold x d β hb hw
local notation "s₁" => shortTailPosting x d β hb hw
local notation "eu" => 𝓘(ℝ,Plane)
local notation "r₁" => endHeight x d

def entry_post : letI := c₁
    PartialDiffeomorph SphereTimeModel (eu) (↥(UnitS3) × ℝ) NN ∞ := by
  letI := c₁
  letI := h₁
  exact realCollar (U := shortTime β) (neg_lt_zero.mpr hb) (s₁)

local notation "e₁" => entry_post x d β hb hw

theorem entry_value (y : ↥(UnitS3)) (t : ℝ) (ht : -β < t) :
    e₁ (y,t) = shortTailPoint x d β hw (y,⟨t,ht⟩) := by
  letI := c₁
  letI := h₁
  let q : ShortTail β := (y,⟨t,ht⟩)
  exact (realCollar_value (U := shortTime β) (neg_lt_zero.mpr hb)
    (s₁) q).trans (shortTailPosting_value x d β hb hw q)

theorem entry_collared : letI := c₁
    collared (e₁) β (r₁) := by
  letI := c₁
  letI := h₁
  refine ⟨hb,?_,endHeight_continuous x d,endHeight_sublevel_compact x d 0,?_,?_⟩
  · exact realCollar_src (U := shortTime β) (neg_lt_zero.mpr hb)
      (s₁) (shortTailPosting_source x d β hb hw)
  · intro y t ht
    rw [entry_value x d β hb hw y t ht,shortTailPoint,endHeight_tail]
    rfl
  intro p hp
  obtain ⟨v,rfl⟩ := Quotient.exists_rep p
  rcases v with a | q
  · have ha : 0 < endHeight x d (capPoint x d a) := hp
    rw [endHeight_cap] at ha
    exact (lt_irrefl _ ha).elim
  change 0 < endHeight x d (tailPoint x d q) at hp
  rw [endHeight_tail] at hp
  have hq : 0 < q.2.val := (lt_max_iff.mp hp).resolve_left (lt_irrefl 0)
  exact ⟨q.1,q.2.val,hq.le,entry_value x d β hb hw _ _ ((neg_lt_zero.mpr hb).trans hq)⟩

theorem entry_primitive {k : ℕ} : letI := c₁; letI := h₁
    ∀ a : NForm NN (k+1), dForm a = 0 → tame_primitive (e₁) β a := by
  letI := c₁
  letI := h₁
  intro a ha
  exact collar_plane (e₁) (entry_collared x d β hb hw) (radialDiffeomorph x d β hb hw) a ha

#print axioms entry_post
#print axioms entry_value
#print axioms entry_collared
#print axioms entry_primitive
end Knot036.Tail
end
