import GG40ActualOutgoingNativeProperHeight
import GG40ActualOutgoingSignedSmoothZero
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
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus


open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG41Original GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open SourcePositiveMetricGram
open Manifold
open scoped Manifold
open Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "NN" => ActualIncomingNativeCap x d
local notation "OO" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "π₁" => physicalProjection x d n
local notation "π₂" => outgoingNativeToPhysical x d n hn
local notation "c₁" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "c₂" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "μ₁" => P037IncomingMeasure.nativeMeasure x d n hn S hS
local notation "μ₂" => actualGG40NativeSeamMeasure x d n hn S anchor B
local notation "nu₁" => Measure.map (π₁) ((↑n : ENNReal)⁻¹ • (μ₁))
local notation "nu₂" => Measure.map (π₂) ((↑n : ENNReal)⁻¹ • (μ₂))

open SourceOpenCollarGluing
local notation "Yₒ" => OutgoingBoundary x d n
local notation "Tₒ" => (↥(gg40SignedTailTime B.gamma))
local notation "Sₒ" => actualGG40SignedTailPosting x d n hn S anchor B
local notation "Rₒ" => actualOutgoingNativeEndHeight x d n hn
local notation "Lₒ" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "Uₒ" => nativeAuxCapInterior x d n

include hn in
theorem boundary_compact : CompactSpace Yₒ := by
  letI := Geometry.GG41ProductMeasure.instCompactSpaceElemCapFilledCarrierActualBoundary_p015OriginalProductMeasure x d n hn
  exact (outgoingBoundaryHomeomorph x d n hn).compactSpace

theorem signed_height (q : Yₒ × Tₒ) : Rₒ (Sₒ q) = max 0 q.2.val := by
  unfold actualGG40SignedTailPosting
  rw [actualOutgoingNativeEndHeight_on_right]
  rfl

theorem in_signed (q : OO) (hq : 0 < Rₒ q) :
    ∃ u : Yₒ × Tₒ, 0 ≤ u.2.val ∧ Sₒ u = q := by
  have hp' : q ∈ Rₒ ⁻¹' Ioi (0:ℝ) := hq
  rw [actualOutgoingNativeEndHeight_superlevel x d n hn 0 le_rfl] at hp'
  obtain ⟨b,hb,rfl⟩ := hp'
  change 0 < b.2.val at hb
  exact ⟨(b.1,⟨b.2.val,(neg_lt_zero.mpr B.gamma_pos).trans hb⟩),hb.le,rfl⟩

theorem signed_negative (q : Yₒ × Tₒ) (h : q.2.val < 0) :
    ∃ a : ↥(Uₒ), Lₒ a = Sₒ q := by
  let z : Yₒ × ↥(gg40NegativeTime B.gamma) := (q.1,⟨q.2.val, q.2.property, h⟩)
  let a := actualGG40SignedNegativeCap x d n hn S anchor B z
  have ha : actualOutgoingNativeClosedCoreMap x d n hn a = Sₒ q :=
    actualGG40SignedNegativeCap_eq_gluedPoint x d n hn S anchor B z
  unfold actualOutgoingNativeClosedCoreMap at ha
  split at ha
  · rename_i hp
    exact ⟨⟨a,hp⟩,ha⟩
  · rename_i hp
    let b := originalActualNativeBoundaryPoint x d n a hp
    let t : Yₒ × Tₒ := (b,⟨0,neg_lt_zero.mpr B.gamma_pos⟩)
    have ht : Sₒ t = Sₒ q := ha
    have he := (actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor B).injective ht
    exact (h.ne (congrArg (fun u : Yₒ × Tₒ => u.2.val) he.symm)).elim

#print axioms boundary_compact
#print axioms signed_height
#print axioms in_signed
#print axioms signed_negative
end Knot036.Tail
end
