import FrameTransfer
import WeightedMass
import MetricSymbol
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9600
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Topology
namespace Knot036.Neck

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open Geometry.GG41Original Geometry.GG41Product
open P037ActualNative

private theorem boundary_dense_of_high {Y : Type*} [TopologicalSpace Y]
    (A : Set Y) (W : Set (Y × ℝ)) (hW : Dense W)
    (hoff : ∀ q ∈ W, 2 < q.2 → q.1 ∈ A) : Dense A := by
  intro y
  apply mem_closure_iff.mpr
  intro U hU hy
  let V : Set (Y × ℝ) := U ×ˢ Ioi (2 : ℝ)
  have hV : IsOpen V := hU.prod isOpen_Ioi
  have hY : (y,(3 : ℝ)) ∈ V := ⟨hy, by norm_num⟩
  obtain ⟨q,hqV,hqW⟩ := mem_closure_iff.mp (hW (y,3)) V hV hY
  exact ⟨q.1,hqV.1,hoff q hqW hqV.2⟩

private theorem fixed_clock_le {Y : Type*} [TopologicalSpace Y]
    (A : Set Y) (hA : Dense A) (f g : Y × ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (q : Y × ℝ)
    (h : ∀ y ∈ A, f (y,q.2) ≤ g (y,q.2)) : f q ≤ g q := by
  let a := fun y : Y => (y,q.2)
  have ha : Continuous a := continuous_id.prodMk continuous_const
  have hed : (f ∘ a) q.1 ≤ (g ∘ a) q.1 := ContinuousWithinAt.closure_le (hA q.1)
    (hf.comp ha).continuousAt.continuousWithinAt (hg.comp ha).continuousAt.continuousWithinAt h
  exact hed

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor)
  (E : UnitS3 × ℝ → ℝ) (e : Completion.Ambient d.disk → ℝ)
  (hE : Continuous E) (he : Continuous e)

local notation "physicalInclusion" => P043GlobalPhysicalEndIntegral.inclusion
local notation "physicalPoint" => P043OriginalPhysicalEndEnergy.physicalEndPoint

section Incoming

local notation "proj" => P043PhysicalCylinderProjection.Incoming.projection n
local notation "clamp" => P043GlobalIncomingOriginalEnergy.clampedPoint x d n S


include hS w hE he in
theorem incoming_regular_end
    (hPoint : ∀ q : IncomingCylinder, q ∈ P043OriginalIncomingCylinderTensor.active → 1 < q.2 →
      E ((proj) q) ≤ e ((clamp) q)) :
    ∀ p : UnitS3 × Completion.PositiveTime, 1 < p.2.val →
      E ((physicalInclusion) p) ≤ e ((physicalPoint) S false p) := by
  intro p hp
  let A : Set IncomingBoundary :=
    {y | (y,(3 : ℝ)) ∈ P043OriginalIncomingCylinderTensor.active}
  have hA : Dense A := by
    refine boundary_dense_of_high A (P043OriginalIncomingCylinderLocal.known x d n)
      (P043OriginalIncomingCylinderLocal.known_dense x d n S hS anchor hn w) ?_
    intro q hq hqt
    have hreg : incomingNativeSphereMap n q.1 ∉ range unknotRepresentative :=
      hq.resolve_left (not_lt_of_gt hqt)
    exact ⟨fun hy => hreg
      ((KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001.incomingNativeSphereMap_divisor_iff
        n q.1).mpr hy), (show (0 : ℝ) < 3 by norm_num)⟩
  obtain ⟨q,hq⟩ := P043PhysicalCylinderProjection.Incoming.projection_surjective n ((physicalInclusion) p)
  have hClock : q.2 = p.2.val := congrArg (fun z : UnitS3 × ℝ => z.2) hq
  have hTime : 1 < q.2 := hClock.symm ▸ hp
  have hPos : 0 < q.2 := (show (0 : ℝ) < 1 by norm_num).trans hTime
  have hRaw := fixed_clock_le A hA (E ∘ (proj)) (e ∘ (clamp))
    (hE.comp (P043PhysicalCylinderProjection.Incoming.projection_continuous n))
    (he.comp (P043GlobalIncomingOriginalEnergy.clampedPoint_continuous x d n S)) q
    (fun y hy => hPoint (y,q.2) ⟨hy.1,hPos⟩ hTime)
  let t : Completion.PositiveTime :=
    ⟨max 1 q.2, (show (0 : ℝ) < 1 by norm_num).trans_le (le_max_left _ _)⟩
  have hT : t = p.2 := Subtype.ext ((max_eq_right hTime.le).trans hClock)
  have hP : (((proj) q).1,t) = p :=
    Prod.ext (congrArg (fun z : UnitS3 × ℝ => z.1) hq) hT
  have hPhysical : (clamp) q = (physicalPoint) S false p := by
    k036_done congrArg ((physicalPoint) S false) hP
  k036_done (congrArg E hq).symm.trans_le (hRaw.trans_eq (congrArg e hPhysical))

#print axioms incoming_regular_end
end Incoming

section Outgoing

local notation "proj" => P043PhysicalCylinderProjection.Outgoing.projection x d n
local notation "clamp" => P043GlobalOutgoingOriginalEnergy.clampedPoint x d n S


include hS w hE he in
theorem outgoing_regular_end
    (hPoint : ∀ q : OutgoingCylinder x d n, q ∈ P043OriginalOutgoingCylinderTensor.active x d n → 1 < q.2 →
      E ((proj) q) ≤ e ((clamp) q)) :
    ∀ p : UnitS3 × Completion.PositiveTime, 1 < p.2.val →
      E ((physicalInclusion) p) ≤ e ((physicalPoint) S true p) := by
  intro p hp
  let A : Set (OutgoingBoundary x d n) :=
    {y | (y,(3 : ℝ)) ∈ P043OriginalOutgoingCylinderTensor.active x d n}
  have hA : Dense A := by
    refine boundary_dense_of_high A (P043OriginalOutgoingCylinderLocal.known x d n)
      (P043OriginalOutgoingCylinderLocal.known_dense x d n S hS anchor hn w) ?_
    intro q hq hqt
    exact ⟨hq.resolve_left (not_lt_of_gt hqt), (show (0 : ℝ) < 3 by norm_num)⟩
  obtain ⟨q,hq⟩ := P043PhysicalCylinderProjection.Outgoing.projection_surjective x d n ((physicalInclusion) p)
  have hClock : q.2 = p.2.val := congrArg (fun z : UnitS3 × ℝ => z.2) hq
  have hTime : 1 < q.2 := hClock.symm ▸ hp
  have hPos : 0 < q.2 := (show (0 : ℝ) < 1 by norm_num).trans hTime
  have hRaw := fixed_clock_le A hA (E ∘ (proj)) (e ∘ (clamp))
    (hE.comp (P043PhysicalCylinderProjection.Outgoing.projection_continuous x d n))
    (he.comp (P043GlobalOutgoingOriginalEnergy.clampedPoint_continuous x d n S)) q
    (fun y hy => hPoint (y,q.2) ⟨hy.1,hPos⟩ hTime)
  let t : Completion.PositiveTime :=
    ⟨max 1 q.2, (show (0 : ℝ) < 1 by norm_num).trans_le (le_max_left _ _)⟩
  have hT : t = p.2 := Subtype.ext ((max_eq_right hTime.le).trans hClock)
  have hP : (((proj) q).1,t) = p :=
    Prod.ext (congrArg (fun z : UnitS3 × ℝ => z.1) hq) hT
  have hPhysical : (clamp) q = (physicalPoint) S true p := by
    k036_done congrArg ((physicalPoint) S true) hP
  k036_done (congrArg E hq).symm.trans_le (hRaw.trans_eq (congrArg e hPhysical))

#print axioms outgoing_regular_end
end Outgoing


end Knot036.Neck
end
