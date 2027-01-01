import GG39bActualCoarseBoundary
import P037ActualProductDeckCoordinates
/-! The two literal physical cylinder quotients. Their native cover
boundaries stay distinct. The coarse maps, physical boundary measures and
finite orbit laws are exactly the preserved original GG39b/GG41 objects. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Set Function Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043PhysicalCylinderProjection
open P037OriginalFlat P037ActualNative P037ActualProductDeck
open GG39bActualDeck GG39bBoundaryDescent GG39bCoarseBoundary
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41IncomingMeasure
open Geometry.GG41OutgoingPhysicalMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceFiniteCoverQuotientMeasure
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingBallNative001

section FiniteIterate
variable {M : Type*} [TopologicalSpace M] (f : M ≃ₜ M) (n : ℕ) [NeZero n]
  (period : ∀ p, f^[n] p=p)

include period in
theorem finiteDeck_natCast (j : ℕ) (p : M) :
    nativeFiniteDeck f (j : ZMod n) p=f^[j] p := by
  rw [nativeFiniteDeck,nativeIterateHomeomorph_apply,ZMod.val_natCast]
  exact (show Function.IsPeriodicPt (f : M → M) n p from period p).iterate_mod_apply j
end FiniteIterate

namespace Incoming
variable (n : ℕ) [NeZero n]

/-- Literal original incoming physical boundary map, with the same real time. -/
def projection : IncomingCylinder → UnitS3 × ℝ := Prod.map (incomingNativeSphereMap n) id

theorem projection_continuous : Continuous (projection n) :=
  (incomingNativeSphereMap n).continuous.prodMap continuous_id

theorem projection_open : IsOpenMap (projection n) :=
  (GG39bCoarseBoundary.incomingOpen n (NeZero.pos n)).prodMap (Homeomorph.refl ℝ).isOpenMap

theorem projection_surjective : Surjective (projection n) := by
  intro p
  obtain ⟨y,hy⟩ := incomingNativeSphereMap_surjective n (NeZero.pos n) p.1
  exact ⟨(y,p.2),Prod.ext hy rfl⟩

theorem boundary_projection_deck (k : ZMod n) (y : IncomingBoundary) :
    incomingNativeSphereMap n (incomingBoundaryAction n k y)=incomingNativeSphereMap n y := by
  have h : Semiconj (incomingNativeSphereMap n) (incomingBoundaryPositive n) id :=
    incomingPositive_projection n (NeZero.pos n)
  change incomingNativeSphereMap n (nativeIterateHomeomorph (incomingBoundaryPositive n) k.val y)=_
  rw [nativeIterateHomeomorph_apply]
  simpa using h.iterate_right k.val y

theorem projection_deck (k : ZMod n) (p : IncomingCylinder) :
    projection n (incomingCylinderFiniteDiffeomorph n k p)=projection n p := by
  rw [incomingCylinder_action]
  exact Prod.ext (boundary_projection_deck n k p.1) rfl

theorem projection_fibres (p q : IncomingCylinder) :
    projection n p=projection n q ↔ ∃ k : ZMod n,incomingCylinderFiniteDiffeomorph n k p=q := by
  constructor
  · intro h
    have hb : incomingNativeSphereMap n q.1=incomingNativeSphereMap n p.1 :=
      (congrArg Prod.fst h).symm
    have ht := congrArg (fun r : UnitS3×ℝ => r.2) h
    change p.2=q.2 at ht
    obtain ⟨j,hj⟩ := incomingProjection_fibre n (NeZero.pos n) q.1 p.1 hb
    refine ⟨(j : ZMod n),?_⟩
    rw [incomingCylinder_action]
    apply Prod.ext
    · change nativeFiniteDeck (incomingBoundaryPositive n) (j : ZMod n) p.1=q.1
      rw [finiteDeck_natCast (incomingBoundaryPositive n) n
        (incomingPositive_period n (NeZero.pos n)) j p.1]
      exact hj
    · exact ht
  · rintro ⟨k,rfl⟩
    exact (projection_deck n k p).symm

theorem action_zero (p : IncomingCylinder) : incomingCylinderFiniteDiffeomorph n 0 p=p :=
  nativeFiniteDeck_zero (incomingCylinderPositive n) p

theorem action_add (k l : ZMod n) (p : IncomingCylinder) :
    incomingCylinderFiniteDiffeomorph n (k+l) p=
      incomingCylinderFiniteDiffeomorph n k (incomingCylinderFiniteDiffeomorph n l p) :=
  nativeFiniteDeck_add (incomingCylinderPositive n)
    (incomingCylinderPositive_period n (NeZero.pos n)) k l p

theorem clock_readback (p : IncomingCylinder) : (projection n p).2=p.2 := rfl
end Incoming

namespace Outgoing
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

def projection : OutgoingCylinder x d n → UnitS3 × ℝ :=
  Prod.map (GG39bBoundaryDescent.outgoingProjection x d n) id

theorem projection_continuous : Continuous (projection x d n) :=
  (GG39bBoundaryDescent.outgoingProjection_continuous x d n).prodMap continuous_id

include hn in
theorem projection_open : IsOpenMap (projection x d n) :=
  (GG39bCoarseBoundary.outgoingOpen n hn x d).prodMap (Homeomorph.refl ℝ).isOpenMap

theorem projection_surjective : Surjective (projection x d n) := by
  intro p
  obtain ⟨y,hy⟩ := GG39bBoundaryDescent.outgoingProjection_surjective x d n p.1
  exact ⟨(y,p.2),Prod.ext hy rfl⟩

theorem boundary_projection_deck (k : ZMod n) (y : OutgoingBoundary x d n) :
    GG39bBoundaryDescent.outgoingProjection x d n (outgoingBoundaryAction n x d hn k y)=
      GG39bBoundaryDescent.outgoingProjection x d n y := by
  have h : Semiconj (GG39bBoundaryDescent.outgoingProjection x d n)
      (outgoingBoundaryPositive x d n hn) id := fun _ => rfl
  change GG39bBoundaryDescent.outgoingProjection x d n
    (nativeIterateHomeomorph (outgoingBoundaryPositive x d n hn) k.val y)=_
  rw [nativeIterateHomeomorph_apply]
  simpa using h.iterate_right k.val y

theorem projection_deck (k : ZMod n) (p : OutgoingCylinder x d n) :
    projection x d n (outgoingCylinderFiniteDiffeomorph x d n hn k p)=projection x d n p := by
  rw [outgoingCylinder_action]
  exact Prod.ext (boundary_projection_deck x d n hn k p.1) rfl

theorem projection_fibres (p q : OutgoingCylinder x d n) :
    projection x d n p=projection x d n q ↔
      ∃ k : ZMod n,outgoingCylinderFiniteDiffeomorph x d n hn k p=q := by
  constructor
  · intro h
    have hb : GG39bBoundaryDescent.outgoingProjection x d n q.1=
        GG39bBoundaryDescent.outgoingProjection x d n p.1 := (congrArg Prod.fst h).symm
    have ht := congrArg (fun r : UnitS3×ℝ => r.2) h
    change p.2=q.2 at ht
    obtain ⟨j,hj⟩ := GG39bBoundaryDescent.outgoingProjection_fibre x d n hn q.1 p.1 hb
    refine ⟨(j : ZMod n),?_⟩
    rw [outgoingCylinder_action]
    apply Prod.ext
    · change nativeFiniteDeck (outgoingBoundaryPositive x d n hn) (j : ZMod n) p.1=q.1
      rw [finiteDeck_natCast (outgoingBoundaryPositive x d n hn) n
        (outgoingPositive_period x d n hn) j p.1]
      exact hj
    · exact ht
  · rintro ⟨k,rfl⟩
    exact (projection_deck x d n hn k p).symm

theorem action_zero (p : OutgoingCylinder x d n) :
    outgoingCylinderFiniteDiffeomorph x d n hn 0 p=p :=
  nativeFiniteDeck_zero (outgoingCylinderPositive x d n hn) p

theorem action_add (k l : ZMod n) (p : OutgoingCylinder x d n) :
    outgoingCylinderFiniteDiffeomorph x d n hn (k+l) p=
      outgoingCylinderFiniteDiffeomorph x d n hn k
        (outgoingCylinderFiniteDiffeomorph x d n hn l p) :=
  nativeFiniteDeck_add (outgoingCylinderPositive x d n hn)
    (outgoingCylinderPositive_period x d n hn) k l p

theorem clock_readback (p : OutgoingCylinder x d n) : (projection x d n p).2=p.2 := rfl
end Outgoing

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043PhysicalCylinderProjection
