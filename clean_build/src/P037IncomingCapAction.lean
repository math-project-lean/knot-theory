import P037IncomingCapHeight
import P037FiniteDeckFromPeriod
import GG39bActualPositiveDeck

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function Filter Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG41 P037IncomingAuxiliary P037OriginalFlat GG39bActualDeck
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def nativeRotation (c : Circle) : ActualIncomingNativeCap x d ≃ₜ ActualIncomingNativeCap x d :=
  (radialHomeomorph x d).trans
    ((incomingMetricRotationIsometry c).toHomeomorph.trans (radialHomeomorph x d).symm)

theorem nativeRotation_radial (c : Circle) (p : ActualIncomingNativeCap x d) :
    radialHomeomorph x d (nativeRotation x d c p) =
      incomingMetricRotationIsometry c (radialHomeomorph x d p) :=
  (radialHomeomorph x d).apply_symm_apply _

theorem nativeRotation_cap (c : Circle) (a : incomingCapBall) :
    nativeRotation x d c (capPoint x d a) = capPoint x d (incomingMetricBallRotation c a) := by
  apply (radialHomeomorph x d).injective
  rw [nativeRotation_radial,radialHomeomorph_cap,radialHomeomorph_cap]
  rfl

def tailRotation (c : Circle) : ActualIncomingTail x d ≃ₜ ActualIncomingTail x d :=
  (incomingNativeSphereRotation c).prodCongr (Homeomorph.refl _)

theorem nativeRotation_tail (c : Circle) (q : ActualIncomingTail x d) :
    nativeRotation x d c (tailPoint x d q) = tailPoint x d (tailRotation x d c q) := by
  apply (radialHomeomorph x d).injective
  rw [nativeRotation_radial,radialHomeomorph_tail,radialHomeomorph_tail]
  change incomingMetricRotationIsometry c (tailRadius x d q • q.1.val) =
    tailRadius x d q • incomingMetricRotationIsometry c q.1.val
  exact map_smul _ _ _

theorem nativeRotation_height (c : Circle) (p : ActualIncomingNativeCap x d) :
    endHeight x d (nativeRotation x d c p) = endHeight x d p := by
  unfold endHeight
  rw [nativeRotation_radial,LinearIsometryEquiv.norm_map]

def positiveDeck (n : ℕ) : ActualIncomingNativeCap x d ≃ₜ ActualIncomingNativeCap x d :=
  nativeRotation x d (deckCircle n 1)

theorem positiveDeck_cap (n : ℕ) (a : incomingCapBall) :
    positiveDeck x d n (capPoint x d a) = capPoint x d (incomingMetricDeck n 1 a) :=
  nativeRotation_cap x d (deckCircle n 1) a

theorem positiveDeck_tail (n : ℕ) (q : ActualIncomingTail x d) :
    positiveDeck x d n (tailPoint x d q) =
      tailPoint x d (incomingPositive n q.1,q.2) :=
  nativeRotation_tail x d (deckCircle n 1) q

theorem tailRotation_period (n : ℕ) (hn : 0 < n) (q : ActualIncomingTail x d) :
    (tailRotation x d (deckCircle n 1))^[n] q = q := by
  apply Prod.ext
  · exact ((show Semiconj (Prod.fst : ActualIncomingTail x d → UnitS3)
        (tailRotation x d (deckCircle n 1)) (incomingPositive n) from fun _ => rfl).iterate_right
      n q).trans (incomingPositive_period n hn q.1)
  · have h := (show Semiconj (Prod.snd : ActualIncomingTail x d → outwardTime x d)
        (tailRotation x d (deckCircle n 1)) id from fun _ => rfl).iterate_right n q
    simpa using h

theorem positiveDeck_period (n : ℕ) (hn : 0 < n) (p : ActualIncomingNativeCap x d) :
    (positiveDeck x d n)^[n] p = p := by
  have hp : p ∈ range (capPoint x d) ∪ range (tailPoint x d) := by
    rw [cap_tail_cover]; trivial
  rcases hp with ⟨a,rfl⟩ | ⟨q,rfl⟩
  · have h : Semiconj (capPoint x d) (incomingMetricDeck n 1) (positiveDeck x d n) :=
      fun a => (positiveDeck_cap x d n a).symm
    rw [←h.iterate_right n a,incomingMetricDeck_period n hn a]
  · have h : Semiconj (tailPoint x d) (tailRotation x d (deckCircle n 1))
        (positiveDeck x d n) := fun q => (nativeRotation_tail x d (deckCircle n 1) q).symm
    rw [←h.iterate_right n q,tailRotation_period x d n hn q]

variable {n : ℕ} [NeZero n]

def finiteDeck (k : ZMod n) : ActualIncomingNativeCap x d ≃ₜ ActualIncomingNativeCap x d :=
  nativeFiniteDeck (positiveDeck x d n) k

theorem finiteDeck_zero (p : ActualIncomingNativeCap x d) : finiteDeck x d (0 : ZMod n) p = p :=
  nativeFiniteDeck_zero (positiveDeck x d n) p

theorem finiteDeck_add (k l : ZMod n) (p : ActualIncomingNativeCap x d) :
    finiteDeck x d (k+l) p = finiteDeck x d k (finiteDeck x d l p) :=
  nativeFiniteDeck_add (positiveDeck x d n) (positiveDeck_period x d n (NeZero.pos n)) k l p

/-- The genuine n-fold original branched physical projection on the whole
attached cap, including the full axis and original sphere cover. -/
def physicalProjection (n : ℕ) (p : ActualIncomingNativeCap x d) : ActualIncomingNativeCap x d :=
  (radialHomeomorph x d).symm (incomingNativeCover n (radialHomeomorph x d p))

theorem physicalProjection_radial (n : ℕ) (p : ActualIncomingNativeCap x d) :
    radialHomeomorph x d (physicalProjection x d n p) =
      incomingNativeCover n (radialHomeomorph x d p) :=
  (radialHomeomorph x d).apply_symm_apply _

theorem physicalProjection_continuous (n : ℕ) : Continuous (physicalProjection x d n) :=
  (radialHomeomorph x d).symm.continuous.comp
    ((incomingNativeCover_continuous n).comp (radialHomeomorph x d).continuous)

theorem physicalProjection_cap (n : ℕ) (a : incomingCapBall) :
    physicalProjection x d n (capPoint x d a) = capPoint x d (incomingNativeBallMap n a) := by
  apply (radialHomeomorph x d).injective
  rw [physicalProjection_radial,radialHomeomorph_cap,radialHomeomorph_cap]
  rfl

theorem physicalProjection_tail (n : ℕ) (q : ActualIncomingTail x d) :
    physicalProjection x d n (tailPoint x d q) =
      tailPoint x d (incomingNativeSphereMap n q.1,q.2) := by
  apply (radialHomeomorph x d).injective
  rw [physicalProjection_radial,radialHomeomorph_tail,radialHomeomorph_tail]
  change incomingNativeCover n (tailRadius x d q • q.1.val) =
    tailRadius x d q • incomingNativeCover n q.1.val
  exact incomingNativeCover_nonneg_smul n _ (tailRadius_pos x d q).le _

theorem physicalProjection_height (n : ℕ) (p : ActualIncomingNativeCap x d) :
    endHeight x d (physicalProjection x d n p) = endHeight x d p := by
  unfold endHeight
  rw [physicalProjection_radial,incomingNativeCover_norm]

theorem physicalProjection_positiveDeck (p : ActualIncomingNativeCap x d) :
    physicalProjection x d n (positiveDeck x d n p) = physicalProjection x d n p := by
  have hp : p ∈ range (capPoint x d) ∪ range (tailPoint x d) := by
    rw [cap_tail_cover]; trivial
  rcases hp with ⟨a,rfl⟩ | ⟨q,rfl⟩
  · rw [positiveDeck_cap,physicalProjection_cap,physicalProjection_cap,
      incomingMetricDeck_cover n (NeZero.pos n) 1]
  · rw [positiveDeck_tail,physicalProjection_tail,physicalProjection_tail,
      incomingPositive_projection n (NeZero.pos n)]

theorem physicalProjection_finiteDeck (k : ZMod n) (p : ActualIncomingNativeCap x d) :
    physicalProjection x d n (finiteDeck x d k p) = physicalProjection x d n p := by
  have h : Semiconj (physicalProjection x d n) (positiveDeck x d n) id :=
    physicalProjection_positiveDeck x d
  rw [finiteDeck,nativeFiniteDeck,nativeIterateHomeomorph_apply]
  simpa using h.iterate_right k.val p

#print axioms positiveDeck_period
#print axioms finiteDeck_add
#print axioms physicalProjection_cap
#print axioms physicalProjection_tail
#print axioms physicalProjection_finiteDeck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingGeometry
