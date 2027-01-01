import P015IncomingDeckOrientation
import P015IncomingNativeJets

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001
open GG01 GG02 GG25Canonical Window812

universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)}
  {p : Completion.Surface d.disk} {a : axisPlane}
  (N : P012IncomingSelection x d S p a)

/-- The same original selected positive deck operation is the original native sphere rotation
with unchanged raw product time, including the branch axis. -/
theorem incomingSelectedProduct_positive (q : axisBox a N.radius) :
    incomingSeamToProduct x d n (N.L (full779_positive n q)) =
      incomingNativeProductRotation x d (deckCircle n 1) (incomingSeamToProduct x d n (N.L q)) := by
  apply (incomingAttachmentCapPoint_isOpenEmbedding x d).injective
  rw [incomingSeamToProduct_cap,incomingNativeProductRotation_cap,incomingSeamToProduct_cap]
  exact incoming773LiftPoint_positive_deck x d n (N.L q) (N.L (full779_positive n q))
    (N.deck.1 q).1 (N.deck.1 q).2

/-- Every sheet iterate uses that same original positive generator. -/
theorem incomingSelectedProduct_deck_iterate (q : axisBox a N.radius) (j : ℕ) :
    incomingSeamToProduct x d n (N.L ((full779_positive n)^[j] q)) =
      (incomingNativeProductRotation x d (deckCircle n 1))^[j]
        (incomingSeamToProduct x d n (N.L q)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    rw [incomingSelectedProduct_positive,ih]

/-- The native product action has the original sheet period on the actual selected image. -/
theorem incomingSelectedProduct_deck_period (q : axisBox a N.radius) :
    (incomingNativeProductRotation x d (deckCircle n 1))^[n]
      (incomingSeamToProduct x d n (N.L q)) = incomingSeamToProduct x d n (N.L q) := by
  have h := incomingSelectedProduct_deck_iterate N q n
  rw [N.deck.2.2.1 q] at h
  exact h.symm

/-- Exact positive-deck correspondence between the actual two local native D5 charts.
The two source hypotheses are the literal domains of the chosen original charts. -/
theorem incomingD5ProductForward_positive (q₀ q₁ q : axisBox a N.radius)
    (h₀ : originalBoxPos q ∈ incomingD5SourceOpen N q₀)
    (h₁ : originalBoxPos (full779_positive n q) ∈ incomingD5SourceOpen N q₁) :
    incomingD5ProductForward N q₁ ⟨originalBoxPos (full779_positive n q),h₁⟩ =
      incomingNativeProductRotation x d (deckCircle n 1)
        (incomingD5ProductForward N q₀ ⟨originalBoxPos q,h₀⟩) := by
  rw [incomingD5ProductForward_original,incomingD5ProductForward_original]
  exact incomingSelectedProduct_positive N q

#print axioms incomingSelectedProduct_positive
#print axioms incomingSelectedProduct_deck_iterate
#print axioms incomingD5ProductForward_positive

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
