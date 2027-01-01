import P053DeckAdjointAverage
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

open scoped ContDiff BigOperators

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeInvariantSmoothing

universe u v

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (AL : NativeAtlasLaws A)
  (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (g : NativeMetricData A)
  (C : ∀ i, A.Model → A.Model →L[ℝ] V i →L[ℝ] V i)
  (H : NativeHodgeTwoData A V)

local notation "RO" => GG29Construction.orderedData A V B
local notation "Ra" => GG29Construction.alternatingData A V B 2
local notation "Rprod" => _root_.P038.NativeProductTransport.transport A
  (fun j => NativeOrdered A.dimension 0 (V j)) (fun j => NativeAlternating A.dimension 2 (V j))
  ((RO) 0).toNativeLinearTransport (Ra).toNativeLinearTransport
local notation "Conn" => P053.DeckConnection.actualConnection A V g C


open P053.DeckReconstruction

include AL in
theorem covariant_deck_slot (hB : NativeAdjointLaws A AL V B)
    (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model) (hz : z ∈ A.domain i)
    (s t : A.Model → NativeOrdered A.dimension 1 (V i))
    (hs : ContDiffOn ℝ ∞ s (A.domain i)) (ht : ContDiffOn ℝ ∞ t (A.domain i))
    (hst : ∀ y ∈ A.domain i, t (A.deck i k y) = ((RO) 1).deck i k y (s y))
    (hCd : ∀ (w : A.Model) (a : V i), (B.deck i k) (C i z w a) =
      C i (A.deck i k z) (A.deckDerivative i k z w) (B.deck i k a)) :

    ∀ v : A.Model,
    (orderedCovariantTensor (Conn) i s z).curryLeft v =
      ((RO) 1).deck i (-k) (A.deck i k z)
        ((orderedCovariantTensor (Conn) i t (A.deck i k z)).curryLeft (A.deckDerivative i k z v)) := by
  let Ts := orderedCovariantTensor (Conn) i s z
  let Tt := orderedCovariantTensor (Conn) i t (A.deck i k z)
  have hRead (y : A.Model) (hy : y ∈ A.domain i) (a : Fin 1 → A.Model) :
      t (A.deck i k y) (fun j => A.deckDerivative i k y (a j)) = B.deck i k (s y a) := by
    rw [hst y hy, ((RO) 1).deck_apply i k y hy]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  have hd := P053.DeckConnection.derivative_deck_two A AL V B g C
    i k z hz s t hs ht hRead hCd
  have hTensor : Tt = ((RO) 2).deck i k z Ts := by
    apply ContinuousMultilinearMap.ext
    intro a
    rw [((RO) 2).deck_apply i k z hz]
    have hSlots : (fun j => A.deckDerivative i k z ((A.deckDerivative i k z).symm (a j))) = a :=
      funext fun j => (A.deckDerivative i k z).apply_symm_apply (a j)
    have hd' := hd (fun j => (A.deckDerivative i k z).symm (a j))
    rw [hSlots] at hd'
    simpa only [Tt, Ts, P053.DeckConnection.covariant_is_operator] using hd'

  intro v
  let R := ((RO) 1).toNativeLinearTransport
  have hrv : Tt.curryLeft (A.deckDerivative i k z v) =
      R.deck i k z (Ts.curryLeft v) := by
    apply ContinuousMultilinearMap.ext
    intro a
    change Tt (Fin.cons (A.deckDerivative i k z v) a) = ((RO) 1).deck i k z (Ts.curryLeft v) a
    rw [hTensor, ((RO) 2).deck_apply i k z hz, ((RO) 1).deck_apply i k z hz]
    apply congrArg (B.deck i k)
    apply congrArg Ts
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (A.deckDerivative i k z).symm_apply_apply v
    · rfl
  change Ts.curryLeft v = R.deck i (-k) (A.deck i k z) (Tt.curryLeft (A.deckDerivative i k z v))
  rw [hrv]
  exact (backward_forward A AL (fun j => NativeOrdered A.dimension 1 (V j)) R
    (GG29Construction.orderedLaws A AL V B hB 1) i k z hz _).symm

#print axioms covariant_deck_slot

end Knot036.Chart
end
