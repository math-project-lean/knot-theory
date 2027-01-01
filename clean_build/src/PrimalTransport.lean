import FastBound
import JetOutput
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
open KnotHolonomy.P007I13.GaugeTrace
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

def primal_field (i : A.Chart) (s : A.Model → NativeOrdered A.dimension 1 (V i))
    (z : A.Model) : NativeOrdered A.dimension 0 (V i) × NativeAlternating A.dimension 2 (V i) :=
  let p := Knot036.Cutoff.project g H i z (orderedCovariantTensor (Conn) i s z)
  ((continuousMultilinearCurryFin0 ℝ A.Model (V i)).symm p.1, p.2)

private theorem alternation_deck (i : A.Chart) (k : ZMod (A.order i))
    (z : A.Model) (hz : z ∈ A.domain i) (T : NativeOrdered A.dimension 2 (V i)) :
    realAlternationLinear A.dimension 2 (V i) (((RO) 2).deck i k z T) =
      (Ra).deck i k z (realAlternationLinear A.dimension 2 (V i) T) := by
  apply ContinuousAlternatingMap.ext
  intro a
  change ContinuousMultilinearMap.alternatization (((RO) 2).deck i k z T) a =
    (Ra).deck i k z (ContinuousMultilinearMap.alternatization T) a
  rw [(Ra).deck_apply i k z hz]
  simp only [ContinuousMultilinearMap.alternatization_apply_apply, map_sum, map_zsmul_unit,
    ((RO) 2).deck_apply i k z hz, Function.comp_def]

include AL in
theorem primal_transport (hH : NativeHodgeTwoLaws A V B (Ra) H)
    (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model) (hz : z ∈ A.domain i)
    (s t : A.Model → NativeOrdered A.dimension 1 (V i))
    (hs : ContDiffOn ℝ ∞ s (A.domain i)) (ht : ContDiffOn ℝ ∞ t (A.domain i))
    (hst : ∀ y ∈ A.domain i, t (A.deck i k y) = ((RO) 1).deck i k y (s y))
    (hCd : ∀ (w : A.Model) (a : V i), (B.deck i k) (C i z w a) =
      C i (A.deck i k z) (A.deckDerivative i k z w) (B.deck i k a)) :
    primal_field A V g C H i t (A.deck i k z) =
      (Rprod).deck i k z (primal_field A V g C H i s z) := by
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
  have hTrace := metricTrace_deck g ((RO) 2) i k z hz Ts
  have hAlt := alternation_deck A V B i k z hz Ts
  apply Prod.ext
  · change (continuousMultilinearCurryFin0 ℝ A.Model (V i)).symm
        (-metricTrace g i (A.deck i k z) Tt) =
      ((RO) 0).deck i k z
        ((continuousMultilinearCurryFin0 ℝ A.Model (V i)).symm (-metricTrace g i z Ts))
    apply ContinuousMultilinearMap.ext
    intro a
    rw [((RO) 0).deck_apply i k z hz]
    simp only [continuousMultilinearCurryFin0_symm_apply_apply]
    rw [hTensor, hTrace, map_neg]
  · change Real.sqrt 2 • nativeSelfDualProjection A V H i (A.deck i k z)
        (realAlternationLinear A.dimension 2 (V i) Tt) =
      (Ra).deck i k z (Real.sqrt 2 • nativeSelfDualProjection A V H i z
        (realAlternationLinear A.dimension 2 (V i) Ts))
    rw [hTensor, hAlt]
    simp only [nativeSelfDualProjection, map_smul, map_add, hH.deck i k z hz]

#print axioms primal_field
#print axioms primal_transport

end Knot036.Chart
