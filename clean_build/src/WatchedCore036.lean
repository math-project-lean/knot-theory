import Watching036
import NativePacketAverage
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
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets

universe u v

open P038NativePacket
open NativeCompactCore
open NativeCompactTestStages
open GG29Construction
variable {M : Type u} [TopologicalSpace M] [T2Space M] (A : NativeAtlasData M)
  (L : NativeAtlasLaws A) (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] (R : NativeLinearTransport A F)

theorem watched_compatible (hl : TransportLaws A L F R)
    (ho : ∀ a, ContDiffOn ℝ ∞ (R.overlap a) (A.arrowDomain a))
    (s : ℕ → Core A F R) (f : RawFamily A F)
    (hf : Smooth A F f) (hw : ∀ i, watched (A.domain i) (fun k => (s k).val i) (f i)) :
    Compatible A F R f := by
  constructor
  · intro i k
    have hh := A.domain_open i
    have hm : MapsTo (A.deck i k) (A.domain i) (A.domain i) := fun _ hz => A.deck_mem i k _ hz
    have hi : LeftInvOn (A.deck i (-k)) (A.deck i k) (A.domain i) := by
      intro z hz
      rw [← A.deck_add i (-k) k z hz,neg_add_cancel,A.deck_zero i z hz]
    have hp := watch_pull (hw i) hh hh (A.deck i k) (A.deck i (-k)) hm hi
      (A.domain i) hh hm (A.deck_smooth i _)
    have hr := deckTransport_smooth A L F R hl ho i k
    have he := watch_identity (hw i) hp hh (fun z => R.deck i k z)
      (hr.clm_apply (hf i)).continuousOn
      ((hf i).continuousOn.comp (A.deck_smooth i k).continuousOn hm)
      (fun z _ => (R.deck i k z).continuous)
      (fun n z hz => ((core_compatible (s n)).1 i k z hz).symm)
    exact fun z hz => (he hz).symm
  · intro a
    have hm : MapsTo (A.arrow a) (A.arrowDomain a) (A.domain (A.targetChart a)) :=
      fun _ hz => A.arrow_mem a _ hz
    have hp := watch_pull (hw (A.targetChart a)) (A.domain_open _) (A.arrowDomain_open a)
      (A.arrow a) (A.arrow (L.inverse a)) hm (fun z hz => L.inverse_apply a z hz)
      (A.arrowDomain (L.inverse a)) (A.arrowDomain_open _) (fun _ hz => L.inverse_mem a _ hz)
      (A.arrow_smooth _)
    have hs := watch_mono (hw _) (A.arrowDomain_subset a)
    have he := watch_identity hs hp (A.arrowDomain_open a) (fun z => R.overlap a z)
      ((ho a).clm_apply ((hf _).mono (A.arrowDomain_subset a))).continuousOn
      ((hf _).continuousOn.comp (A.arrow_smooth a).continuousOn hm)
      (fun z _ => (R.overlap a z).continuous)
      (fun n z hz => ((core_compatible (s n)).2 a z hz).symm)
    exact fun z hz => (he hz).symm

#print axioms watched_compatible
end Knot036.Tail
end
