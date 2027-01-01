import P026GG29TensorData
import NativePacketSelfDual
import NeutralJet036
import NativePacketAlternating

noncomputable section
open Set
open Function
open Filter
open Topology
open MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace Knot036.Trivial
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
open GG29Construction
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 11500
universe u v
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)
local notation "C" => Geometry.GG37.nativeColour A V B

open P038NativePacket
open NativeCompactTestStages

theorem neutral_germ : GermLocal A V (colourTransport A V (neutral B)) := by
  intro i j a b x hx hy he
  apply ContinuousLinearMap.ext
  intro v
  rw [P038NativePacket.Arrow.hom_apply,P038NativePacket.Arrow.hom_apply]
  apply ((C) j).injective
  rw [colour_cast,colour_cast]
  change (C) _ (transfer B _ _ (nativeFibreCast V _ v)) =
    (C) _ (transfer B _ _ (nativeFibreCast V _ v))
  rw [colour_read,colour_read,colour_cast,colour_cast]

theorem post_stage [T2Space M] (L : NativeAtlasLaws A) (F : A.Chart → Type v)
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (R : NativeLinearTransport A F) (hR : TransportLaws A L F R)
    (hG : GermLocal A F R) (hl : DeckLocal A)
    (hs : ∀ a, ContDiffOn ℝ ∞ (R.overlap a) (A.arrowDomain a))
    (i : A.Chart) (K : Set A.Model) (hc : IsCompact K) (hu : K ⊆ A.domain i)
    (hk : ∀ g, A.deck i g '' K = K)
    (f : A.Model → F i) (hf : ContDiff ℝ ∞ f) (h0 : ∀ z ∉ K, f z = 0) :
    ∃ s : nativeChartStage R i K, s.val.val i = average A F R i f := by
  have hsm := average_contDiff A L F R hR hs i K hc hu hk f hf h0
  have hz := average_zeroOutside A F R i K hk f h0
  have ht : tsupport (average A F R i f) ⊆ K := by
    refine closure_minimal (fun z hn => ?_) hc.isClosed
    exact by_contra (fun hh => hn (hz z hh))
  obtain ⟨s, he, off⟩ := exists_compactPacketCore A L F R hR hG hl hs i K hc hu
    (average A F R i f) hsm ht (average_deck A L F R hR i f)
  have h0' : ∀ z ∉ K, s.val i z = 0 := by rw [he]; exact hz
  exact ⟨⟨s,h0',off⟩,he⟩

variable [T2Space M]

theorem post_ordered (L : NativeAtlasLaws A) (hl : DeckLocal A)
    (q : ℕ) (i : A.Chart) (K : Set A.Model) (hc : IsCompact K) (hu : K ⊆ A.domain i)
    (hk : ∀ g, A.deck i g '' K = K)
    (f : A.Model → NativeOrdered A.dimension q (V i)) (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ z ∉ K, f z = 0) :
    let R := (orderedData A V (neutral B) q).toNativeLinearTransport
    ∃ s : nativeChartStage R i K, s.val.val i =
      average A (fun j => NativeOrdered A.dimension q (V j)) R i f := by
  let T := TensorData.ofNative A L V (neutral B) (neutral_laws B L)
  k036_done post_stage L (fun j => NativeOrdered A.dimension q (V j))
    (T.ordered q).toNativeLinearTransport (T.ordered_laws q)
    (ordered_germ_of_colour A V (neutral B) (neutral_germ B) q) hl
    (ordered_overlap_smooth A V (neutral B) q) i K hc hu hk f hf h0

theorem post_sd (L : NativeAtlasLaws A) (hl : DeckLocal A)
    (H : NativeHodgeTwoData A V)
    (hH : NativeHodgeTwoLaws A V (neutral B) (alternatingData A V (neutral B) 2) H)
    (i : A.Chart) (K : Set A.Model) (hc : IsCompact K) (hu : K ⊆ A.domain i)
    (hk : ∀ g, A.deck i g '' K = K)
    (f : A.Model → NativeAlternating A.dimension 2 (V i)) (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ z ∉ K, f z = 0) (hd : ∀ z ∈ A.domain i, H.star i z (f z) = f z) :
    let R := alternatingData A V (neutral B) 2
    ∃ s : nativeChartStage R.toNativeLinearTransport i K,
      s.val ∈ ActualNativeCores.selfDualSubmodule A V (neutral B) R H ∧
      s.val.val i = average A (fun j => NativeAlternating A.dimension 2 (V j))
        R.toNativeLinearTransport i f := by
  let T := TensorData.ofNative A L V (neutral B) (neutral_laws B L)
  let R := alternatingData A V (neutral B) 2
  obtain ⟨s,h⟩ := post_stage L (fun j => NativeAlternating A.dimension 2 (V j))
    R.toNativeLinearTransport (T.alternating_laws 2)
    (alternating_germ_of_colour A V (neutral B) (neutral_germ B) 2) hl
    (alternating_two_overlap_smooth A V (neutral B)) i K hc hu hk f hf h0
  refine ⟨s,stage_selfDual_of_own A L V (neutral B) R H hH i K hu s ?_,h⟩
  intro z hz
  rw [h]
  exact average_selfDual A V (neutral B) R H hH i f hd z hz
#print axioms neutral_germ
#print axioms post_stage
#print axioms post_ordered
#print axioms post_sd
end Knot036.Trivial
end
