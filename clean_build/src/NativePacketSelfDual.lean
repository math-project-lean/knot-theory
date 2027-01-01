import NativePacketStage

/-! The actual Hodge equation propagates from the original compact packet
to every full chart through the original overlap covariance. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacket
open NativeCompactTestStages
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable (A : NativeAtlasData M) (L : NativeAtlasLaws A)
variable (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
variable (B : NativeAdjointData A F) (R : NativeAlternatingTensorData A F B 2)
variable (H : NativeHodgeTwoData A F) (HL : NativeHodgeTwoLaws A F B R H)

include HL in
theorem typed_hodge {i j : A.Chart} (a : Arrow A i j) (x : A.Model) (hx : x ∈ a.dom)
    (v : NativeAlternating A.dimension 2 (F i)) :
    H.star j (a.map x) (a.hom R.toNativeLinearTransport x v) =
      a.hom R.toNativeLinearTransport x (H.star i x v) := by
  rcases a with ⟨a,ha,hb⟩
  cases ha
  cases hb
  exact HL.overlap a x hx v

include L HL in
theorem stage_selfDual_of_own (i : A.Chart) (K : Set A.Model) (hKU : K ⊆ A.domain i)
    (u : nativeChartStage R.toNativeLinearTransport i K)
    (hOwn : ∀ x, x ∈ A.domain i → H.star i x (u.val.val i x) = u.val.val i x) :
    u.val ∈ ActualNativeCores.selfDualSubmodule A F B R H := by
  intro j x hx
  by_cases hp : A.projection j x ∈ A.projection i '' K
  · obtain ⟨y,hy,hp⟩ := hp
    obtain ⟨a,ha,hb,hc,hd⟩ := L.lift_complete i j y x (hKU hy) hx hp
    let aa : Arrow A i j := ⟨a,ha,hb⟩
    have hu := core_typed_arrow A (fun k => NativeAlternating A.dimension 2 (F k))
      R.toNativeLinearTransport u.val aa y hc
    have hh := typed_hodge A F B R H HL aa y hc (u.val.val i y)
    change u.val.val j (A.arrow a y) = aa.hom R.toNativeLinearTransport y (u.val.val i y) at hu
    change H.star j (A.arrow a y) (aa.hom R.toNativeLinearTransport y (u.val.val i y)) =
      aa.hom R.toNativeLinearTransport y (H.star i y (u.val.val i y)) at hh
    rw [hd] at hu hh
    rw [hu,hh,hOwn y (hKU hy)]
  · rw [u.property.2 j x hx hp,map_zero]

include HL in
theorem average_selfDual (i : A.Chart) (f : A.Model → NativeAlternating A.dimension 2 (F i))
    (hf : ∀ z, z ∈ A.domain i → H.star i z (f z) = f z)
    (x : A.Model) (hx : x ∈ A.domain i) :
    H.star i x (average A (fun j => NativeAlternating A.dimension 2 (F j)) R.toNativeLinearTransport i f x) =
      average A (fun j => NativeAlternating A.dimension 2 (F j)) R.toNativeLinearTransport i f x := by
  classical
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  rw [average,if_pos hx]
  unfold averageRaw
  rw [map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _hg
  have h := HL.deck i (-g) (A.deck i g x) (A.deck_mem i g x hx) (f (A.deck i g x))
  rw [← A.deck_add i (-g) g x hx,neg_add_cancel,A.deck_zero i x hx,
    hf (A.deck i g x) (A.deck_mem i g x hx)] at h
  exact h

#print axioms stage_selfDual_of_own
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacket
