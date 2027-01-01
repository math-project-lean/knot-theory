import NativePacketSelfDual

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
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P053.RawPacket
open P038NativePacket
open NativeCompactTestStages
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable (A : NativeAtlasData M) (hLift : ∀ i j x y, x ∈ A.domain i → y ∈ A.domain j →
    A.projection i x = A.projection j y →
      ∃ a, A.sourceChart a = i ∧ A.targetChart a = j ∧
        x ∈ A.arrowDomain a ∧ A.arrow a x = y)
variable (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
variable (B : NativeAdjointData A F) (R : NativeAlternatingTensorData A F B 2)
variable (H : NativeHodgeTwoData A F) (HL : NativeHodgeTwoLaws A F B R H)

include hLift HL in
theorem stage_selfDual_of_own (i : A.Chart) (K : Set A.Model) (hKU : K ⊆ A.domain i)
    (u : nativeChartStage R.toNativeLinearTransport i K)
    (hOwn : ∀ x, x ∈ A.domain i → H.star i x (u.val.val i x) = u.val.val i x) :
    u.val ∈ ActualNativeCores.selfDualSubmodule A F B R H := by
  intro j x hx
  by_cases hp : A.projection j x ∈ A.projection i '' K
  · obtain ⟨y,hy,hp⟩ := hp
    obtain ⟨a,ha,hb,hc,hd⟩ := hLift i j y x (hKU hy) hx hp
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


#print axioms stage_selfDual_of_own
end P053.RawPacket
