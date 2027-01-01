import NativePacketStage

/-! Packet uniqueness uses only the original lift-completeness property.
No orientation, synthesis existence, operator equation or analytic bound is
needed. Actual raw-atlas callers must instantiate hLift with their existing
geometric lift-completeness theorem. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 500000
open Set Function
open scoped Topology ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactTestStages P038NativePacket

namespace P053.RawPacket
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (F : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (R : NativeLinearTransport A F)
  (hLift : ∀ i j x y, x ∈ A.domain i → y ∈ A.domain j →
    A.projection i x = A.projection j y →
      ∃ a, A.sourceChart a = i ∧ A.targetChart a = j ∧
        x ∈ A.arrowDomain a ∧ A.arrow a x = y)

include hLift in
theorem packetRestriction_injective (i : A.Chart) (K : Set A.Model) (hK : IsCompact K)
    (hKU : K ⊆ A.domain i) :
    Injective (P038NativePacket.packetRestriction A F R i K hK hKU) := by
  intro u v huv
  have own : u.val.val i = v.val.val i := congrArg Subtype.val huv
  apply Subtype.ext
  apply NativeCompactCore.ext_on
  intro j x hx
  by_cases hp : A.projection j x ∈ A.projection i '' K
  · obtain ⟨y,hy,hp⟩ := hp
    obtain ⟨a,ha,hb,hc,hd⟩ := hLift i j y x (hKU hy) hx hp
    let aa : Arrow A i j := ⟨a,ha,hb⟩
    have hu := P038NativePacket.core_typed_arrow A F R u.val aa y hc
    have hv := P038NativePacket.core_typed_arrow A F R v.val aa y hc
    change u.val.val j (A.arrow a y) = aa.hom R y (u.val.val i y) at hu
    change v.val.val j (A.arrow a y) = aa.hom R y (v.val.val i y) at hv
    rw [hd] at hu hv
    rw [hu,hv,own]
  · rw [u.property.2 j x hx hp,v.property.2 j x hx hp]

#print axioms packetRestriction_injective
end P053.RawPacket
