import GeometryCutoffDeckPacket
import GeometryNativeProductTransport

/-! Linear splitting of one actual product packet into the scalar packet
and the same two-form packet with its proved self-duality property. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 160000
open Set Function
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P053.SelfDualPacketAssembly
open P038NativePacket
universe u v t
variable {M : Type u} [TopologicalSpace M]
  (A : NativeAtlasData M)
  (F0 : A.Chart → Type v) [∀ i, NormedAddCommGroup (F0 i)] [∀ i, NormedSpace ℝ (F0 i)]
  (F2 : A.Chart → Type v) [∀ i, NormedAddCommGroup (F2 i)] [∀ i, NormedSpace ℝ (F2 i)]
  (R0 : NativeLinearTransport A F0) (R2 : NativeLinearTransport A F2)
  {i : A.Chart} {K : Set A.Model}
  (Q : Submodule ℝ (compactPackets A F2 R2 i K))
  {X : Type t} [AddCommMonoid X] [Module ℝ X]
  (P : X →ₗ[ℝ] compactPackets A (fun j => F0 j × F2 j)
    (P038.NativeProductTransport.transport A F0 F2 R0 R2) i K)
  (hQ : ∀ f, P038.NativeProductTransport.packetSnd A F0 F2 R0 R2 i K (P f) ∈ Q)

def pair : X →ₗ[ℝ] (compactPackets A F0 R0 i K × Q) where
  toFun f := (P038.NativeProductTransport.packetFst A F0 F2 R0 R2 i K (P f),
    ⟨P038.NativeProductTransport.packetSnd A F0 F2 R0 R2 i K (P f),hQ f⟩)
  map_add' f g := by
    apply Prod.ext
    · apply Subtype.ext
      funext z
      exact congrArg Prod.fst (congrFun (congrArg Subtype.val (P.map_add f g)) z)
    · apply Subtype.ext
      apply Subtype.ext
      funext z
      exact congrArg Prod.snd (congrFun (congrArg Subtype.val (P.map_add f g)) z)
  map_smul' c f := by
    apply Prod.ext
    · apply Subtype.ext
      funext z
      exact congrArg Prod.fst (congrFun (congrArg Subtype.val (P.map_smul c f)) z)
    · apply Subtype.ext
      apply Subtype.ext
      funext z
      exact congrArg Prod.snd (congrFun (congrArg Subtype.val (P.map_smul c f)) z)

theorem pair_readback (f : X) (z : A.Model) :
    ((pair A F0 F2 R0 R2 Q P hQ f).1.val z,
      (pair A F0 F2 R0 R2 Q P hQ f).2.val.val z) = (P f).val z := rfl

#print axioms pair
#print axioms pair_readback
end P053.SelfDualPacketAssembly
