import P053RawPacketLaws
import GeometryNativeProductTransport
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function
open scoped Topology ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P053.RawProductTransport
open P038.NativeProductTransport
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (AL : P053RawPacket.AtlasLaws A)
  (F G : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
  (R : NativeLinearTransport A F) (S : NativeLinearTransport A G)
def laws (RL : P053RawPacket.TransportLaws A AL F R)
    (SL : P053RawPacket.TransportLaws A AL G S) :
    P053RawPacket.TransportLaws A AL (fun i => F i × G i) (transport A F G R S) where
  identity := by
    intro i x hx p
    apply Prod.ext
    · simpa only [transport,ContinuousLinearMap.coe_prodMap',Prod.map,cast_fst] using RL.identity i x hx p.1
    · simpa only [transport,ContinuousLinearMap.coe_prodMap',Prod.map,cast_snd] using SL.identity i x hx p.2
  inverse := by
    intro a x hx p
    apply Prod.ext
    · simpa only [transport,ContinuousLinearMap.coe_prodMap',Prod.map,cast_fst] using RL.inverse a x hx p.1
    · simpa only [transport,ContinuousLinearMap.coe_prodMap',Prod.map,cast_snd] using SL.inverse a x hx p.2
  compose := by
    intro a b h x hx hy p
    apply Prod.ext
    · simpa only [transport,ContinuousLinearMap.coe_prodMap',Prod.map,cast_fst] using RL.compose a b h x hx hy p.1
    · simpa only [transport,ContinuousLinearMap.coe_prodMap',Prod.map,cast_snd] using SL.compose a b h x hx hy p.2
  deckArrow := by
    intro i k x hx p
    apply Prod.ext
    · simpa only [transport,ContinuousLinearMap.coe_prodMap',Prod.map,cast_fst] using RL.deckArrow i k x hx p.1
    · simpa only [transport,ContinuousLinearMap.coe_prodMap',Prod.map,cast_snd] using SL.deckArrow i k x hx p.2
  deck_zero := by
    intro i x hx p
    exact Prod.ext (RL.deck_zero i x hx p.1) (SL.deck_zero i x hx p.2)
  deck_add := by
    intro i k l x hx p
    exact Prod.ext (RL.deck_add i k l x hx p.1) (SL.deck_add i k l x hx p.2)


#print axioms laws
end P053.RawProductTransport
