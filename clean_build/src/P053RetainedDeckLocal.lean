import P053RetainedDeckLocalGeometry
import P053RawPacketGlue

/-! The actual retained cyclic deck orbit supplies local deck uniqueness
through the full normal axis. Regular chart decks are the literal identity. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open P026GG28DeckLinear
namespace P053.RetainedPacket
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega)

variable [T2Space (Completion.Ambient d)]
theorem deck_local : P053RawPacket.DeckLocal (originalNativeAtlas S) := by
  intro i j a b z ha hb
  let P := a.val.change
  let Q := b.val.change
  let U : Set (Model 4) := Q.target ∩ Q.symm ⁻¹' P.source
  have oU : IsOpen U :=
    Q.continuousOn_symm.isOpen_inter_preimage Q.open_target P.open_source
  let f : Model 4 → Model 4 := P ∘ Q.symm
  have hf : ContDiffOn ℝ ∞ f U :=
    a.val.smooth.comp (b.val.smooth_inverse.mono inter_subset_left) (fun _ hw => hw.2)
  have targetQ : Q.target ⊆ originalNativeDomain S j := by
    rw [← b.target]
    exact b.val.target_subset
  have targetP : P.target ⊆ originalNativeDomain S j := by
    rw [← a.target]
    exact a.val.target_subset
  have source : U ⊆ originalNativeDomain S j := fun _ hw => targetQ hw.1
  have target : MapsTo f U (originalNativeDomain S j) := fun _ hw => targetP (P.map_source hw.2)
  have eq : ∀ w ∈ U, originalNativeProjection S j (f w) = originalNativeProjection S j w := by
    intro w hw
    have h1 := a.projection hw.2
    have h2 := b.projection (Q.map_target hw.1)
    change originalNativeProjection S j (P (Q.symm w)) = originalNativeProjection S i (Q.symm w) at h1
    change originalNativeProjection S j (Q (Q.symm w)) = originalNativeProjection S i (Q.symm w) at h2
    rw [Q.right_inv hw.1] at h2
    exact h1.trans h2.symm
  have hz : Q z ∈ U := by
    refine ⟨Q.map_source hb,?_⟩
    change Q.symm (Q z) ∈ P.source
    rwa [Q.left_inv hb]
  obtain ⟨g,near⟩ := chart_selfLift_local S j U oU f hf source target eq (Q z) hz
  refine ⟨g,?_⟩
  have pulled := near.comp_tendsto (Q.continuousAt hb)
  filter_upwards [pulled,Q.eventually_left_inverse hb] with w he hinv
  change P (Q.symm (Q w)) = originalNativeDeck S j g (Q w) at he
  rwa [hinv] at he

#print axioms deck_local
end P053.RetainedPacket
