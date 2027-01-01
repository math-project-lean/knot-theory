import P053E29RawOriginalNativePhysicalCore

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix
namespace P053.N12RawDensityDeckRead
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativePhysicalCore
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

theorem nativeTangent_deck_value (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) (z : OriginalNativeOffAxis S i) (v : Model 4) :
    originalNativeTangent S i (originalNativeDeckPoint S i g z)
      (originalNativeDeck S i g v) = originalNativeTangent S i z v := by
  cases i with
  | inr q => rfl
  | inl p =>
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective g
    let zs : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart :=
      ⟨z.val,z.property⟩
    let w := originalNativeDeckPoint S (Sum.inl p) (k : ZMod nu) z
    let ws : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart :=
      ⟨w.val,w.property⟩
    have hw : ws.val = ASDAdjoint.deckCoordinates nu k zs.val :=
      originalNativeDeckLinear_intCast nu k z.val
    have h := originalDeck_coverTangent S.bundle (S.atlas.charts p) k zs ws hw v
    simp only [originalComplementTangent_transport] at h
    change ASDAdjoint.coverTangent nu (S.atlas.charts p).chart ws
      (originalNativeDeckLinear nu (k : ZMod nu) v) =
      ASDAdjoint.coverTangent nu (S.atlas.charts p).chart zs v
    rw [originalNativeDeckLinear_intCast, ← originalDeckLinearMap_apply]
    exact h.symm

theorem nativeRead_deck {r : ℕ} (T : ASDAdjoint.CovariantTensor S.bundle r)
    (i : OriginalNativeChart S) (g : ZMod (originalNativeOrder S i))
    (z : OriginalNativeOffAxis S i) (v : Fin r → Model 4) :
    nativeRead S T i (originalNativeDeckPoint S i g z)
      (fun j => originalNativeDeck S i g (v j)) =
      originalNativeColourDeck S i g (nativeRead S T i z v) := by
  let w := originalNativeDeckPoint S i g z
  have hb := originalNativeDeckPoint_base S i g z
  have ht : (fun j => originalNativeTangent S i w (originalNativeDeck S i g (v j))) =
      (fun j => originalNativeTangent S i z (v j)) := by
    funext j
    exact nativeTangent_deck_value S i g z (v j)
  unfold nativeRead
  rw [ht]
  rw [← tensor_value_transport S T hb.symm]
  exact originalNativeColourDeck_actual S i g z
    (T (originalNativePoint S i z) (fun j => originalNativeTangent S i z (v j)))


theorem eqOn_of_nativeOffAxis {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (i : OriginalNativeChart S) (f g : Model 4 → Y)
    (hf : ContinuousOn f ((originalNativeAtlas S).domain i))
    (hg : ContinuousOn g ((originalNativeAtlas S).domain i))
    (hfg : ∀ z : OriginalNativeOffAxis S i, f z.val = g z.val) :
    Set.EqOn f g ((originalNativeAtlas S).domain i) := by
  have he : Set.EqOn f g
      (((originalNativeAtlas S).domain i) ∩ originalNativeOffAxisSet S i) :=
    fun x hx => hfg ⟨x,hx.2⟩
  exact he.of_subset_closure hf hg Set.inter_subset_left
    (originalNativeOpenSource_subset_closure_offAxis S i
      ((originalNativeAtlas S).domain_open i) (fun _ hx => hx))


#print axioms eqOn_of_nativeOffAxis
#print axioms nativeTangent_deck_value
#print axioms nativeRead_deck
end P053.N12RawDensityDeckRead
