import NativePacketAverage

/-! The packet reconstruction is a linear inverse to restriction from the
literal original native compact stage. The compact support belongs to that
existing stage and no replacement section carrier is introduced. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacket
open NativeCompactTestStages
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable (A : NativeAtlasData M) (L : NativeAtlasLaws A)
variable (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable (R : NativeLinearTransport A F) (RL : GG29Construction.TransportLaws A L F R)

def compactPackets (i : A.Chart) (K : Set A.Model) : Submodule ℝ (A.Model → F i) where
  carrier := {v | ContDiff ℝ ∞ v ∧ (∀ x ∉ K, v x = 0) ∧
    ∀ g x, x ∈ A.domain i → v (A.deck i g x) = R.deck i g x (v x)}
  zero_mem' := ⟨contDiff_const,by intros; rfl,by intro g x hx; exact (map_zero _).symm⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1,?_,?_⟩
    · intro x hx
      change f x + g x = 0
      rw [hf.2.1 x hx,hg.2.1 x hx,add_zero]
    · intro h x hx
      change f (A.deck i h x) + g (A.deck i h x) = R.deck i h x (f x + g x)
      rw [map_add,hf.2.2 h x hx,hg.2.2 h x hx]
  smul_mem' := by
    intro c f hf
    refine ⟨contDiff_const.smul hf.1,?_,?_⟩
    · intro x hx
      change c • f x = 0
      rw [hf.2.1 x hx,smul_zero]
    · intro h x hx
      change c • f (A.deck i h x) = R.deck i h x (c • f x)
      rw [map_smul,hf.2.2 h x hx]

def packetRestriction (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i) :
    nativeChartStage R i K →ₗ[ℝ] compactPackets A F R i K where
  toFun u := ⟨u.val.val i,
    contDiff_of_compact_inside (A.domain_open i) hK hKU _ (u.val.property.1 i) u.property.1,
    u.property.1,fun g x hx => u.val.property.2.1.1 i g x hx⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem core_typed_arrow (u : NativeCompactCore.Core A F R) {i j : A.Chart}
    (a : Arrow A i j) (x : A.Model) (hx : x ∈ a.dom) :
    u.val j (a.map x) = a.hom R x (u.val i x) := by
  rcases a with ⟨a,ha,hb⟩
  cases ha
  cases hb
  exact u.property.2.1.2 a x hx

include L in
theorem packetRestriction_injective (i : A.Chart) (K : Set A.Model) (hK : IsCompact K)
    (hKU : K ⊆ A.domain i) : Injective (packetRestriction A F R i K hK hKU) := by
  intro u v huv
  have own : u.val.val i = v.val.val i := congrArg Subtype.val huv
  apply Subtype.ext
  apply NativeCompactCore.ext_on
  intro j x hx
  by_cases hp : A.projection j x ∈ A.projection i '' K
  · obtain ⟨y,hy,hp⟩ := hp
    obtain ⟨a,ha,hb,hc,hd⟩ := L.lift_complete i j y x (hKU hy) hx hp
    let aa : Arrow A i j := ⟨a,ha,hb⟩
    have hu := core_typed_arrow A F R u.val aa y hc
    have hv := core_typed_arrow A F R v.val aa y hc
    change u.val.val j (A.arrow a y) = aa.hom R y (u.val.val i y) at hu
    change v.val.val j (A.arrow a y) = aa.hom R y (v.val.val i y) at hv
    rw [hd] at hu hv
    rw [hu,hv,own]
  · rw [u.property.2 j x hx hp,v.property.2 j x hx hp]

variable (hGerm : GermLocal A F R) (hDeckLocal : DeckLocal A)
variable (hSmooth : ∀ a : A.Arrow, ContDiffOn ℝ ∞ (R.overlap a) (A.arrowDomain a))
include RL hGerm hDeckLocal hSmooth in
theorem packetRestriction_surjective (i : A.Chart) (K : Set A.Model) (hK : IsCompact K)
    (hKU : K ⊆ A.domain i) : Surjective (packetRestriction A F R i K hK hKU) := by
  intro v
  have hs : tsupport v.val ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (v.property.2.1 x hn)
  obtain ⟨u,hu,hsupp⟩ := exists_compactPacketCore A L F R RL hGerm hDeckLocal hSmooth
    i K hK hKU v.val v.property.1 hs v.property.2.2
  have hown : ∀ x ∉ K, u.val i x = 0 := by
    intro x hx
    rw [hu]
    exact v.property.2.1 x hx
  refine ⟨⟨u,hown,hsupp⟩,?_⟩
  apply Subtype.ext
  exact hu

def packetEquiv (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i) :
    nativeChartStage R i K ≃ₗ[ℝ] compactPackets A F R i K :=
  LinearEquiv.ofBijective (packetRestriction A F R i K hK hKU)
    ⟨packetRestriction_injective A L F R i K hK hKU,
      packetRestriction_surjective A L F R RL hGerm hDeckLocal hSmooth i K hK hKU⟩

def packetSynthesis (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i) :
    compactPackets A F R i K →ₗ[ℝ] nativeChartStage R i K :=
  (packetEquiv A L F R RL hGerm hDeckLocal hSmooth i K hK hKU).symm.toLinearMap

theorem packetSynthesis_readback (i : A.Chart) (K : Set A.Model) (hK : IsCompact K)
    (hKU : K ⊆ A.domain i) (v : compactPackets A F R i K) :
    (packetSynthesis A L F R RL hGerm hDeckLocal hSmooth i K hK hKU v).val.val i = v.val :=
  congrArg Subtype.val ((packetEquiv A L F R RL hGerm hDeckLocal hSmooth i K hK hKU).apply_symm_apply v)

theorem packetSynthesis_original (i : A.Chart) (K : Set A.Model) (hK : IsCompact K)
    (hKU : K ⊆ A.domain i) (u : nativeChartStage R i K) :
    packetSynthesis A L F R RL hGerm hDeckLocal hSmooth i K hK hKU
      (packetRestriction A F R i K hK hKU u) = u :=
  (packetEquiv A L F R RL hGerm hDeckLocal hSmooth i K hK hKU).symm_apply_apply u

#print axioms packetEquiv
#print axioms packetSynthesis_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacket
