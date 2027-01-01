import P053RawPacketAverage
import P053RawPacketInjectivity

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RawPacket
open NativeCompactTestStages P038NativePacket
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable (A : NativeAtlasData M) (L : AtlasLaws A)
variable (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable (R : NativeLinearTransport A F) (RL : TransportLaws A L F R)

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
    ⟨P053.RawPacket.packetRestriction_injective A F R L.lift_complete i K hK hKU,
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
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RawPacket
