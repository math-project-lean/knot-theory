import P053E29OriginalQuotientAtlas
import Mathlib.Topology.Maps.Proper.Basic

/-! Properness is derived from the original finite orbit fibres. No
properness or support-transport hypothesis is added to LinearCover. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationQuotientAtlas

variable {M : Type} [TopologicalSpace M] {m n : ℕ} (D : LinearCover M m n)

theorem saturation (K : Set (NativeE m)) :
    D.projection ⁻¹' (D.projection '' K) = ⋃ k : ZMod n, D.deck k '' K := by
  ext z
  constructor
  · rintro ⟨w,hw,hp⟩
    obtain ⟨k,hk⟩ := (D.fibres w z).mp hp
    exact mem_iUnion.mpr ⟨k,w,hw,hk⟩
  · intro h
    obtain ⟨k,w,hw,hk⟩ := mem_iUnion.mp h
    exact ⟨w,hw,by rw [←hk,D.projection_deck]⟩

theorem projection_closed : IsClosedMap D.projection := by
  letI : NeZero n := ⟨Nat.ne_of_gt D.positive⟩
  intro K hK
  have hq := D.projection_open.isQuotientMap D.projection_continuous D.covers
  apply hq.isCoinducing.isClosed_preimage.mp
  rw [saturation D K]
  exact isClosed_iUnion_of_finite (fun k=>(D.deck k).toHomeomorph.isClosedMap K hK)

theorem fibre_finite (p : M) : (D.projection ⁻¹' {p}).Finite := by
  letI : NeZero n := ⟨Nat.ne_of_gt D.positive⟩
  obtain ⟨z,hz⟩ := D.covers p
  have he : D.projection ⁻¹' {p} = Set.range (fun k : ZMod n=>D.deck k z) := by
    ext w
    simp only [mem_preimage,mem_singleton_iff,mem_range]
    rw [←hz]
    exact eq_comm.trans (D.fibres z w)
  rw [he]
  exact Set.finite_range _

theorem projection_proper : IsProperMap D.projection :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨D.projection_continuous,projection_closed D,fun p=>(fibre_finite D p).isCompact⟩

theorem compact_preimage {K : Set M} (hK : IsCompact K) :
    IsCompact (D.projection ⁻¹' K) := (projection_proper D).isCompact_preimage hK

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationQuotientAtlas
