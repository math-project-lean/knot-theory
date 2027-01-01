import Mathlib.Topology.Maps.Proper.Basic

/-! A finite orbit projection is proper once the actual continuous open
surjection and its original orbit fibres have been proved. This applies
to the unchanged auxiliary cap and cylinder projections. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
open Set Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationFiniteOrbitProper

universe u v w
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {G : Type w} [Finite G] (action : G→X≃ₜX) (π : X→Y)
  (hπ : Continuous π) (ho : IsOpenMap π) (hs : Surjective π)
  (hf : ∀ p q, π p=π q ↔ ∃ k,action k p=q)

include hf in
theorem saturation (K : Set X) : π ⁻¹' (π '' K)=⋃ k : G,action k '' K := by
  ext z
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨k,hk⟩ := (hf p z).mp he
    exact mem_iUnion.mpr ⟨k,p,hp,hk⟩
  · intro h
    obtain ⟨k,p,hp,hk⟩ := mem_iUnion.mp h
    exact ⟨p,hp,(hf p z).mpr ⟨k,hk⟩⟩

include hπ ho hs hf in
theorem closed : IsClosedMap π := by
  intro K hK
  apply (ho.isQuotientMap hπ hs).isCoinducing.isClosed_preimage.mp
  rw [saturation action π hf K]
  exact isClosed_iUnion_of_finite (fun k=>(action k).isClosedMap K hK)

include hs hf in
theorem fibre_finite (y : Y) : (π ⁻¹' {y}).Finite := by
  obtain ⟨z,hz⟩ := hs y
  have he : π ⁻¹' {y}=Set.range (fun k : G=>action k z) := by
    ext p
    simp only [mem_preimage,mem_singleton_iff,mem_range]
    rw [←hz]
    exact eq_comm.trans (hf z p)
  rw [he]
  exact Set.finite_range _

include hπ ho hs hf in
theorem proper : IsProperMap π :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hπ,closed action π hπ ho hs hf,fun y=>(fibre_finite action π hs hf y).isCompact⟩

include hπ ho hs hf in
theorem compact_preimage {K : Set Y} (hK : IsCompact K) : IsCompact (π ⁻¹' K) :=
  (proper action π hπ ho hs hf).isCompact_preimage hK

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationFiniteOrbitProper
