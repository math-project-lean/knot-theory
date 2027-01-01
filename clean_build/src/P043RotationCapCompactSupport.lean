import P053E29OriginalFiniteOrbitProper

/-! Compact support inside one of the two genuine open cap images.
Finite-orbit properness is applied to the actual projection onto its
range, without assuming that a cap interior map is globally surjective. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 120000
open Set Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapCompactSupport
universe u v w
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem cap_part_compact {K U V : Set Y} (hK : IsCompact K) (hV : IsOpen V)
    (hcover : K⊆U∪V) (hdisjoint : Disjoint U V) : IsCompact (K∩U) := by
  have he : K∩U=K∩Vᶜ := by
    ext y
    constructor
    · rintro ⟨hyk,hyu⟩
      exact ⟨hyk,fun hyv=>Set.disjoint_left.mp hdisjoint hyu hyv⟩
    · rintro ⟨hyk,hyv⟩
      exact ⟨hyk,(hcover hyk).resolve_right hyv⟩
  rw [he]
  exact hK.inter_right hV.isClosed_compl

def rangeProjection (π : X→Y) : X→Set.range π := fun p=>⟨π p,mem_range_self p⟩

theorem rangeProjection_continuous (π : X→Y) (hπ : Continuous π) :
    Continuous (rangeProjection π) := hπ.subtype_mk _

theorem rangeProjection_open (π : X→Y) (ho : IsOpenMap π) :
    IsOpenMap (rangeProjection π) := by
  intro U hU
  have he : rangeProjection π '' U=(Subtype.val : Set.range π→Y) ⁻¹' (π '' U) := by
    ext p
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,hz,rfl⟩
    · rintro ⟨z,hz,he⟩
      exact ⟨z,hz,Subtype.ext he⟩
  rw [he]
  exact (ho U hU).preimage continuous_subtype_val

theorem rangeProjection_surjective (π : X→Y) : Surjective (rangeProjection π) := by
  rintro ⟨y,z,rfl⟩
  exact ⟨z,rfl⟩

theorem compact_preimage_of_range {G : Type w} [Finite G]
    (action : G→X≃ₜX) (π : X→Y) (hπ : Continuous π) (ho : IsOpenMap π)
    (hf : ∀p q,π p=π q↔∃k,action k p=q)
    {K : Set Y} (hK : IsCompact K) (hKr : K⊆range π) : IsCompact (π ⁻¹' K) := by
  have hKr' : K⊆range (Subtype.val : range π→Y) := by
    intro y hy
    exact ⟨⟨y,hKr hy⟩,rfl⟩
  have hK' := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK hKr'
  have hf' (p q : X) : rangeProjection π p=rangeProjection π q↔∃k,action k p=q := by
    rw [←hf p q]
    exact ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
  exact P043RotationFiniteOrbitProper.compact_preimage action (rangeProjection π)
    (rangeProjection_continuous π hπ) (rangeProjection_open π ho)
    (rangeProjection_surjective π) hf' hK'

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapCompactSupport
