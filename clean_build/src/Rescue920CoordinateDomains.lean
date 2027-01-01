import Rescue920CoordinatePair
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Rescue920
open GC03
variable {A M : Type*} [TopologicalSpace A] [TopologicalSpace M]
theorem coordinate880_source_iff (q₀ : A) (s : A → Coord 4) (hs : IsOpenEmbedding s)
    (t : A → M) (ht : IsOpenEmbedding t) (j : OpenPartialHomeomorph (Coord 4) M)
    (u : Coord 4) :
    u ∈ (coordinate880Partial q₀ s hs t ht j).source ↔ ∃ q,s q=u ∧ t q∈j.target := by
  let : Nonempty A := ⟨q₀⟩
  let S := IsOpenEmbedding.toOpenPartialHomeomorph s hs
  let T := IsOpenEmbedding.toOpenPartialHomeomorph t ht
  constructor
  · intro h
    change (u∈S.target ∧ S.symm u∈T.source) ∧ T (S.symm u)∈j.target at h
    exact ⟨S.symm u,S.right_inv h.1.1,h.2⟩
  · rintro ⟨q,rfl,hq⟩
    exact (coordinate880_forward_readback q₀ s hs t ht j q hq).1

theorem coordinate880_target_iff (q₀ : A) (s : A → Coord 4) (hs : IsOpenEmbedding s)
    (t : A → M) (ht : IsOpenEmbedding t) (j : OpenPartialHomeomorph (Coord 4) M)
    (v : Coord 4) :
    v ∈ (coordinate880Partial q₀ s hs t ht j).target ↔ v∈j.source ∧ j v∈range t := by
  let : Nonempty A := ⟨q₀⟩
  let S := IsOpenEmbedding.toOpenPartialHomeomorph s hs
  let T := IsOpenEmbedding.toOpenPartialHomeomorph t ht
  change (v∈j.source ∧ j v∈T.target ∧ T.symm (j v)∈S.source) ↔ _
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_source,IsOpenEmbedding.toOpenPartialHomeomorph_target]
  simp
#print axioms coordinate880_source_iff
#print axioms coordinate880_target_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Rescue920
