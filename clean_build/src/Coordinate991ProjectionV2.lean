import Coordinate990Partial
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry991
open GC03 GG02.Reentry983 GG02.Reentry990
variable {A M X : Type*} [TopologicalSpace A] [TopologicalSpace M]
/-- Exact same-window posting propagates to the entire actual coordinate overlap, not only its centre. -/
theorem coordinate991_projection (q₀:A) (s:A→Coord 4) (hs:IsOpenEmbedding s)
    (t:A→M) (ht:IsOpenEmbedding t) (j:OpenPartialHomeomorph (Coord 4) M)
    (ps:Coord 4→X) (pt:M→X) (post:∀q,pt (t q)=ps (s q))
    (u:Coord 4) (hu:u∈(coordinate880Partial q₀ s hs t ht j).source):
    pt (j (coordinate880Partial q₀ s hs t ht j u))=ps u := by
  obtain ⟨q,rfl,hq⟩ := (coordinate880_source_iff q₀ s hs t ht j u).mp hu
  rw [(coordinate880_forward_readback q₀ s hs t ht j q hq).2.1,j.right_inv hq]
  exact post q

theorem coordinate991_normalized_projection (q₀:A) (s:A→Coord 4) (hs:IsOpenEmbedding s)
    (t:A→M) (ht:IsOpenEmbedding t) (j:OpenPartialHomeomorph (Coord 4) M)
    (ps:Coord 4→X) (pt:M→X) (post:∀q,pt (t q)=ps (s q))
    (a b:ℝ) (V:Set (Coord 4)) (op:IsOpen V) (u:Coord 4)
    (hu:u∈(coordinate990Partial (coordinate880Partial q₀ s hs t ht j) a b V op).source):
    pt (j ((axis953Frame b).symm
      (coordinate990Partial (coordinate880Partial q₀ s hs t ht j) a b V op u)))=
      ps ((axis953Frame a).symm u) := by
  obtain ⟨v,rfl⟩ := (axis953Frame a).surjective u
  have mem := (coordinate990_source _ a b V op v).mp hu
  rw [coordinate990_apply,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
  exact coordinate991_projection q₀ s hs t ht j ps pt post v mem.2
#print axioms coordinate991_projection
#print axioms coordinate991_normalized_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry991
