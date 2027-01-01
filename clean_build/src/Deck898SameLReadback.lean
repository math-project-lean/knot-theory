import Deck898NativeRepresentative
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03
theorem deck898_same_embedding_readback
 {A M E:Type*} [TopologicalSpace A] [TopologicalSpace M]
 [NormedAddCommGroup E] [NormedSpace ℝ E]
 (q₀:A) (s:A→Coord 4) (hs:IsOpenEmbedding s) (t:A→M) (ht:IsOpenEmbedding t)
 (es:Coord 4≃L[ℝ]E) (j:OpenPartialHomeomorph (Coord 4) M)
 (d:A→A) (D:M→M) (deck:∀q,t (d q)=D (t q))
 (q:A) (hq:t q∈j.target) (hdq:t (d q)∈j.target) :
 let P:=coordinate880Partial q₀ s hs t ht j
 (native895Inverse es P j ∘ D ∘ native895Forward es P j) (es (s q))=es (s (d q)) := by
 intro P
 have f:=coordinate880_forward_readback q₀ s hs t ht j q hq
 have r:=coordinate880_forward_readback q₀ s hs t ht j (d q) hdq
 have fw:native895Forward es P j (es (s q))=t q:=by
   simp only [native895Forward,es.symm_apply_apply]
   rw [f.2.1,j.right_inv hq]
 have bw:native895Inverse es P j (t (d q))=es (s (d q)):=by
   change es (P.symm (j.symm (t (d q))))=_
   rw [r.2.2.2]
 change native895Inverse es P j (D (native895Forward es P j (es (s q))))=_
 rw [fw,←deck,bw]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
