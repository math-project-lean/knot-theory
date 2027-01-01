import Incoming906OriginalGermsV4
import Outgoing906OriginalGermsV3
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03
variable {B Z M T Y V:Type*} [TopologicalSpace B] [TopologicalSpace Z] [TopologicalSpace M]

theorem coordinate921_seed_irrelevant
    (q₀ q:B) (s:B→Coord 4) (hs:IsOpenEmbedding s) (t:B→M) (ht:IsOpenEmbedding t)
    (j:OpenPartialHomeomorph (Coord 4) M) :
    coordinate880Partial q s hs t ht j=coordinate880Partial q₀ s hs t ht j :=by rfl

theorem posted921_all_points_same_k
    (q₀:B) (s:B→Coord 4) (hs:IsOpenEmbedding s) (t:B→M) (ht:IsOpenEmbedding t)
    (j:OpenPartialHomeomorph (Coord 4) M) (es:Coord 4 ≃ₜ Z)
    (kk:B→T) (cap:T→Y) (physical:M→Y) (read:∀q,physical (t q)=cap (kk q))
    (retained:T→V) (original:Z→V) (post:∀q,retained (kk q)=original (es (s q))) :
    let P:=coordinate880Partial q₀ s hs t ht j
    ∃k:Z→T,(∀q,k (es (s q))=kk q) ∧
      ∀y∈P.source,∃q:B,s q=y ∧ t q∈j.target ∧ j (P y)=t q ∧
      (physical ∘ (fun z=>j (P (es.symm z)))) =ᶠ[𝓝 (es y)] (cap ∘ k) ∧
      (retained ∘ k) =ᶠ[𝓝 (es y)] original :=by
  intro P
  let _:Nonempty B:=⟨q₀⟩
  let asrc:=es ∘ s
  let X:=(es.isOpenEmbedding.comp hs).toOpenPartialHomeomorph asrc
  let k:=kk ∘ X.symm
  have kw:∀q,k (es (s q))=kk q:=by
    intro q
    exact congrArg kk (X.left_inv (mem_univ q))
  refine ⟨k,kw,?_⟩
  intro y hy
  obtain ⟨q,eq,mem⟩:=(coordinate880_source_iff q₀ s hs t ht j y).1 hy
  have val:j (P y)=t q:=by
    rw [←eq,(coordinate880_forward_readback q₀ s hs t ht j q mem).2.1,j.right_inv mem]
  refine ⟨q,eq,mem,val,?_,?_⟩
  · have h:=posted906_native_parameter_germ q s hs t ht j es kk cap physical read mem
    change (physical ∘ (fun z=>j (P (es.symm z)))) =ᶠ[𝓝 (es (s q))] (cap ∘ k) at h
    rwa [eq] at h
  · have c:es y∈X.target:=by
      rw [←eq]
      exact X.map_source (mem_univ q)
    filter_upwards [X.open_target.mem_nhds c] with z hz
    exact (post (X.symm z)).trans (congrArg original (X.right_inv hz))
#print axioms coordinate921_seed_irrelevant
#print axioms posted921_all_points_same_k
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
