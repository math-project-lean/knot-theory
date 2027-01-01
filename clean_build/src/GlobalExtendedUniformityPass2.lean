import GlobalDistanceGeometryPass2
open Set Filter Topology UniformSpace Function
open scoped ENNReal Topology Uniformity
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u
theorem actualExtendedUniformityBasis {X:Type u} (A:EMetricSpace X):
    letI:=A; (𝓤 (Completion X)).HasBasis (fun ε:ENNReal=>0<ε) (fun ε=>{pq|completedIntrinsicExtendedDistance pq.1 pq.2<ε}):=by
  letI:=A
  let f:=fun ab:X×X=>((ab.1:Completion X),(ab.2:Completion X))
  let d:=fun pq:Completion X×Completion X=>completedIntrinsicExtendedDistance pq.1 pq.2
  let d0:=fun ab:X×X=>edist ab.1 ab.2
  have com:comap f (𝓤 (Completion X))=𝓤 X:=Completion.comap_coe_eq_uniformity X
  apply Filter.hasBasis_iff.mpr
  intro V
  constructor
  · intro vU
    obtain ⟨W,⟨wU,wc⟩,sub⟩:=uniformity_hasBasis_closed.mem_iff.mp vU
    have regW:f ⁻¹' W∈𝓤 X:=com ▸ Filter.preimage_mem_comap wU
    obtain ⟨ε,ep,ew⟩:=uniformity_basis_edist.mem_iff.mp regW
    refine ⟨ε,ep,?_⟩
    intro pq hp
    change d pq<ε at hp
    let F:=comap f (𝓝 pq)
    letI:F.NeBot:=pairCompletedRegularGermNeBot A pq.1 pq.2
    have small:∀ᶠ ab in F,d0 ab<ε:=(globalCompletedDistanceReadback A pq.1 pq.2) (Iio_mem_nhds hp)
    have w:∀ᶠ ab in F,f ab∈W:=small.mono (fun _ ha=>ew ha)
    exact sub (wc.mem_of_tendsto (tendsto_comap:Tendsto f F (𝓝 pq)) w)
  · rintro ⟨ε,ep,sub⟩
    obtain ⟨δ,dp,de⟩:=exists_between ep
    have orig:{ab:X×X|d0 ab<δ}∈comap f (𝓤 (Completion X)):=by
      rw [com];exact uniformity_basis_edist.mem_of_mem dp
    obtain ⟨W,wU,reduce⟩:=Filter.mem_comap.mp orig
    obtain ⟨O,⟨oU,oo⟩,ow⟩:=uniformity_hasBasis_open.mem_iff.mp wU
    apply Filter.mem_of_superset oU
    intro pq pqO
    apply sub
    change d pq<ε
    let F:=comap f (𝓝 pq)
    letI:F.NeBot:=pairCompletedRegularGermNeBot A pq.1 pq.2
    have near:∀ᶠ ab in F,f ab∈O:=Filter.preimage_mem_comap (oo.mem_nhds pqO)
    have leδ:∀ᶠ ab in F,d0 ab∈Iic δ:=near.mono (fun ab ha=>(show d0 ab<δ from reduce (ow ha)).le)
    exact (isClosed_Iic.mem_of_tendsto (globalCompletedDistanceReadback A pq.1 pq.2) leδ).trans_lt de
#print axioms actualExtendedUniformityBasis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
