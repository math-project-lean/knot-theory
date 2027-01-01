import Posted906SamePointGermV4
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03
variable {A Z M T Y:Type*} [TopologicalSpace A] [TopologicalSpace Z] [TopologicalSpace M]
theorem posted906_native_parameter_germ
 (q:A) (s:A→Coord 4) (hs:IsOpenEmbedding s) (t:A→M) (ht:IsOpenEmbedding t)
 (j:OpenPartialHomeomorph (Coord 4) M) (es:Coord 4 ≃ₜ Z)
 (k:A→T) (cap:T→Y) (physical:M→Y) (read:∀q',physical (t q')=cap (k q'))
 (src:t q∈j.target):
 let E:=coordinate880Partial q s hs t ht j
 let asrc:=es ∘ s
 let _:Nonempty A:=⟨q⟩
 let S := (es.isOpenEmbedding.comp hs).toOpenPartialHomeomorph asrc
 (physical ∘ (fun z => j (E (es.symm z)))) =ᶠ[𝓝 (asrc q)] (cap ∘ (k ∘ S.symm)) :=by
 intro E asrc _inst S
 let N:=es '' E.source
 have on':IsOpen N:=es.isOpenMap _ E.open_source
 have center:asrc q∈N:=⟨_,(coordinate880_forward_readback q s hs t ht j q src).1,rfl⟩
 have law:∀q',asrc q'∈N→ j (E (es.symm (asrc q')))=t q':=by
  intro q' h
  have sq:s q'∈E.source:=by
   obtain ⟨z,hz,eq⟩:=h
   exact es.injective eq ▸ hz
  obtain ⟨b,eq,hb⟩:=(coordinate880_source_iff q s hs t ht j _).1 sq
  have m:t q'∈j.target:=hs.injective eq ▸ hb
  change j (E (es.symm (es (s q'))))=_
  rw [es.symm_apply_apply,(coordinate880_forward_readback q s hs t ht j q' m).2.1,j.right_inv m]
 exact (posted906_same_source_chart q asrc (es.isOpenEmbedding.comp hs) t k physical cap
   (fun z=>j (E (es.symm z))) N on' center law read).2
#print axioms posted906_native_parameter_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
