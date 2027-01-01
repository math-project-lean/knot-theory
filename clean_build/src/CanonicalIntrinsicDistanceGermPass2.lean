import TwoPointPhysicalReadback
open Filter Set Topology UniformSpace Function
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v
variable {X:Type u}

def originalDistanceGerm (A:EMetricSpace X):
    letI:=A; Completion X→Completion X→ENNReal:=
  letI:=A
  fun p q=>limUnder (comap (fun ab:X×X=>((ab.1:Completion X),(ab.2:Completion X))) (𝓝 (p,q))) (fun ab:X×X=>A.edist ab.1 ab.2)

theorem pairCompletedRegularGermNeBot (A:EMetricSpace X):
    letI:=A; ∀ p q:Completion X,(comap (fun ab:X×X=>((ab.1:Completion X),(ab.2:Completion X))) (𝓝 (p,q))).NeBot:=by
  letI:=A
  intro p q
  apply Filter.comap_neBot_iff.mpr
  intro U hU
  obtain ⟨V,sub,op,pV⟩:=_root_.mem_nhds_iff.mp hU
  have den:DenseRange (fun ab:X×X=>((ab.1:Completion X),(ab.2:Completion X))):=Completion.denseRange_coe.prodMap Completion.denseRange_coe
  obtain ⟨ab,hab⟩:=den.exists_mem_open op ⟨(p,q),pV⟩
  exact ⟨ab,sub hab⟩

theorem originalGermIsActualDistance (A:EMetricSpace X):
    letI:=A; ∀ (p q:Completion X) (l:ENNReal),FullCompletedDistanceReadback A p q l → originalDistanceGerm A p q=l:=by
  letI:=A
  intro p q l h
  letI: (comap (fun ab:X×X=>((ab.1:Completion X),(ab.2:Completion X))) (𝓝 (p,q))).NeBot:=pairCompletedRegularGermNeBot A p q
  exact h.limUnder_eq

theorem originalGermIsUnique (A:EMetricSpace X):
    letI:=A; ∀ (p q:Completion X) (l:ENNReal),FullCompletedDistanceReadback A p q l →
    ∃! t,FullCompletedDistanceReadback A p q t:=by
  letI:=A
  intro p q l h
  exact ⟨l,h,fun t ht=>(originalGermIsActualDistance A p q t ht).symm.trans (originalGermIsActualDistance A p q l h)⟩

theorem originalGermAlongAllRepresentatives {Z:Type v} (A:EMetricSpace X):
    letI:=A; ∀ (p q:Completion X) (l:ENNReal),FullCompletedDistanceReadback A p q l →
    ∀ (F:Filter Z) (a b:Z→X), Tendsto (fun w=>(a w:Completion X)) F (𝓝 p) →
    Tendsto (fun w=>(b w:Completion X)) F (𝓝 q) →
    Tendsto (fun w=>A.edist (a w) (b w)) F (𝓝 (originalDistanceGerm A p q)):=by
  letI:=A
  intro p q l h F a b ha hb
  rw [originalGermIsActualDistance A p q l h]
  have both:Tendsto (fun w=>(a w,b w)) F (comap (fun ab:X×X=>((ab.1:Completion X),(ab.2:Completion X))) (𝓝 (p,q))):=by
    apply tendsto_comap_iff.mpr
    exact ha.prodMk_nhds hb
  exact h.comp both
#print axioms originalGermAlongAllRepresentatives
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
