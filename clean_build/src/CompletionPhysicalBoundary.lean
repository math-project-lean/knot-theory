import OpenCompletionMeasure
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology MeasureTheory UniformSpace
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v
theorem openRange_of_locallyCompact_dense_embedding {R:Type u} {Y:Type v}
    [TopologicalSpace R] [LocallyCompactSpace R] [TopologicalSpace Y] [T2Space Y]
    (i:R→Y) (hi:IsEmbedding i) (dense:DenseRange i) : IsOpen (range i) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨a,rfl⟩
  obtain ⟨K,hK,ak,_⟩:=exists_compact_subset isOpen_univ (mem_univ a)
  obtain ⟨V,oV,eq⟩:=hi.isInducing.isOpen_iff.mp (isOpen_interior : IsOpen (interior K))
  have intoK:V⊆i '' K:=by
    intro y hy
    by_contra n
    have oD:IsOpen (V ∩ (i '' K)ᶜ):=oV.inter (hK.image hi.continuous).isClosed.isOpen_compl
    have d:Dense (range i):=dense
    obtain ⟨z,⟨b,rfl⟩,bz⟩:=d.exists_mem_open oD ⟨y,hy,n⟩
    exact bz.2 ⟨b,interior_subset (eq ▸ bz.1),rfl⟩
  exact ⟨V,intoK.trans (image_subset_range _ _),oV,show a∈i⁻¹'V from eq.symm ▸ ak⟩

variable {R:Type u} [EMetricSpace R] [LocallyCompactSpace R] [MeasurableSpace R] [BorelSpace R]
local instance : MeasurableSpace (Completion R):=borel _
local instance : BorelSpace (Completion R):=⟨rfl⟩

omit [MeasurableSpace R] [BorelSpace R] in
theorem completionPhysical_openEmbedding : IsOpenEmbedding (fun q:R=>(q:Completion R)) := by
  have h := (Completion.isUniformEmbedding_coe (α:=R)).isEmbedding
  exact ⟨h,openRange_of_locallyCompact_dense_embedding _ h Completion.denseRange_coe⟩

theorem completionPhysicalMeasure_boundary_null (m:Measure R):
    completionPhysicalMeasure m (range (fun q:R=>(q:Completion R)))ᶜ = 0 := by
  rw [completionPhysicalMeasure_apply m _ completionPhysical_openEmbedding.isOpen_range.measurableSet.compl]
  simp

theorem completionPhysicalMeasure_comap (m:Measure R):
    Measure.comap (fun q:R=>(q:Completion R)) (completionPhysicalMeasure m)=m :=
  completionPhysical_openEmbedding.measurableEmbedding.comap_map m

#print axioms openRange_of_locallyCompact_dense_embedding
#print axioms completionPhysical_openEmbedding
#print axioms completionPhysicalMeasure_boundary_null
#print axioms completionPhysicalMeasure_comap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
