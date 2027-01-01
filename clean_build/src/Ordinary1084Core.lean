import Common1084NormalizeV2
noncomputable section
set_option autoImplicit false
open Set Function Manifold Topology
open scoped ContDiff Manifold
namespace GC10Shared1084
variable {E Y ι:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [TopologicalSpace Y] [ChartedSpace E Y]
def ordinaryCalculus : Calculus Y where
 regular:=ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞
 sum:=by
  intro t f hf
  exact ContMDiff.sum (fun p _=>hf p)
 div:=by
  intro f g hf hg nz
  exact hf.div₀ hg nz
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Y] [T2Space Y] [CompactSpace Y]
theorem ordinary_seed (C:GC10Shared1082.OpenCover Y univ ι) (p:Y):
 ∃i:ι,∃K:Set Y,∃f:Y→ℝ,
 IsCompact K ∧ IsClosed K ∧ K⊆C.region i ∧ Continuous f ∧ f p=1 ∧
 (∀y,0≤f y) ∧ (∀y,y∉K → f y=0) ∧ (ordinaryCalculus (E:=E)).regular f :=by
 obtain ⟨i,hi⟩:=mem_iUnion.mp (C.covers (mem_univ p))
 have cover:({p}:Set Y)⊆⋃_ : Unit,C.region i:=by
  intro y hy
  rcases mem_singleton_iff.mp hy with rfl
  exact mem_iUnion.mpr ⟨(),hi⟩
 obtain ⟨w,sub⟩:=SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E)
  (isClosed_singleton (x:=p)) (fun _ : Unit=>C.region i) (fun _=>C.region_open i) cover
 refine ⟨i,tsupport (w ()),w (),isClosed_closure.isCompact,isClosed_closure,sub (),
  (w ()).contMDiff.continuous,?_,w.nonneg (),?_,(w ()).contMDiff⟩
 · simpa only [finsum_unique] using w.sum_eq_one (mem_singleton p)
 · intro y hy
   by_contra h
   exact hy (subset_closure h)

theorem ordinary_constructor (C:GC10Shared1082.OpenCover Y univ ι):
 Nonempty (Partition C.region (ordinaryCalculus (E:=E))) :=
 construct C.region (ordinaryCalculus (E:=E)) (ordinary_seed C)
#print axioms ordinary_seed
#print axioms ordinary_constructor
end GC10Shared1084
