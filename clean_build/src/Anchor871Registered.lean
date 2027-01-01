import Anchor871Smoke
noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GG01 GG25Canonical
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
open KnotHolonomy.Dots.SharedGeometry

theorem registered871_axis_readback {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {a : axisPlane} {r δ : ℝ} {hd : δ≤r} {U W : Set M}
    {E : punctBox (a:=a) (R:=r) ≃ₜ U} {F : punctBox (a:=a) (R:=δ) ≃ₜ W}
    {L : axisBox a δ → M} {K : M → N} {div : Set N}
    (inv : Original829InverseData hd U W E F L K div) (q : axisBox a δ) :
    K (L q)∈div ↔ q.2.val=0 := by
  obtain ⟨_,H,hH,_,hleft,_,axis⟩ := inv
  have hh := axis (H q)
  rw [hleft] at hh
  simpa only [hH] using hh.symm

theorem registered871_regular_image {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {a : axisPlane} {r δ : ℝ} {hd : δ≤r} {U W : Set M}
    {E : punctBox (a:=a) (R:=r) ≃ₜ U} {F : punctBox (a:=a) (R:=δ) ≃ₜ W}
    {L : axisBox a δ → M} {K : M → N} {div : Set N}
    (inv : Original829InverseData hd U W E F L K div) :
    range (K ∘ L) \ div = (K ∘ L) '' {q : axisBox a δ | q.2.val≠0} := by
  ext z
  constructor
  · rintro ⟨⟨q,rfl⟩,hz⟩
    exact ⟨q,fun h => hz ((registered871_axis_readback inv q).mpr h),rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨q,rfl⟩,fun h => hq ((registered871_axis_readback inv q).mp h)⟩

theorem registered871_signed_F_image {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {a : axisPlane} {r δ : ℝ} {hd : δ≤r} {U W : Set M}
    {E : punctBox (a:=a) (R:=r) ≃ₜ U} {F : punctBox (a:=a) (R:=δ) ≃ₜ W}
    {L : axisBox a δ → M} {K : M → N} {div : Set N}
    (inv : Original829InverseData hd U W E F L K div)
    (agree : ∀ q : punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val) :
    range (K ∘ L) \ div = range (fun q => K (F q).val) := by
  rw [registered871_regular_image inv]
  ext z
  constructor
  · rintro ⟨q,hq,rfl⟩
    let v : punctBox (a:=a) (R:=δ) := (q.1,⟨q.2.val,hq,q.2.property⟩)
    have hv : incDiskBox v=q := rfl
    refine ⟨v,?_⟩
    change K (F v).val=K (L q)
    rw [←agree,hv]
  · rintro ⟨q,rfl⟩
    refine ⟨incDiskBox q,?_,?_⟩
    · exact q.2.property.1
    · simp only [Function.comp_apply,agree]

theorem registered871_regular_open_dense {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {a : axisPlane} {r δ : ℝ} {hd : δ≤r} {U W : Set M}
    {E : punctBox (a:=a) (R:=r) ≃ₜ U} {F : punctBox (a:=a) (R:=δ) ≃ₜ W}
    {L : axisBox a δ → M} {K : M → N} {div : Set N}
    (inv : Original829InverseData hd U W E F L K div)
    (emb : IsOpenEmbedding (K ∘ L)) :
    IsOpen (range (K ∘ L) \ div) ∧ range (K ∘ L) ⊆ closure (range (K ∘ L) \ div) := by
  rw [registered871_regular_image inv]
  have co : Continuous (fun q : axisBox a δ => q.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have op : IsOpen {q : axisBox a δ | q.2.val≠0} :=
    isClosed_singleton.isOpen_compl.preimage co
  refine ⟨emb.isOpenMap _ op,?_⟩
  rintro z ⟨q,rfl⟩
  obtain ⟨v,lim⟩ := original818_literal_punctured_approach a δ q
  have lim' := (emb.continuous.continuousAt).tendsto.comp lim
  apply mem_closure_of_tendsto lim'
  exact Filter.Eventually.of_forall (fun i => ⟨incDiskBox (v i),(v i).2.property.1,rfl⟩)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
