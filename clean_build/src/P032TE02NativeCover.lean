import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD10NativeChart

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE02
open GC02 GC03 GC04 GC05 GC06 GC07 PD10
variable {m : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]


theorem native_subset_euclidean_chart
    (G : FibreTensor (M:=M) I) (e : OrdinaryChart (M:=M) I 2)
    (p : M) (S W : Set M) (native : IsNativeBallAt I G e p S)
    (inside : W ⊆ S) (op : IsOpen W) (ne : W.Nonempty)
    (geo : GeodesicBallLaws (m:=2) I G W) :
    ∃ c : OpenPartialHomeomorph W (PD04.V 2),
      c.source = univ ∧ (0 : PD04.V 2) ∈ c.target ∧ StarConvex ℝ 0 c.target := by
  obtain ⟨c,src,zero,star⟩ := native_subset_normal_chart I G e p S W native inside op ne geo
  let L : Coord 2 ≃L[ℝ] PD04.V 2 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Coord,PD04.V])
  let d := c.trans L.toHomeomorph.toOpenPartialHomeomorph
  have ds : d.source = univ := by
    simp [d,OpenPartialHomeomorph.trans_source,src]
  have dt : d.target = L '' c.target := by
    rw [OpenPartialHomeomorph.trans_target]
    change univ ∩ L.symm ⁻¹' c.target = L '' c.target
    rw [univ_inter]
    ext z
    change L.symm z ∈ c.target ↔ ∃ v ∈ c.target, L v = z
    constructor
    · intro hz
      exact ⟨L.symm z,hz,L.apply_symm_apply z⟩
    · rintro ⟨v,hv,rfl⟩
      simpa using hv
  refine ⟨d,ds,?_,?_⟩
  · rw [dt]
    exact ⟨0,zero,L.map_zero⟩
  · rw [dt]
    rw [starConvex_zero_iff]
    rintro v ⟨w,hw,rfl⟩ t ht ht1
    refine ⟨t • w,(starConvex_zero_iff.mp star) hw ht ht1,?_⟩
    exact L.map_smul t w


universe u
/-- Finite local data in the exact Euclidean model used by PD04 and PD09.
The native supplier below uses only its retained GC07 selected balls. -/
def NativeStarCover (Y : Type u) [TopologicalSpace Y] (U : Set Y) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (s : Finset ι) (V : ι → Set Y),
    (∀ i, IsOpen (V i)) ∧ (⋃ i ∈ s, V i) = U ∧
    ∀ J : Set ι, J.Nonempty → (⋂ i ∈ J, V i).Nonempty →
      ∃ e : OpenPartialHomeomorph (⋂ i ∈ J, V i) (PD04.V 2),
        e.source = univ ∧ (0 : PD04.V 2) ∈ e.target ∧ StarConvex ℝ 0 e.target

section NativeSupplier
variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace Y] [ChartedSpace H Y]

/-- The index is the finite subtype of the SAME selected native centers;
each member is the SAME ball clipped by the original open interior. -/
theorem gc07_native_star_cover (G : FibreTensor (M:=Y) I)
    {F U collar : Set Y} {height : Y → ℝ}
    (Z : GC07Data I 2 G F U collar height) (hU : IsOpen U) :
    NativeStarCover Y U := by
  classical
  let ι := ↥Z.centers
  let V : ι → Set Y := fun i => Z.ball i.val ∩ U
  have openV (i : ι) : IsOpen (V i) := (Z.open_ball i.val).inter hU
  refine ⟨ι,inferInstance,Finset.univ,V,openV,?_,?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp hy
      exact hy.2
    · intro hy
      obtain ⟨i,hi,hyi⟩ := mem_iUnion₂.mp (Z.cover_M hy)
      exact mem_iUnion₂.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,hyi,hy⟩
  · intro J hJ hW
    obtain ⟨i₀,hi₀⟩ := hJ
    let A : Set F := Subtype.val '' J
    have hA : A.Nonempty := ⟨i₀.val,⟨i₀,hi₀,rfl⟩⟩
    have eqW : (⋂ i ∈ J, V i) = (⋂ p ∈ A, Z.ball p) ∩ U := by
      ext y
      simp only [mem_iInter,mem_inter_iff]
      constructor
      · intro h
        refine ⟨?_,(h i₀ hi₀).2⟩
        rintro p ⟨i,hi,rfl⟩
        exact (h i hi).1
      · rintro ⟨h,hu⟩ i hi
        exact ⟨h i.val ⟨i,hi,rfl⟩,hu⟩
    have op : IsOpen (⋂ i ∈ J, V i) :=
      J.toFinite.isOpen_biInter (fun i _ => openV i)
    have inside : (⋂ i ∈ J, V i) ⊆ Z.ball i₀.val := by
      intro y hy
      exact (mem_iInter₂.mp hy i₀ hi₀).1
    have geo : GeodesicBallLaws (m:=2) I G (⋂ i ∈ J, V i) := by
      rw [eqW]
      exact (Z.intersections A hA).2.2
    obtain ⟨e,he⟩ := Z.literal i₀.val
    exact native_subset_euclidean_chart I G e i₀.val.val (Z.ball i₀.val)
      (⋂ i ∈ J, V i) he inside op hW geo
end NativeSupplier

section Closed
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℝ,E) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- Closed dimension-two branch using the original GC02/GC07 supplier,
with the caller's physical payload retained by that supplier. -/
theorem original_closed_native_star_cover (dim : Module.finrank ℝ E = 2)
    {Physical : Type*} (physical : Physical) : NativeStarCover Y univ := by
  let D := buildGC02 (M:=Y) (B:=Y) 𝓘(ℝ,E) 𝓘(ℝ,E) (Or.inl dim) none physical
  obtain ⟨Z⟩ := GC07.build_closed_GC07 (Y:=Y) dim physical
  exact gc07_native_star_cover 𝓘(ℝ,E) D.metric Z isOpen_univ
end Closed


#print axioms gc07_native_star_cover
#print axioms original_closed_native_star_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE02
