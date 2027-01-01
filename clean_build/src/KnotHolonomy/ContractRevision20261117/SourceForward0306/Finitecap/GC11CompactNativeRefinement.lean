import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07GlobalNativeCover
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
open GC02 GC03 GC04 GC05 GC06 GC07
variable {m : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
def hull {Y : Type*} [TopologicalSpace Y] {J : Type*} (s : J → Set Y) (a : Finset J) :=
  ⋃ p ∈ a, closure (s p)
theorem hull_closed {Y : Type*} [TopologicalSpace Y] {J : Type*} (s : J → Set Y) (a : Finset J) : IsClosed (hull s a) :=
  isClosed_biUnion_finset (fun _ _ => isClosed_closure)
theorem hull_interior {Y : Type*} [TopologicalSpace Y] {J : Type*} {K : Set Y} (s : J → Set Y) (a : Finset J)
    (ho : ∀ p, IsOpen (s p)) (h : K ⊆ ⋃ p ∈ a, s p) : K ⊆ interior (hull s a) := by
  intro x hx
  obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (h hx)
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset ((ho p).mem_nhds hx) (fun _ hy => mem_iUnion₂.mpr ⟨p,hp,subset_closure hy⟩))
theorem common_native_refinement (G : FibreTensor (M:=M) I)
    (sm : ChartSmoothTensorOn I G univ) (sym : ∀ q u v, G q u v = G q v u)
    (pos : ∀ q v, v ≠ 0 → 0 < G q v v) {K U : Set M} (hK : IsCompact K)
    (oU : IsOpen U) (KU : K ⊆ U) (e : K → OrdinaryChart (M:=M) I m) (hc : ∀ p : K, p.val ∈ (e p).chart.source)
    {J L : Type*} (V : J → Set M) (W : L → Set M) (vo : ∀ j, IsOpen (V j)) (wo : ∀ l, IsOpen (W l))
    (hv : K ⊆ ⋃ j,V j) (hw : K ⊆ ⋃ l,W l) :
    ∃ (s : K → Set M) (a : Finset K) (v : K → J) (w : K → L),
      (∀ p : K, IsNativeBallAt I G (e p) p.val (s p) ∧ IsOpen (s p) ∧ p.val ∈ s p ∧
        closure (s p) ⊆ U ∩ V (v p) ∩ W (w p)) ∧
      K ⊆ ⋃ p ∈ a,s p ∧ K ⊆ interior (hull s a) ∧ IsCompact (hull s a) ∧
      closure (hull s a) ⊆ U ∧
      ∀ T : Set K, T.Nonempty → GeodesicBallLaws (m:=m) I G (⋂ p ∈ T,s p) := by
  classical
  choose v hv' using fun p : K => mem_iUnion.mp (hv p.property)
  choose w hw' using fun p : K => mem_iUnion.mp (hw p.property)
  obtain ⟨s,a,hn,ha,hi⟩ := finite_global_native_cover I G sm sym pos K hK e hc
    (fun p => (U ∩ V (v p)) ∩ W (w p)) (fun p => (oU.inter (vo _)).inter (wo _))
    (fun p => ⟨⟨KU p.property,hv' p⟩,hw' p⟩)
  refine ⟨s,a,v,w,hn,ha,hull_interior s a (fun p => (hn p).2.1) ha,(hull_closed s a).isCompact,?_,hi⟩
  rw [(hull_closed s a).closure_eq]
  intro x hx
  obtain ⟨p,_,hp⟩ := mem_iUnion₂.mp hx
  exact ((hn p).2.2.2 hp).1.1
#print axioms common_native_refinement
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
