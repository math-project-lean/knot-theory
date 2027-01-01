import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11RepeatedCenterStars
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11FourProductEight
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11CompactNativeRefinement
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXSupport
open GC02 GC03 GC04 GC05 GC06 GC07 GC11
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
/-- The target O is any open subset, not a surrounding product of projected supports. -/
theorem eight_factor_stars_in_windows (G : FibreTensor (M:=M) I) (sm : ChartSmoothTensorOn I G univ)
    (sym : ∀ q u v,G q u v = G q v u) (pos : ∀ q v,v ≠ 0 → 0 < G q v v)
    (e : M → OrdinaryChart (M:=M) I 4) (ec : ∀ p,p ∈ (e p).chart.source)
    (K O : Set (M × M)) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (S T : K → Set M) (so : ∀ p,IsOpen (S p)) (to' : ∀ p,IsOpen (T p))
    (sp : ∀ p : K,p.val.1 ∈ S p) (tp : ∀ p : K,p.val.2 ∈ T p) :

    ∃ (A : (p : K) → ClosedNativePatch I G (e p.val.1) p.val.1)
      (B : (p : K) → ClosedNativePatch I G (e p.val.2) p.val.2) (a : Finset K),
      (∀ p : K,p.val ∈ (A p).inside ×ˢ (B p).inside ∧ (A p).carrier ×ˢ (B p).carrier ⊆ O ∧ (A p).carrier ⊆ S p ∧ (B p).carrier ⊆ T p) ∧
      (let C := ⋃ p ∈ a,(A p).carrier ×ˢ (B p).carrier
       K ⊆ interior C ∧ IsCompact C ∧ closure C ⊆ O) ∧
      ∀ J : Set K, ∀ j ∈ J, ∀ x ∈ (⋂ p ∈ J,(A p).carrier ×ˢ (B p).carrier),
        StarConvex ℝ 0 ((A j).coord x.1 '' (⋂ p ∈ J,(A p).carrier)) ∧
          StarConvex ℝ 0 ((B j).coord x.2 '' (⋂ p ∈ J,(B p).carrier)) := by
  classical
  have box (p : K) : ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ p.val ∈ U ×ˢ V ∧ U ×ˢ V ⊆ O := by
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (hO.mem_nhds (hKO p.property))
    obtain ⟨u,hu,uo,up⟩ := mem_nhds_iff.mp hA
    obtain ⟨v,hv,vo,vp⟩ := mem_nhds_iff.mp hB
    exact ⟨u,v,uo,vo,⟨up,vp⟩,fun _ h => hAB ⟨hu h.1,hv h.2⟩⟩
  choose U V uo vo pt sub using box
  obtain ⟨A,ax,ast⟩ := indexed_closed_stars I G sm sym pos (fun p : K => p.val.1) e ec (fun p => U p ∩ S p) (fun p => (uo p).inter (so p)) (fun p => ⟨(pt p).1,sp p⟩)
  obtain ⟨B,bx,bst⟩ := indexed_closed_stars I G sm sym pos (fun p : K => p.val.2) e ec (fun p => V p ∩ T p) (fun p => (vo p).inter (to' p)) (fun p => ⟨(pt p).2,tp p⟩)
  have center (p : K) : p.val ∈ (A p).inside ×ˢ (B p).inside := ⟨(ax p).1,(bx p).1⟩
  have fit (p : K) : (A p).carrier ×ˢ (B p).carrier ⊆ O := fun _ h => sub p ⟨((ax p).2 h.1).1,((bx p).2 h.2).1⟩
  obtain ⟨a,ca⟩ := hK.elim_finite_subcover (fun p : K => (A p).inside ×ˢ (B p).inside)
    (fun p => (A p).inside_open.prod (B p).inside_open) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,center _⟩)
  let C := ⋃ p ∈ a,(A p).carrier ×ˢ (B p).carrier
  have cc : IsClosed C := isClosed_biUnion_finset (fun p _ => ((A p).carrier_compact.prod (B p).carrier_compact).isClosed)
  refine ⟨A,B,a,fun p => ⟨center p,fit p,fun y hy => ((ax p).2 hy).2,fun y hy => ((bx p).2 hy).2⟩,⟨?_,cc.isCompact,?_⟩,?_⟩
  · intro x hx
    obtain ⟨p,hp,h⟩ := mem_iUnion₂.mp (ca hx)
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (((A p).inside_open.prod (B p).inside_open).mem_nhds h)
      (fun z hz => mem_iUnion₂.mpr ⟨p,hp,(A p).inside_sub hz.1,(B p).inside_sub hz.2⟩))
  · change closure C ⊆ O
    rw [cc.closure_eq]; intro x hx; obtain ⟨p,_,h⟩ := mem_iUnion₂.mp hx; exact fit p h
  · intro J j hj x hx
    rw [rectangle_iInter] at hx
    exact ⟨ast J j hj x.1 hx.1,bst J j hj x.2 hx.2⟩
#print axioms eight_factor_stars_in_windows
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXSupport
