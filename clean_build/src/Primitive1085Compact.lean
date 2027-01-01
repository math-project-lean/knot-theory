import Primitive1085AverageRegularity
noncomputable section
set_option autoImplicit false
open Set Function Topology Manifold
open scoped ContDiff Manifold BigOperators
namespace GC10Primitive1085
theorem average_compact_support {X:Type*} [TopologicalSpace X]
 (C:Chart X) (K:Set E) (kc:IsCompact K) (kd:K⊆C.domain)
 (f:E→ℝ) (fz:∀y∉K,f y=0) :
 ∃L:Set E,IsCompact L ∧ L⊆C.domain ∧
  ∀y∈C.domain,y∉L→average C f y=0 :=by
 classical
 let :NeZero C.order:=⟨C.order_pos.ne'⟩
 let L:Set E:=⋃a:ZMod C.order,C.deck a '' K
 have lc:IsCompact L:=isCompact_iUnion (fun a=>kc.image_of_continuousOn ((C.deck_smooth a).continuousOn.mono kd))
 have ld:L⊆C.domain:=by
  intro y hy
  obtain ⟨a,w,hw,rfl⟩:=Set.mem_iUnion.mp hy
  exact C.deck_mem a w (kd hw)
 refine ⟨L,lc,ld,?_⟩
 intro y hy hn
 have nz:∀a:ZMod C.order,C.deck a y∉K:=by
  intro a ha
  apply hn
  apply Set.mem_iUnion.mpr
  refine ⟨-a,C.deck a y,ha,?_⟩
  rw [←C.deck_add (-a) a y hy,neg_add_cancel,C.deck_zero y hy]
 have zero:∀a:ZMod C.order,f (C.deck a y)=0:=fun a=>fz _ (nz a)
 unfold average
 simp only [zero,Finset.sum_const_zero,zero_div]
end GC10Primitive1085
