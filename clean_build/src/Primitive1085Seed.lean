import Primitive1085Compact
noncomputable section
set_option autoImplicit false
open Set Function Topology Manifold
open scoped ContDiff Manifold BigOperators
namespace GC10Primitive1085
theorem invariant_seed {X:Type*} [TopologicalSpace X] (C:Chart X)
 (z:E) (hz:z∈C.domain):
 ∃(L:Set E)(f:E→ℝ),IsCompact L ∧ L⊆C.domain ∧
  ContDiffOn ℝ ∞ f C.domain ∧ (∀y,f y∈Icc 0 1) ∧ f z=1 ∧
  (∀(a:ZMod C.order)y,y∈C.domain → f (C.deck a y)=f y) ∧
  (∀y∈C.domain,y∉L → f y=0) :=by
 obtain ⟨K,f,kc,kd,sf,rf,orb,fz⟩:=orbit_bump C z hz
 obtain ⟨L,lc,ld,lz⟩:=average_compact_support C K kc kd f fz
 refine ⟨L,average C f,lc,ld,average_smooth C f sf,average_range C f rf,
  average_one C f z orb,?_,lz⟩
 intro a y hy
 exact average_invariant C f a y hy
#print axioms invariant_seed
end GC10Primitive1085
