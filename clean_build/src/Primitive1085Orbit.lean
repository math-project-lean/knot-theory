import Primitive1085Chart
noncomputable section
set_option autoImplicit false
open Set Function Topology Manifold
open scoped ContDiff Manifold BigOperators
namespace GC10Primitive1085
theorem orbit_bump {X:Type*} [TopologicalSpace X] (C:Chart X) (z:E) (hz:z∈C.domain) :
 ∃(K:Set E)(f:E→ℝ),IsCompact K ∧ K⊆C.domain ∧
  ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f ∧ (∀y,f y∈Icc 0 1) ∧
  (∀a:ZMod C.order,f (C.deck a z)=1) ∧
  (∀y∉K,f y=0) :=by
 classical
 let : NeZero C.order:=⟨C.order_pos.ne'⟩
 let A:Set E:=range (fun a:ZMod C.order=>C.deck a z)
 have ac:IsCompact A:=(Set.finite_range _).isCompact
 have sub:A⊆C.domain:=by
  rintro _ ⟨a,rfl⟩
  exact C.deck_mem a z hz
 obtain ⟨K,kc,ak,kd⟩:=exists_compact_between ac C.domain_open sub
 obtain ⟨f,zero,one,rangef⟩:=exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ,E)
  (n:=(⊤:ℕ∞)) (s:=(interior K)ᶜ) (t:=A) isOpen_interior.isClosed_compl ac.isClosed
   (Set.disjoint_left.mpr (fun y hy ha=>hy (ak ha)))
 refine ⟨K,f,kc,kd,f.contMDiff,rangef,?_,?_⟩
 · intro a
   exact one ⟨a,rfl⟩
 · intro y hy
   exact zero (fun h=>hy (interior_subset h))
#print axioms orbit_bump
end GC10Primitive1085
