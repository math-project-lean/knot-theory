import Primitive1085Continuous
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped ContDiff Manifold BigOperators
namespace GC10Primitive1085
variable {X:Type*} [TopologicalSpace X] {N:ℕ}
theorem all_chart_seed [T2Space X] (A:Atlas X N) (i:Fin N) (z:E) (hz:z∈(A.chart i).domain):
 ∃(L:Set X)(F:X→ℝ),IsCompact L ∧ IsClosed L ∧
 L⊆(A.chart i).projection '' (A.chart i).domain ∧
 F ((A.chart i).projection z)=1 ∧ (∀q,q∉L → F q=0) ∧
 ∀j:Fin N,ContDiffOn ℝ ∞ (F∘(A.chart j).projection) (A.chart j).domain :=by
 obtain ⟨K,f,kc,kd,sm,_rg,one,inv,zero⟩:=invariant_seed (A.chart i) z hz
 obtain ⟨ic,icl,sub⟩:=image_compact_closed (A.chart i) K kc kd
 refine ⟨(A.chart i).projection '' K,descend (A.chart i) f,ic,icl,sub,?_,?_,?_⟩
 · exact (descend_readback _ f inv z hz).trans one
 · intro q hq; exact descend_outside _ f K zero q hq
 · intro j y hy
   apply ContDiffAt.contDiffWithinAt
   by_cases inside:(A.chart j).projection y∈(A.chart i).projection '' (A.chart i).domain
   · exact cross_germ A i j f sm inv y hy inside
   · have out:(A.chart j).projection y∉(A.chart i).projection '' K:=fun h=>inside (sub h)
     exact contDiffAt_const.congr_of_eventuallyEq (zero_germ A i j f K kc kd zero y hy out)

#print axioms all_chart_seed
end GC10Primitive1085
