import Primitive1085AllChartSeedV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped ContDiff Manifold BigOperators
namespace GC10Primitive1085
variable {X:Type*} [TopologicalSpace X] {N:ℕ}
theorem positive_seed [T2Space X] (A:Atlas X N) (q:X):
 ∃(i:Fin N)(L:Set X)(F:X→ℝ),IsCompact L ∧ IsClosed L ∧
 L⊆(A.chart i).projection '' (A.chart i).domain ∧ Continuous F ∧ F q=1 ∧
 (∀y,0≤F y) ∧ (∀y,y∉L → F y=0) ∧
 ∀j:Fin N,ContDiffOn ℝ ∞ (F∘(A.chart j).projection) (A.chart j).domain :=by
 obtain ⟨i,z,hz,eq⟩:=A.covers q
 obtain ⟨L,f,lc,lcl,sub,one,zero,sm⟩:=all_chart_seed A i z hz
 have co:=coarse_continuous A f sm
 refine ⟨i,L,(fun y=>f y*f y),lc,lcl,sub,co.mul co,?_,?_,?_,?_⟩
 · change f q*f q=1
   rw [←eq,one]; norm_num
 · intro y; exact mul_self_nonneg (f y)
 · intro y hy
   change f y*f y=0
   rw [zero y hy,mul_zero]
 · intro j; exact (sm j).mul (sm j)
#print axioms positive_seed
end GC10Primitive1085
