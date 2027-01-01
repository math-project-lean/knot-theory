import Primitive1085CrossSmooth
noncomputable section
set_option autoImplicit false
open Set Function Topology Manifold
open scoped ContDiff Manifold BigOperators
namespace GC10Primitive1085
variable {X:Type*} [TopologicalSpace X] {N:ℕ}
theorem coarse_continuous (A:Atlas X N) (F:X→ℝ)
 (smooth:∀j:Fin N,ContDiffOn ℝ ∞ (F ∘ (A.chart j).projection) (A.chart j).domain) : Continuous F :=by
 rw [continuous_def]
 intro U oU
 rw [isOpen_iff_forall_mem_open]
 intro q hq
 change F q∈U at hq
 obtain ⟨i,z,hz,eq⟩:=A.covers q
 have co:ContinuousAt (F ∘ (A.chart i).projection) z:=
  ((smooth i).contDiffAt ((A.chart i).domain_open.mem_nhds hz)).continuousAt
 have hzU:(F ∘ (A.chart i).projection) z∈U:=by simpa only [Function.comp_apply,eq] using hq
 obtain ⟨W,sub,oW,zW⟩:=mem_nhds_iff.mp (co (oU.mem_nhds hzU))
 refine ⟨(A.chart i).projection '' (W∩(A.chart i).domain),?_,?_,?_⟩
 · rintro _ ⟨y,hy,rfl⟩
   exact sub hy.1
 · exact (A.chart i).projection_open _ (oW.inter (A.chart i).domain_open) inter_subset_right
 · exact ⟨z,⟨zW,hz⟩,eq⟩
#print axioms coarse_continuous
end GC10Primitive1085
