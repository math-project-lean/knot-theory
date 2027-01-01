import Primitive1085Descent
noncomputable section
set_option autoImplicit false
open Set Function Topology Manifold
open scoped ContDiff Manifold BigOperators
namespace GC10Primitive1085
variable {X:Type*} [TopologicalSpace X] {N:ℕ}
theorem cross_germ (A:Atlas X N) (i j:Fin N) (f:E→ℝ)
 (sm:ContDiffOn ℝ ∞ f (A.chart i).domain)
 (inv:∀a y,y∈(A.chart i).domain → f ((A.chart i).deck a y)=f y)
 (z:E) (hz:z∈(A.chart j).domain)
 (inside:(A.chart j).projection z∈(A.chart i).projection '' (A.chart i).domain):
 ContDiffAt ℝ ∞ (descend (A.chart i) f∘(A.chart j).projection) z :=by
 obtain ⟨w,hw,same⟩:=inside
 obtain ⟨a,ha,_hit,_src,trg,asm,pr⟩:=A.lift j i z w hz hw same.symm
 have smc:ContDiffOn ℝ ∞ (f∘a) a.source:=sm.comp asm (fun y hy=>trg (a.map_source hy))
 have eq:(descend (A.chart i) f∘(A.chart j).projection)=ᶠ[𝓝 z] (f∘a):=by
  filter_upwards [a.open_source.mem_nhds ha] with y hy
  change descend (A.chart i) f ((A.chart j).projection y)=f (a y)
  rw [←pr y hy]
  exact descend_readback _ f inv _ (trg (a.map_source hy))
 exact (smc.contDiffAt (a.open_source.mem_nhds ha)).congr_of_eventuallyEq eq

theorem zero_germ [T2Space X] (A:Atlas X N) (i j:Fin N) (f:E→ℝ) (K:Set E)
 (kc:IsCompact K) (kd:K⊆(A.chart i).domain)
 (zero:∀y∈(A.chart i).domain,y∉K → f y=0)
 (z:E) (hz:z∈(A.chart j).domain)
 (outside:(A.chart j).projection z∉(A.chart i).projection '' K):
 (descend (A.chart i) f∘(A.chart j).projection)=ᶠ[𝓝 z] (fun _=>0) :=by
 have closed:IsClosed ((A.chart i).projection '' K):=(image_compact_closed (A.chart i) K kc kd).2.1
 have co:ContinuousAt (A.chart j).projection z:=
  (A.chart j).projection_continuous.continuousAt ((A.chart j).domain_open.mem_nhds hz)
 have ev:∀ᶠ y in 𝓝 z,(A.chart j).projection y∉(A.chart i).projection '' K:=
  co (closed.isOpen_compl.mem_nhds outside)
 filter_upwards [ev] with y hy
 exact descend_outside _ f K zero _ hy
#print axioms cross_germ
#print axioms zero_germ
end GC10Primitive1085
