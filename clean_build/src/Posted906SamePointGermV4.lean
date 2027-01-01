import Posted906GateV2
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03 GG01 GG25Canonical
/-- Recover all parameter evaluations as genuine germs, not at a single point.
The inverse is that of the registered source embedding and all expressions use
the very same k and P/j, with no new extension selected. -/
theorem posted906_same_source_chart
 {A V M T Y:Type*} [TopologicalSpace A] [TopologicalSpace V] [TopologicalSpace M]
 (q:A) (s:A→V) (hs:IsOpenEmbedding s) (t:A→M) (k:A→T) (physical:M→Y) (cap:T→Y)
 (rep:V→M) (N:Set V) (on':IsOpen N) (hn:s q∈N)
 (same:∀q':A,s q'∈N→ rep (s q')=t q')
 (read:∀q':A,physical (t q')=cap (k q')) :
 let _:Nonempty A := ⟨q⟩
 let J:=hs.toOpenPartialHomeomorph s
 let k₀:=k ∘ J.symm
 (k₀ (s q)=k q) ∧ (physical ∘ rep) =ᶠ[𝓝 (s q)] (cap ∘ k₀) := by
 intro _inst J k₀
 refine ⟨congrArg k (J.left_inv (mem_univ q)),?_⟩
 have mem:s q∈J.target:=J.map_source (mem_univ q)
 filter_upwards [J.open_target.mem_nhds mem,on'.mem_nhds hn] with y hy hN
 have r:s (J.symm y)=y:=J.right_inv hy
 change physical (rep y)=cap (k (J.symm y))
 calc
  physical (rep y)=physical (rep (s (J.symm y))) := congrArg (fun v=>physical (rep v)) r.symm
  _=physical (t (J.symm y)) := congrArg physical (same _ (r.symm ▸ hN))
  _=cap (k (J.symm y)) := read _
#print axioms posted906_same_source_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
