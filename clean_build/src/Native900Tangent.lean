import Native900Inverse
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E F H M:Type*}
 [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
 [TopologicalSpace H] (I:ModelWithCorners ℝ F H)
 [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem native900_tangent_smooth
 (f:E→M) (q:M→E) (S:Set E) (T:Set M)
 (oS:IsOpen S) (oT:IsOpen T)
 (sf:ContMDiffOn 𝓘(ℝ,E) I ∞ f S)
 (sq:ContMDiffOn I 𝓘(ℝ,E) ∞ q T) (k:ℕ) :
 ContMDiffOn (𝓘(ℝ,E)).tangent I.tangent k (tangentMap 𝓘(ℝ,E) I f)
   (Bundle.TotalSpace.proj ⁻¹' S) ∧
 ContMDiffOn I.tangent (𝓘(ℝ,E)).tangent k (tangentMap I 𝓘(ℝ,E) q)
   (Bundle.TotalSpace.proj ⁻¹' T) := by
 constructor
 · have h:=sf.contMDiffOn_tangentMapWithin (m:=k) (by simp) oS.uniqueMDiffOn
   apply h.congr
   intro v hv
   simp only [tangentMap, tangentMapWithin]
   congr 1
   rw [mfderivWithin_of_mem_nhds (oS.mem_nhds hv)]
 · have h:=sq.contMDiffOn_tangentMapWithin (m:=k) (by simp) oT.uniqueMDiffOn
   apply h.congr
   intro v hv
   simp only [tangentMap, tangentMapWithin]
   congr 1
   rw [mfderivWithin_of_mem_nhds (oT.mem_nhds hv)]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
