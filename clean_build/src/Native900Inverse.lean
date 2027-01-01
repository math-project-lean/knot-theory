import Native900Gate
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E F H M:Type*}
 [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
 [TopologicalSpace H] (I:ModelWithCorners ℝ F H)
 [TopologicalSpace M] [ChartedSpace H M]

theorem native900_inverse_mfderiv
 (f:E→M) (q:M→E) (S:Set E) (T:Set M)
 (oS:IsOpen S) (oT:IsOpen T)
 (sf:ContMDiffOn 𝓘(ℝ,E) I ∞ f S)
 (sq:ContMDiffOn I 𝓘(ℝ,E) ∞ q T)
 (ft:MapsTo f S T) (qs:MapsTo q T S)
 (left:LeftInvOn q f S) (right:RightInvOn q f T) :
 (∀x∈S, (mfderiv I 𝓘(ℝ,E) q (f x)).comp (mfderiv 𝓘(ℝ,E) I f x)
   = ContinuousLinearMap.id ℝ E) ∧
 (∀y∈T, (mfderiv 𝓘(ℝ,E) I f (q y)).comp (mfderiv I 𝓘(ℝ,E) q y)
   = ContinuousLinearMap.id ℝ F) := by
 constructor
 · intro x hx
   have eq : (q ∘ f)=ᶠ[𝓝 x] id := by
     filter_upwards [oS.mem_nhds hx] with z hz
     exact left hz
   have deq := eq.mfderiv_eq (I:=𝓘(ℝ,E)) (I':=𝓘(ℝ,E))
   rw [mfderiv_comp x
     ((sq.contMDiffAt (oT.mem_nhds (ft hx))).mdifferentiableAt (by simp))
     ((sf.contMDiffAt (oS.mem_nhds hx)).mdifferentiableAt (by simp))] at deq
   exact deq.trans (by rw [mfderiv_id]; ext v; rfl)
 · intro y hy
   have eq : (f ∘ q)=ᶠ[𝓝 y] id := by
     filter_upwards [oT.mem_nhds hy] with z hz
     exact right hz
   have deq := eq.mfderiv_eq (I:=I) (I':=I)
   rw [mfderiv_comp y
     ((sf.contMDiffAt (oS.mem_nhds (qs hy))).mdifferentiableAt (by simp))
     ((sq.contMDiffAt (oT.mem_nhds hy)).mdifferentiableAt (by simp))] at deq
   exact deq.trans (by rw [mfderiv_id]; ext v; rfl)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
