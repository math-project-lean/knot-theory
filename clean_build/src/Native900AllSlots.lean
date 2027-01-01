import Native900Tangent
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

theorem native900_all_slots
 (f:E→M) (q:M→E) (S:Set E) (T:Set M)
 (oS:IsOpen S) (oT:IsOpen T)
 (sf:ContMDiffOn 𝓘(ℝ,E) I ∞ f S)
 (sq:ContMDiffOn I 𝓘(ℝ,E) ∞ q T)
 (ft:MapsTo f S T) (qs:MapsTo q T S)
 (left:LeftInvOn q f S) (right:RightInvOn q f T) :
 (∀x∈S, ∀v:E, mfderiv I 𝓘(ℝ,E) q (f x) (mfderiv 𝓘(ℝ,E) I f x v)=v) ∧
 (∀y∈T, ∀v:F, mfderiv 𝓘(ℝ,E) I f (q y) (mfderiv I 𝓘(ℝ,E) q y v)=v) ∧
 MapsTo (tangentMap 𝓘(ℝ,E) I f) (Bundle.TotalSpace.proj ⁻¹' S) (Bundle.TotalSpace.proj ⁻¹' T) ∧
 MapsTo (tangentMap I 𝓘(ℝ,E) q) (Bundle.TotalSpace.proj ⁻¹' T) (Bundle.TotalSpace.proj ⁻¹' S) := by
 have h:=native900_inverse_mfderiv I f q S T oS oT sf sq ft qs left right
 refine ⟨?_,?_,?_,?_⟩
 · intro x hx v
   exact congrArg (fun L:E→L[ℝ]E=>L v) (h.1 x hx)
 · intro y hy v
   exact congrArg (fun L:F→L[ℝ]F=>L v) (h.2 y hy)
 · intro v hv
   exact ft hv
 · intro v hv
   exact qs hv

theorem native900_primitive_mapsTo
 (es:GC03.Coord 4 ≃L[ℝ] E)
 (P:OpenPartialHomeomorph (GC03.Coord 4) (GC03.Coord 4))
 (j:OpenPartialHomeomorph (GC03.Coord 4) M) (A:Set (GC03.Coord 4))
 (left:LeftInvOn (native895Inverse es P j) (native895Forward es P j) (es '' A)) :
 MapsTo (native895Forward es P j) (es '' A) (j '' (P '' A)) ∧
 MapsTo (native895Inverse es P j) (j '' (P '' A)) (es '' A) := by
 constructor
 · rintro _ ⟨x,hx,rfl⟩
   exact ⟨P x,⟨x,hx,rfl⟩,by simp [native895Forward]⟩
 · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
   have h:=left (show es x∈es '' A from ⟨x,hx,rfl⟩)
   have eq : native895Forward es P j (es x)=j (P x) := by simp [native895Forward]
   rw [eq] at h
   rw [h]
   exact ⟨x,hx,rfl⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
