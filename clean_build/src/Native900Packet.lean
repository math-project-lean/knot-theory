import Native900AllSlots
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

def Native900Slots (f:E→M) (q:M→E) (S:Set E) (T:Set M) : Prop :=
 (∀x∈S, (mfderiv I 𝓘(ℝ,E) q (f x)).comp (mfderiv 𝓘(ℝ,E) I f x)
   = ContinuousLinearMap.id ℝ E) ∧
 (∀y∈T, (mfderiv 𝓘(ℝ,E) I f (q y)).comp (mfderiv I 𝓘(ℝ,E) q y)
   = ContinuousLinearMap.id ℝ F) ∧
 (∀x∈S, ∀v:E, mfderiv I 𝓘(ℝ,E) q (f x) (mfderiv 𝓘(ℝ,E) I f x v)=v) ∧
 (∀y∈T, ∀v:F, mfderiv 𝓘(ℝ,E) I f (q y) (mfderiv I 𝓘(ℝ,E) q y v)=v) ∧
 MapsTo (tangentMap 𝓘(ℝ,E) I f) (Bundle.TotalSpace.proj ⁻¹' S) (Bundle.TotalSpace.proj ⁻¹' T) ∧
 MapsTo (tangentMap I 𝓘(ℝ,E) q) (Bundle.TotalSpace.proj ⁻¹' T) (Bundle.TotalSpace.proj ⁻¹' S) ∧
 ∀k:ℕ, ContMDiffOn (𝓘(ℝ,E)).tangent I.tangent k (tangentMap 𝓘(ℝ,E) I f)
   (Bundle.TotalSpace.proj ⁻¹' S) ∧
 ContMDiffOn I.tangent (𝓘(ℝ,E)).tangent k (tangentMap I 𝓘(ℝ,E) q)
   (Bundle.TotalSpace.proj ⁻¹' T)

theorem native900_primitive_packet
 (es:GC03.Coord 4 ≃L[ℝ] E)
 (P:OpenPartialHomeomorph (GC03.Coord 4) (GC03.Coord 4))
 (j:OpenPartialHomeomorph (GC03.Coord 4) M) (A:Set (GC03.Coord 4))
 (sf:ContMDiffOn 𝓘(ℝ,E) I ∞ (native895Forward es P j) (es '' A))
 (sq:ContMDiffOn I 𝓘(ℝ,E) ∞ (native895Inverse es P j) (j '' (P '' A)))
 (oS:IsOpen (es '' A)) (oT:IsOpen (j '' (P '' A)))
 (left:LeftInvOn (native895Inverse es P j) (native895Forward es P j) (es '' A))
 (right:RightInvOn (native895Inverse es P j) (native895Forward es P j) (j '' (P '' A))) :
 Native900Slots I (native895Forward es P j) (native895Inverse es P j) (es '' A) (j '' (P '' A)) := by
 have maps:=native900_primitive_mapsTo es P j A left
 have h:=native900_inverse_mfderiv I _ _ _ _ oS oT sf sq maps.1 maps.2 left right
 have slots:=native900_all_slots I _ _ _ _ oS oT sf sq maps.1 maps.2 left right
 exact ⟨h.1,h.2,slots.1,slots.2.1,slots.2.2.1,slots.2.2.2,
   fun k=>native900_tangent_smooth I _ _ _ _ oS oT sf sq k⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
