import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11
noncomputable section
set_option autoImplicit false
open Set Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
open GC02 GC03 GC07
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [CompactSpace Y] [T2Space Y]
/-- Finitecap DG06's compact diagonal support is enlarged *inside the requested
8D neighborhood*, and pulling back the same rectangle hull gives a cofinal base
support. This does not assert DG06's independent cap-product identity. -/
theorem diagonal_radial_support_from_GC11 {L : E ≃L[ℝ] Coord 4} {G : FibreTensor (M:=Y) 𝓘(ℝ,E)}
    {F N C : Set Y} {h : Y → ℝ} {R : Y → E →L[ℝ] E} {s : Y → Y → ℝ}
    (D : GC11Data L G F N C h R s) (K : Set Y) (kc : IsCompact K)
    (U : Set (Y × Y)) (uo : IsOpen U) (diagU : ∀ p ∈ K,(p,p) ∈ U) :
    let diag := fun y : Y => (y,y)
    let X := diag '' K
    ∃ (A : (p : X) → ClosedNativePatch 𝓘(ℝ,E) G (ordinaryManifoldChart L p.val.1) p.val.1)
      (B : (p : X) → ClosedNativePatch 𝓘(ℝ,E) G (ordinaryManifoldChart L p.val.2) p.val.2) (a : Finset X),
      let Z := ⋃ p ∈ a,(A p).carrier ×ˢ (B p).carrier
      X ⊆ interior Z ∧ IsCompact Z ∧ closure Z ⊆ U ∧
      K ⊆ interior (diag ⁻¹' Z) ∧ IsCompact (diag ⁻¹' Z) ∧
      closure (diag ⁻¹' Z) ⊆ diag ⁻¹' U := by
  intro diag X
  have dc : Continuous diag := continuous_id.prodMk continuous_id
  have ku : X ⊆ U := by rintro _ ⟨y,hy,rfl⟩; exact diagU _ hy
  obtain ⟨A,B,a,_,⟨inside,zc,sub⟩,_⟩ := D.product_eight rfl L X U (kc.image dc) uo ku
  let Z := ⋃ p ∈ a,(A p).carrier ×ˢ (B p).carrier
  have pc : IsClosed (diag ⁻¹' Z) := zc.isClosed.preimage dc
  refine ⟨A,B,a,inside,zc,sub,?_,pc.isCompact,?_⟩
  · intro y hy
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset ((isOpen_interior.preimage dc).mem_nhds (inside ⟨y,hy,rfl⟩))
      (preimage_mono interior_subset)
  · rw [pc.closure_eq]; exact preimage_mono (subset_closure.trans sub)
#print axioms diagonal_radial_support_from_GC11
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
