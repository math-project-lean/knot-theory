import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11
noncomputable section
set_option autoImplicit false
open Set Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open GC02 GC03 GC07 GC11
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [CompactSpace Y] [T2Space Y]
theorem actual_closed_double_native_data (L : E ≃L[ℝ] Coord 4) (G : FibreTensor (M:=Y) 𝓘(ℝ,E))
    (sm : ChartSmoothTensorOn 𝓘(ℝ,E) G univ) (sy : ∀ q u v,G q u v = G q v u) (pos : ∀ q v,v ≠ 0 → 0 < G q v v)
    (V : Y → Set Y) (vo : ∀ p,IsOpen (V p)) (vp : ∀ p,p ∈ V p) (R : Y → E →L[ℝ] E) (s : Y → Y → ℝ)
    (rc : ∀ p,∀ y ∈ V p,0 < (R p).det * s p y) : GC11Data L G univ univ ∅ (fun _ => 0) R s := by
  obtain ⟨S,a,balls,cover,inter⟩ := finite_global_native_cover 𝓘(ℝ,E) G sm sy pos univ isCompact_univ (fun p => ordinaryManifoldChart L p.val)
    (fun p => ordinaryManifoldChart_center L p.val) (fun _ => univ) (fun _ => isOpen_univ) (fun _ => mem_univ _)
  let D : GC07Data 𝓘(ℝ,E) 4 G univ univ ∅ (fun _ => 0) :=
    ⟨a,S,fun p => ⟨_,(balls p).1⟩,fun p => (balls p).2.1,fun p => (balls p).2.2.1,
      fun _ _ => subset_univ _,fun _ h => (h (mem_univ _)).elim,cover,cover,
      fun J hj => ⟨inter J hj,by simpa using inter J hj,by simpa using inter J hj⟩,
      fun _ p _ hp => (hp (mem_univ _)).elim⟩
  exact buildGC11 L G sm sy pos D (fun _ => ⟨rfl,rfl,rfl,rfl⟩) V vo vp R s rc
#print axioms actual_closed_double_native_data
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
