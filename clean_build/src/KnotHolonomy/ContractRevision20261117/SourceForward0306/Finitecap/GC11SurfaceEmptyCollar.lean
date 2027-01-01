import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11CompactNativeRefinement
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07OrdinaryManifoldChart
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
open GC02 GC03
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [CompactSpace Y] [T2Space Y]
/-- A dimension-two specialization, with deliberately no claim that the original Sigma atlas has been bound. -/
theorem surface_cofinal_native_pieces (dim : Module.finrank ℝ E = 2) {P : Type*} (physical : P)
    (K U : Set Y) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    let D := buildGC02 (M:=Y) (B:=Y) 𝓘(ℝ,E) 𝓘(ℝ,E) (Or.inl dim) none physical
    ∃ (e : E ≃L[ℝ] Coord 2) (s : K → Set Y) (a : Finset K),
      D.metric = D.background ∧ D.retainedPhysical = physical ∧
      (∀ p : K, IsNativeBallAt 𝓘(ℝ,E) D.metric (ordinaryManifoldChart e p.val) p.val (s p) ∧
        IsOpen (s p) ∧ p.val ∈ s p ∧ closure (s p) ⊆ U) ∧
      K ⊆ interior (GC11.hull s a) ∧ IsCompact (GC11.hull s a) ∧ closure (GC11.hull s a) ⊆ U ∧
      ∀ J : Set K, J.Nonempty → GeodesicBallLaws (m:=2) 𝓘(ℝ,E) D.metric (⋂ p ∈ J,s p) := by
  intro D
  let e : E ≃L[ℝ] Coord 2 := ContinuousLinearEquiv.ofFinrankEq (by simpa [Coord] using dim)
  obtain ⟨s,a,v,w,balls,_,inside,cc,sub,inter⟩ := GC11.common_native_refinement 𝓘(ℝ,E) D.metric
    D.metric_smooth D.metric_symm D.metric_pos hK hU hKU (fun p => ordinaryManifoldChart e p.val)
    (fun p => ordinaryManifoldChart_center e p.val)
    (fun _ : Unit => (univ : Set Y)) (fun _ : Unit => (univ : Set Y)) (fun _ => isOpen_univ) (fun _ => isOpen_univ)
    (fun _ _ => mem_iUnion.mpr ⟨(),mem_univ _⟩) (fun _ _ => mem_iUnion.mpr ⟨(),mem_univ _⟩)
  exact ⟨e,s,a,D.no_collar rfl,D.physical_unchanged,fun p => ⟨(balls p).1,(balls p).2.1,(balls p).2.2.1,
    fun _ h => ((balls p).2.2.2 h).1.1⟩,inside,cc,sub,inter⟩
#print axioms surface_cofinal_native_pieces
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
