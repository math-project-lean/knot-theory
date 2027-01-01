import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07GlobalNativeCover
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
/-- No puncture, boundary term, or surface good-cover input. This constructor
can be specialized to the original Σ once its own closed smooth atlas is supplied. -/
theorem closed_surface_finite_cover (dim : Module.finrank ℝ E = 2) {P : Type*} (physical : P) :
    let D := buildGC02 (M:=Y) (B:=Y) 𝓘(ℝ,E) 𝓘(ℝ,E) (Or.inl dim) none physical
    ∃ (e : E ≃L[ℝ] Coord 2) (S : ↥(univ : Set Y) → Set Y) (a : Finset ↥(univ : Set Y)),
      D.metric = D.background ∧ D.retainedPhysical = physical ∧
      (∀ p : ↥(univ : Set Y), IsNativeBallAt 𝓘(ℝ,E) D.metric (ordinaryManifoldChart e p.val) p.val (S p) ∧ IsOpen (S p) ∧ p.val ∈ S p) ∧
      (univ : Set Y) ⊆ ⋃ p ∈ a, S p ∧
      ∀ J : Set ↥(univ : Set Y), J.Nonempty → GeodesicBallLaws (m:=2) 𝓘(ℝ,E) D.metric (⋂ p ∈ J, S p) := by
  intro D
  let e : E ≃L[ℝ] Coord 2 := ContinuousLinearEquiv.ofFinrankEq (by simpa [Coord] using dim)
  obtain ⟨S,a,balls,cover,inter⟩ := finite_global_native_cover 𝓘(ℝ,E) D.metric D.metric_smooth
    D.metric_symm D.metric_pos univ isCompact_univ (fun p => ordinaryManifoldChart e p.val)
    (fun p => ordinaryManifoldChart_center e p.val) (fun _ => univ) (fun _ => isOpen_univ) (fun _ => mem_univ _)
  exact ⟨e,S,a,D.no_collar rfl,D.physical_unchanged,fun p => ⟨(balls p).1,(balls p).2.1,(balls p).2.2.1⟩,cover,inter⟩
#print axioms closed_surface_finite_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
