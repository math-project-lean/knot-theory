import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
open GC02 GC03 GC07
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℝ,E) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- The four-dimensional native branch, constructed from the original
metric and local geodesic-ball theorem.  No global duality is an input. -/
theorem original_closed_four_finite_cover
    (dim : Module.finrank ℝ E = 4) {P : Type*} (physical : P) :
    let D := buildGC02 (M:=Y) (B:=Y) 𝓘(ℝ,E) 𝓘(ℝ,E) (Or.inr dim) none physical
    ∃ (e : E ≃L[ℝ] Coord 4) (S : ↥(univ : Set Y) → Set Y)
      (a : Finset ↥(univ : Set Y)),
      D.metric = D.background ∧ D.retainedPhysical = physical ∧
      (∀ p : ↥(univ : Set Y), IsNativeBallAt 𝓘(ℝ,E) D.metric (ordinaryManifoldChart e p.val)
        p.val (S p) ∧ IsOpen (S p) ∧ p.val ∈ S p) ∧
      (univ : Set Y) ⊆ ⋃ p ∈ a, S p ∧
      ∀ J : Set ↥(univ : Set Y), J.Nonempty →
        GeodesicBallLaws (m:=4) 𝓘(ℝ,E) D.metric (⋂ p ∈ J, S p) := by
  intro D
  let e : E ≃L[ℝ] Coord 4 :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa [Coord] using dim)
  obtain ⟨S,a,balls,cover,inter⟩ :=
    finite_global_native_cover 𝓘(ℝ,E) D.metric D.metric_smooth
      D.metric_symm D.metric_pos univ isCompact_univ
      (fun p => ordinaryManifoldChart e p.val)
      (fun p => ordinaryManifoldChart_center e p.val)
      (fun _ => univ) (fun _ => isOpen_univ) (fun _ => mem_univ _)
  exact ⟨e,S,a,D.no_collar rfl,D.physical_unchanged,
    fun p => ⟨(balls p).1,(balls p).2.1,(balls p).2.2.1⟩,cover,inter⟩

/-- The actual GC07 finite-cover data for a closed four-manifold,
including all nonempty indexed intersections of the same native balls. -/
theorem original_closed_four_GC07
    (dim : Module.finrank ℝ E = 4) {P : Type*} (physical : P) :
    let D := buildGC02 (M:=Y) (B:=Y) 𝓘(ℝ,E) 𝓘(ℝ,E) (Or.inr dim) none physical
    Nonempty (GC07Data 𝓘(ℝ,E) 4 D.metric univ univ ∅ (fun _ => 0)) := by
  intro D
  obtain ⟨e,S,a,_,_,balls,cover,inter⟩ :=
    original_closed_four_finite_cover (Y:=Y) dim physical
  exact ⟨⟨a,S,fun p => ⟨_,(balls p).1⟩,fun p => (balls p).2.1,
    fun p => (balls p).2.2,fun _ _ => subset_univ _,
    fun _ h => (h (mem_univ _)).elim,cover,cover,
    fun J hj => ⟨inter J hj,by simpa using inter J hj,by simpa using inter J hj⟩,
    fun _ p _ hp => (hp (mem_univ _)).elim⟩⟩

#print axioms original_closed_four_finite_cover
#print axioms original_closed_four_GC07
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
