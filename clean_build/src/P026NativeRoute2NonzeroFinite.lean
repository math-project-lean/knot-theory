import P026NativeRoute2NonzeroSurface

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDSectors

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026NativeRoute2

universe u v
variable {ι : Type v} {N : ι → Type} {M : Type}
  [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace (Model 2) (N i)]
  [∀ i, IsManifold (𝓡 2) ∞ (N i)] [∀ i, CompactSpace (N i)]
  [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

/-- Remove zeros on finitely many actual compact embedded surfaces. Earlier
surface images and the prescribed original closed set are preserved exactly. -/
theorem exists_nonzero_on_finiteCompactSurfaces
    (B : NativeSU2Bundle.{u} M) (f : (i : ι) → N i → M)
    (hf : ∀ i, ContMDiff (𝓡 2) (𝓡 4) ∞ (f i))
    (hfi : ∀ i, Injective (f i))
    (s : (x : M) → B.Fiber x)
    (hs : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, s x⟩ : TotalSpace SU2Model B.Fiber)))
    (D : Set M) (hD : IsClosed D) (hsD : ∀ x ∈ D, s x ≠ 0)
    (t : Finset ι) :
    ∃ s' : (x : M) → B.Fiber x,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, s' x⟩ : TotalSpace SU2Model B.Fiber)) ∧
      (∀ x ∈ D, s' x = s x) ∧
      ∀ i ∈ t, ∀ q : N i, s' (f i q) ≠ 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      exact ⟨s, hs, fun _ _ => rfl, by simp⟩
  | @insert a t ha ih =>
      obtain ⟨s₀, hs₀, hD₀, hnz₀⟩ := ih
      let D' : Set M := D ∪ ⋃ i ∈ t, range (f i)
      have hD' : IsClosed D' := hD.union
        (isClosed_biUnion_finset (fun i _ => (isCompact_range (hf i).continuous).isClosed))
      have hsD' : ∀ x ∈ D', s₀ x ≠ 0 := by
        intro x hx
        rcases hx with hx | hx
        · rw [hD₀ x hx]
          exact hsD x hx
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          obtain ⟨hit, hix⟩ := mem_iUnion.mp hi
          obtain ⟨q, rfl⟩ := hix
          exact hnz₀ i hit q
      obtain ⟨s₁, hs₁, hD₁, hnz₁⟩ := exists_nonzero_on_compactSurface
        B (f a) (hf a) (hfi a) s₀ hs₀ D' hD' hsD'
      refine ⟨s₁, hs₁, ?_, ?_⟩
      · intro x hx
        exact (hD₁ x (Or.inl hx)).trans (hD₀ x hx)
      · intro i hi q
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact hnz₁ q
        · have hx : f i q ∈ D' := Or.inr
            (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hit, ⟨q, rfl⟩⟩⟩)
          rw [hD₁ _ hx]
          exact hnz₀ i hit q

theorem exists_nonzero_on_allCompactSurfaces [Fintype ι]
    (B : NativeSU2Bundle.{u} M) (f : (i : ι) → N i → M)
    (hf : ∀ i, ContMDiff (𝓡 2) (𝓡 4) ∞ (f i))
    (hfi : ∀ i, Injective (f i))
    (s : (x : M) → B.Fiber x)
    (hs : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, s x⟩ : TotalSpace SU2Model B.Fiber)))
    (D : Set M) (hD : IsClosed D) (hsD : ∀ x ∈ D, s x ≠ 0) :
    ∃ s' : (x : M) → B.Fiber x,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, s' x⟩ : TotalSpace SU2Model B.Fiber)) ∧
      (∀ x ∈ D, s' x = s x) ∧ ∀ i, ∀ q : N i, s' (f i q) ≠ 0 := by
  obtain ⟨s', hs', hD', hnz⟩ := exists_nonzero_on_finiteCompactSurfaces
    B f hf hfi s hs D hD hsD Finset.univ
  exact ⟨s', hs', hD', fun i => hnz i (Finset.mem_univ i)⟩

#print axioms exists_nonzero_on_finiteCompactSurfaces
#print axioms exists_nonzero_on_allCompactSurfaces

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026NativeRoute2
end
