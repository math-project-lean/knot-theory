import P012WholeOriginal

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ContractRevision20261026.NativeActualSurfaceSectionPerturbation

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026NativeRoute2

universe u
variable {N M : Type}
  [TopologicalSpace N] [ChartedSpace (Model 2) N] [IsManifold (𝓡 2) ∞ N]
  [CompactSpace N]
  [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

/-- The actual ambient bump used to perturb a compact embedded two-dimensional
image. Its support stays in one original bundle trivialization and one source
chart, and it vanishes near the prescribed closed set. -/
theorem exists_compactSurfaceFrameBump
    (B : NativeSU2Bundle.{u} M) (f : N → M)
    (hf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (hfi : Injective f)
    (p : N) (D : Set M) (hD : IsClosed D) (hpD : f p ∉ D) :
    ∃ b : M → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ b ∧ b (f p) = 1 ∧
      tsupport b ⊆ (trivializationAt SU2Model B.Fiber (f p)).baseSet ∧
      (∀ q : N, b (f q) ≠ 0 → q ∈ (extChartAt (𝓡 2) p).source) ∧
      (∀ x ∈ D, b x = 0) := by
  let e := trivializationAt SU2Model B.Fiber (f p)
  let C : Set M := e.baseSetᶜ ∪ f '' (extChartAt (𝓡 2) p).sourceᶜ ∪ D
  have hC : IsClosed C :=
    (e.open_baseSet.isClosed_compl.union
      (((isOpen_extChartAt_source (I := 𝓡 2) p).isClosed_compl.isCompact).image
        hf.continuous).isClosed).union hD
  have hpC : f p ∉ C := by
    intro h
    rcases h with (h | ⟨q, hq, hqp⟩) | h
    · exact h (mem_baseSet_trivializationAt SU2Model B.Fiber (f p))
    · have hqp' := hfi hqp
      subst q
      exact hq (mem_extChartAt_source p)
    · exact hpD h
  have hd : Disjoint C {f p} := by
    apply disjoint_left.mpr
    intro x hx hxp
    exact hpC ((mem_singleton_iff.mp hxp) ▸ hx)
  obtain ⟨b, hbzero, hbone, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4) hC isClosed_singleton hd
      (n := (⊤ : ℕ∞))
  have hbC : ∀ x ∈ C, b x = 0 := by
    intro x hx
    exact (hbzero.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  have hbSupp : tsupport (fun x => b x) ⊆ Cᶜ := by
    intro x hx hxc
    have hz := hbzero.filter_mono (nhds_le_nhdsSet hxc)
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx
  refine ⟨b, b.contMDiff, ?_, ?_, ?_, ?_⟩
  · exact (hbone.filter_mono (nhds_le_nhdsSet (mem_singleton (f p)))).self_of_nhds
  · intro x hx
    by_contra he
    exact hbSupp hx (Or.inl (Or.inl he))
  · intro q hq
    by_contra hchart
    exact hq (hbC _ (Or.inl (Or.inr ⟨q, hchart, rfl⟩)))
  · intro x hx
    exact hbC x (Or.inr hx)

/-- Starting with the actual smooth section, remove all zeros on a compact
embedded two-dimensional image. The original section is preserved on the
specified closed set; the perturbation is the original native finite-patch
construction, with all patches supplied above. -/
theorem exists_nonzero_on_compactSurface
    (B : NativeSU2Bundle.{u} M) (f : N → M)
    (hf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (hfi : Injective f)
    (s : (x : M) → B.Fiber x)
    (hs : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, s x⟩ : TotalSpace SU2Model B.Fiber)))
    (D : Set M) (hD : IsClosed D) (hsD : ∀ x ∈ D, s x ≠ 0) :
    ∃ s' : (x : M) → B.Fiber x,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, s' x⟩ : TotalSpace SU2Model B.Fiber)) ∧
      (∀ x ∈ D, s' x = s x) ∧ ∀ q : N, s' (f q) ≠ 0 := by
  let Z : Set N := {q | s (f q) = 0}
  have hquad : Continuous (fun q : N => ‖s (f q)‖ ^ 2) :=
    (B.normSquare_smooth.comp (hs.comp hf)).continuous
  have hZ : IsClosed Z := by
    have heq : Z = (fun q : N => ‖s (f q)‖ ^ 2) ⁻¹' {0} := by
      ext q
      simp [Z]
    rw [heq]
    exact isClosed_singleton.preimage hquad
  have hpatch (p : Z) := exists_compactSurfaceFrameBump B f hf hfi p.val D hD
    (fun hp => hsD (f p.val) hp p.property)
  choose b hb hone hsupp hchart hzero using hpatch
  let U : Z → Set N := fun p => {q | b p (f q) ≠ 0}
  have hU : ∀ p, IsOpen (U p) := by
    intro p
    exact isOpen_ne_fun ((hb p).continuous.comp hf.continuous) continuous_const
  have hcover : Z ⊆ ⋃ p : Z, U p := by
    intro q hq
    refine mem_iUnion.mpr ⟨⟨q, hq⟩, ?_⟩
    change b ⟨q, hq⟩ (f q) ≠ 0
    rw [hone]
    exact one_ne_zero
  obtain ⟨t, ht⟩ := hZ.isCompact.elim_finite_subcover U hU hcover
  obtain ⟨s', hs', hD', hnz⟩ := exists_actualFiniteSurfaceFramePatches B f s hf hs
    (fun p : Z => trivializationAt SU2Model B.Fiber (f p.val)) b
    (fun p : Z => p.val) hb hsupp hchart D hzero t
  refine ⟨s', hs', hD', fun q => hnz q ?_⟩
  by_cases hq : s (f q) = 0
  · right
    have hmem := ht hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    obtain ⟨hit, hqi⟩ := mem_iUnion.mp hi
    exact ⟨i, hit, hqi⟩
  · exact Or.inl hq

#print axioms exists_compactSurfaceFrameBump
#print axioms exists_nonzero_on_compactSurface

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026NativeRoute2
end
