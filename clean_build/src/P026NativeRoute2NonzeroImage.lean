import P026NativeRoute2NonzeroFinite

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
variable {M : Type}
  [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

theorem exists_nativeBundlePatchBump
    (B : NativeSU2Bundle.{u} M) (p : M)
    (D : Set M) (hD : IsClosed D) (hpD : p ∉ D) :
    ∃ b : M → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ b ∧ b p = 1 ∧
      tsupport b ⊆ (trivializationAt SU2Model B.Fiber p).baseSet ∧
      ∀ x ∈ D, b x = 0 := by
  let e := trivializationAt SU2Model B.Fiber p
  let C : Set M := e.baseSetᶜ ∪ D
  have hC : IsClosed C := e.open_baseSet.isClosed_compl.union hD
  have hpC : p ∉ C := by
    rintro (h | h)
    · exact h (mem_baseSet_trivializationAt SU2Model B.Fiber p)
    · exact hpD h
  have hd : Disjoint C {p} := by
    apply disjoint_left.mpr
    intro x hx hxp
    exact hpC ((mem_singleton_iff.mp hxp) ▸ hx)
  obtain ⟨b, hbzero, hbone, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4) hC isClosed_singleton hd
      (n := (⊤ : ℕ∞))
  have hbSupp : tsupport (fun x => b x) ⊆ Cᶜ := by
    intro x hx hxc
    have hz := hbzero.filter_mono (nhds_le_nhdsSet hxc)
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx
  refine ⟨b, b.contMDiff, ?_, ?_, ?_⟩
  · exact (hbone.filter_mono (nhds_le_nhdsSet (mem_singleton p))).self_of_nhds
  · intro x hx
    by_contra he
    exact hbSupp hx (Or.inl he)
  · intro x hx
    have hxC : x ∈ C := Or.inr hx
    exact (hbzero.filter_mono (nhds_le_nhdsSet hxC)).self_of_nhds

/-- An arbitrary smooth two-parameter image is sufficient: only the parameter
set is compact. This includes smooth connecting arcs by ignoring one input
coordinate, and does not require an injective parameterization. -/
theorem exists_nonzero_on_compactSmoothImage
    (B : NativeSU2Bundle.{u} M) (f : Model 2 → M)
    (hf : ContMDiff (𝓡 2) (𝓡 4) ∞ f)
    (K : Set (Model 2)) (hK : IsCompact K)
    (s : (x : M) → B.Fiber x)
    (hs : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, s x⟩ : TotalSpace SU2Model B.Fiber)))
    (D : Set M) (hD : IsClosed D) (hsD : ∀ x ∈ D, s x ≠ 0) :
    ∃ s' : (x : M) → B.Fiber x,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, s' x⟩ : TotalSpace SU2Model B.Fiber)) ∧
      (∀ x ∈ D, s' x = s x) ∧ ∀ q ∈ K, s' (f q) ≠ 0 := by
  let Z : Set (Model 2) := K ∩ {q | s (f q) = 0}
  have hquad : Continuous (fun q : Model 2 => ‖s (f q)‖ ^ 2) :=
    (B.normSquare_smooth.comp (hs.comp hf)).continuous
  have hzeroClosed : IsClosed {q : Model 2 | s (f q) = 0} := by
    have heq : {q : Model 2 | s (f q) = 0} =
        (fun q : Model 2 => ‖s (f q)‖ ^ 2) ⁻¹' {0} := by
      ext q
      simp
    rw [heq]
    exact isClosed_singleton.preimage hquad
  have hZ : IsCompact Z := hK.inter_right hzeroClosed
  have hpatch (p : Z) := exists_nativeBundlePatchBump B (f p.val) D hD
    (fun hp => hsD (f p.val) hp p.property.2)
  choose b hb hone hsupp hzero using hpatch
  let U : Z → Set (Model 2) := fun p => {q | b p (f q) ≠ 0}
  have hU : ∀ p, IsOpen (U p) := by
    intro p
    exact isOpen_ne_fun ((hb p).continuous.comp hf.continuous) continuous_const
  have hcover : Z ⊆ ⋃ p : Z, U p := by
    intro q hq
    refine mem_iUnion.mpr ⟨⟨q, hq⟩, ?_⟩
    change b ⟨q, hq⟩ (f q) ≠ 0
    rw [hone]
    exact one_ne_zero
  obtain ⟨t, ht⟩ := hZ.elim_finite_subcover U hU hcover
  have hchart : ∀ (p : Z) (q : Model 2), b p (f q) ≠ 0 →
      q ∈ (extChartAt (𝓡 2) p.val).source := by
    intro p q _
    simp
  obtain ⟨s', hs', hD', hnz⟩ := exists_actualFiniteSurfaceFramePatches B f s hf hs
    (fun p : Z => trivializationAt SU2Model B.Fiber (f p.val)) b
    (fun p : Z => p.val) hb hsupp hchart D hzero t
  refine ⟨s', hs', hD', fun q hqK => hnz q ?_⟩
  by_cases hq : s (f q) = 0
  · right
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht ⟨hqK, hq⟩)
    obtain ⟨hit, hqi⟩ := mem_iUnion.mp hi
    exact ⟨i, hit, hqi⟩
  · exact Or.inl hq

#print axioms exists_nativeBundlePatchBump
#print axioms exists_nonzero_on_compactSmoothImage

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026NativeRoute2
end
