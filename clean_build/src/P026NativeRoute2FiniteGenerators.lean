import P012WholeOriginal

/-! Genuine finite generating families on a compact set, assembled from the
same bundle's native smooth test sections and a finite compact subcover. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026NativeRoute2

universe u v w
variable {d : ℕ} {M : Type u}
  [TopologicalSpace M] [ChartedSpace (Model d) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
  (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type w} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 d)]

/-- A finite family of globally smooth sections spans every original fiber
above a prescribed compact set. No global frame or triviality hypothesis is used. -/
theorem exists_finite_global_generating_sections
    (K : Set M) (hK : IsCompact K) :
    ∃ n : ℕ, ∃ S : Fin n → (x : M) → V x,
      (∀ i, ContMDiff (𝓡 d) ((𝓡 d).prod 𝓘(ℝ, F)) ∞
        (fun x => (⟨x, S i x⟩ : TotalSpace F V))) ∧
      ∀ x ∈ K, Submodule.span ℝ (range (fun i => S i x)) = ⊤ := by
  classical
  let b := Module.finBasis ℝ F
  have hlocal (q : M) := exists_globalBundleConstants (n := d) F (V := V) q b
  choose S hS hcoord using hlocal
  have hopen (q : M) : ∃ U : Set M, IsOpen U ∧ q ∈ U ∧
      ∀ x ∈ U, x ∈ (trivializationAt F V q).baseSet ∧
        ∀ j, (trivializationAt F V q ⟨x, S q j x⟩).2 = b j := by
    obtain ⟨U, hU, ho, hq⟩ := mem_nhds_iff.mp (hcoord q)
    exact ⟨U, ho, hq, hU⟩
  choose U hU hqU hCU using hopen
  have hcover : K ⊆ ⋃ q : M, U q := by
    intro x _
    exact mem_iUnion.mpr ⟨x, hqU x⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU hcover
  let J := (↥t) × Fin (Module.finrank ℝ F)
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let T : Fin (Fintype.card J) → (x : M) → V x :=
    fun i x => S (e i).1.val (e i).2 x
  refine ⟨Fintype.card J, T, ?_, ?_⟩
  · intro i
    exact hS (e i).1.val (e i).2
  · intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hqt, hxU⟩ := mem_iUnion.mp hq
    obtain ⟨hxbase, hc⟩ := hCU q x hxU
    let a := (trivializationAt F V q).linearEquivAt ℝ x hxbase
    let bx := b.map a.symm
    have hbx (j : Fin (Module.finrank ℝ F)) : bx j = S q j x := by
      apply a.injective
      change a (a.symm (b j)) = a (S q j x)
      rw [a.apply_symm_apply]
      exact (hc j).symm
    apply top_unique
    rw [← bx.span_eq]
    apply Submodule.span_mono
    rintro v ⟨j, rfl⟩
    refine ⟨e.symm (⟨q, hqt⟩, j), ?_⟩
    change S (e (e.symm (⟨q, hqt⟩, j))).1.val
      (e (e.symm (⟨q, hqt⟩, j))).2 x = bx j
    rw [e.apply_symm_apply]
    exact (hbx j).symm

#print axioms exists_finite_global_generating_sections

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026NativeRoute2
end
