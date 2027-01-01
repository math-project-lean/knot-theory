import KnotHolonomy.ContractRevision20261020.NativeLocalConnectionRegularity

/-! Genuine global smooth bundle sections whose coordinates are any
prescribed fixed model vectors on one common neighborhood. The same
native trivialization and one genuine bump are used for the whole family.
This supplies actual smooth tests for native curvature recovery. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]

theorem nativeFixedBundleConstant_contMDiffOn (q : M) (v : F) :
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, (trivializationAt F V q).symm x v⟩ : TotalSpace F V))
      (trivializationAt F V q).baseSet := by
  let e := trivializationAt F V q
  intro x hx
  rw [e.contMDiffWithinAt_section _ hx]
  have hc : ContMDiffWithinAt (𝓡 n) 𝓘(ℝ, F) ∞
      (fun _ : M => v) e.baseSet x := contMDiffWithinAt_const
  apply hc.congr
  · intro y hy
    exact congrArg (fun t : M × F => t.2) (e.apply_mk_symm hy v)
  · exact congrArg (fun t : M × F => t.2) (e.apply_mk_symm hx v)

/-- One common neighborhood works for the entire actual family. Each
section is globally smooth, and its literal original chart coordinates
there are exactly the prescribed vector; only the auxiliary test section
is multiplied by the bump. -/
theorem exists_globalBundleConstants {ι : Type*} (q : M) (v : ι → F) :
    ∃ S : ι → (x : M) → V x,
      (∀ i, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
        (fun x => (⟨x, S i x⟩ : TotalSpace F V))) ∧
      ∀ᶠ x in 𝓝 q, x ∈ (trivializationAt F V q).baseSet ∧
        ∀ i, (trivializationAt F V q ⟨x, S i x⟩).2 = v i := by
  let e := trivializationAt F V q
  obtain ⟨ψ, _, hψ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) q).mem_iff.mp
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V q))
  let S : ι → (x : M) → V x := fun i x => ψ x • e.symm x (v i)
  refine ⟨S, ?_, ?_⟩
  · intro i
    exact ψ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hψ
      (nativeFixedBundleConstant_contMDiffOn F (V := V) q (v i))
  · filter_upwards [ψ.eventuallyEq_one,
      e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V q)] with x hx hxbase
    refine ⟨hxbase, ?_⟩
    intro i
    have hS : S i x = e.symm x (v i) := by
      change ψ x • e.symm x (v i) = e.symm x (v i)
      rw [show ψ x = 1 from hx, one_smul]
    change (e ⟨x, S i x⟩).2 = v i
    rw [hS]
    exact congrArg (fun t : M × F => t.2) (e.apply_mk_symm hxbase (v i))

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
