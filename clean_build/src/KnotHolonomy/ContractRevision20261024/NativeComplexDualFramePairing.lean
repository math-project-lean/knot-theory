import KnotHolonomy.ContractRevision20261024.NativeComplexHomEvaluation

/-!
The actual canonical local extensions of a complex line unit and its dual
unit pair to one on the original line-chart domain. These are the literal
FiberBundle.extend sections used by the original curvature scalars.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Bundle Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeComplexDualFramePairing
open NativeComplexHomEvaluation

theorem extension_coordinate {B F : Type*} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : B → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℂ (E b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
    (x q : B) (v : E x) (hq : q ∈ (trivializationAt F E x).baseSet) :
    ((trivializationAt F E x) (⟨q, FiberBundle.extend F v q⟩ : TotalSpace F E)).2 =
      ((trivializationAt F E x) (⟨x, v⟩ : TotalSpace F E)).2 := by
  let e := trivializationAt F E x
  change (e ⟨q, e.symm q ((e ⟨x, v⟩).2)⟩).2 = (e ⟨x, v⟩).2
  rw [← Trivialization.symmL_apply (R := ℂ) e hq]
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hq]
  exact e.continuousLinearMapAt_symmL hq _

variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℂ (E b)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

theorem dual_unit_coordinate (x : B) :
    ((trivializationAt (ℂ →L[ℂ] ℂ) (fun q => E q →L[ℂ] ℂ) x)
      (⟨x, (VectorBundle.continuousLinearEquivAt ℂ ℂ E x).toContinuousLinearMap⟩ :
        TotalSpace (ℂ →L[ℂ] ℂ) (fun q => E q →L[ℂ] ℂ))).2 =
      ContinuousLinearMap.id ℂ ℂ := by
  apply ContinuousLinearMap.ext
  intro z
  have h := hom_coordinate_eval x x
    (VectorBundle.continuousLinearEquivAt ℂ ℂ E x).toContinuousLinearMap
    ((VectorBundle.continuousLinearEquivAt ℂ ℂ E x).symm z)
    (mem_baseSet_trivializationAt ℂ E x)
  rw [← VectorBundle.continuousLinearEquivAt_apply ℂ ℂ E x] at h
  simpa only [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.id_apply] using h

theorem extended_unit_pair_eq_one (x q : B)
    (hq : q ∈ (trivializationAt ℂ E x).baseSet) :
    (FiberBundle.extend (ℂ →L[ℂ] ℂ) (E := fun p => E p →L[ℂ] ℂ)
      (VectorBundle.continuousLinearEquivAt ℂ ℂ E x).toContinuousLinearMap q)
      (FiberBundle.extend ℂ ((VectorBundle.continuousLinearEquivAt ℂ ℂ E x).symm 1) q) = 1 := by
  have hH : q ∈ (trivializationAt (ℂ →L[ℂ] ℂ) (fun p => E p →L[ℂ] ℂ) x).baseSet := by
    change q ∈ (trivializationAt ℂ E x).baseSet ∩ Set.univ
    exact ⟨hq, Set.mem_univ q⟩
  have hd := extension_coordinate (F := ℂ →L[ℂ] ℂ) (E := fun p => E p →L[ℂ] ℂ) x q
    (VectorBundle.continuousLinearEquivAt ℂ ℂ E x).toContinuousLinearMap hH
  rw [dual_unit_coordinate] at hd
  have hs := extension_coordinate x q
    ((VectorBundle.continuousLinearEquivAt ℂ ℂ E x).symm 1) hq
  rw [← VectorBundle.continuousLinearEquivAt_apply ℂ ℂ E x,
    ContinuousLinearEquiv.apply_symm_apply] at hs
  have h := hom_coordinate_eval x q
    (FiberBundle.extend (ℂ →L[ℂ] ℂ) (E := fun p => E p →L[ℂ] ℂ)
      (VectorBundle.continuousLinearEquivAt ℂ ℂ E x).toContinuousLinearMap q)
    (FiberBundle.extend ℂ ((VectorBundle.continuousLinearEquivAt ℂ ℂ E x).symm 1) q) hq
  rw [hd, hs, ContinuousLinearMap.id_apply] at h
  exact h.symm

theorem extended_unit_pair_germ (x : B) :
    (fun q => (FiberBundle.extend (ℂ →L[ℂ] ℂ) (E := fun p => E p →L[ℂ] ℂ)
      (VectorBundle.continuousLinearEquivAt ℂ ℂ E x).toContinuousLinearMap q)
      (FiberBundle.extend ℂ ((VectorBundle.continuousLinearEquivAt ℂ ℂ E x).symm 1) q))
      =ᶠ[𝓝 x] (fun _ => (1 : ℂ)) := by
  filter_upwards [(trivializationAt ℂ E x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt ℂ E x)] with q hq
  exact extended_unit_pair_eq_one x q hq

end KnotHolonomy.ContractRevision20261024.NativeComplexDualFramePairing
