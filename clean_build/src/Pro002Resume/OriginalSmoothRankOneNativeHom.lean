import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead

noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

namespace Pro002Resume.OriginalSmoothRankOneNativeHom

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  {V : M → Type*} [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- Original rank-one tensor smoothness is smoothness of its actual Hom
bundle section. The proof uses the original anchored tensor coefficients;
there is no measurable preferred-frame assumption or native-return input. -/
theorem original_smooth_rank_one_tensor_is_its_smooth_native_hom_section
    (T : CovariantSobolev.Tensor (n := n) (V := V) 1)
    (hT : CovariantSobolev.SmoothTensor F T) :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n →L[ℝ] F)) ∞
      (fun q => (⟨q,
        (ContinuousMultilinearMap.ofSubsingleton ℝ
          (TangentSpace (𝓡 n) q) (V q) (0 : Fin 1)).symm (T q)⟩ :
        TotalSpace (Model n →L[ℝ] F)
          (fun x => TangentSpace (𝓡 n) x →L[ℝ] V x))) := by
  intro a
  let c := extChartAt (𝓡 n) a
  let U := c.target ∩ c.symm ⁻¹' (trivializationAt F V a).baseSet
  have hc : c.symm (c a) = a := c.left_inv (mem_extChartAt_source a)
  have hpre : c.symm ⁻¹' (trivializationAt F V a).baseSet ∈ 𝓝 (c a) := by
    apply (continuousAt_extChartAt_symm (I := 𝓡 n) a).preimage_mem_nhds
    rw [hc]
    exact (trivializationAt F V a).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V a)
  have hU : U ∈ 𝓝 (c a) :=
    inter_mem (extChartAt_target_mem_nhds (I := 𝓡 n) a) hpre
  have hH : ContDiffAt ℝ ∞ (anchoredHomRead F a T) (c a) :=
    (original_smooth_rank_one_tensor_has_its_smooth_anchored_hom_read F a T hT).contDiffAt hU
  apply (Bundle.contMDiffAt_section (IB := 𝓡 n) (F := Model n →L[ℝ] F)
    (E := fun x => TangentSpace (𝓡 n) x →L[ℝ] V x) (n := ∞)
    (s := fun q => (ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 n) q) (V q) (0 : Fin 1)).symm (T q)) a).mpr
  rw [contMDiffAt_iff_source]
  change ContMDiffWithinAt 𝓘(ℝ,Model n) 𝓘(ℝ,Model n →L[ℝ] F) ∞
    (anchoredHomRead F a T) (range (𝓡 n)) (c a)
  rw [(𝓡 n).range_eq_univ, contMDiffWithinAt_univ]
  exact hH.contMDiffAt

/-- The same tensor can be evaluated on a smooth tangent field along an
arbitrary smooth parameter map. This is its literal tensor evaluation, so
it applies to actual end derivatives once those derivatives are supplied. -/
theorem original_smooth_rank_one_evaluated_on_a_smooth_tangent_along_map
    {P EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [TopologicalSpace HP] (IP : ModelWithCorners ℝ EP HP)
    [TopologicalSpace P] [ChartedSpace HP P]
    (T : CovariantSobolev.Tensor (n := n) (V := V) 1)
    (hT : CovariantSobolev.SmoothTensor F T)
    (q : P → M) (hq : ContMDiff IP (𝓡 n) ∞ q)
    (v : ∀ p, TangentSpace (𝓡 n) (q p))
    (hv : ContMDiff IP ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
      (fun p => (⟨q p,v p⟩ : TangentBundle (𝓡 n) M))) :
    ContMDiff IP ((𝓡 n).prod 𝓘(ℝ,F)) ∞
      (fun p => (⟨q p,T (q p) (fun _ => v p)⟩ : TotalSpace F V)) := by
  have hHom :=
    (original_smooth_rank_one_tensor_is_its_smooth_native_hom_section F T hT).comp hq
  exact hHom.clm_bundle_apply hv

end Pro002Resume.OriginalSmoothRankOneNativeHom
