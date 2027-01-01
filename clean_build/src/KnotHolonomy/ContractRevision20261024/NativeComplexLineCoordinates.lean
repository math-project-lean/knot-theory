import KnotHolonomy.ContractRevision20261024.NativeComplexBundleRealStructure

/-!
Real smoothness of the genuine complex transition maps of an already
given smooth complex line atlas. Complex linearity and real smoothness
refer to the same atlas. No holomorphic base structure is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeComplexLineCoordinates
open NativeComplexBundleRealStructure

theorem complexLineMap_eq_lsmul (f : ℂ →L[ℂ] ℂ) :
    f = (ContinuousLinearMap.lsmul ℂ ℂ) (f 1) := by
  apply ContinuousLinearMap.ext
  intro z
  change f z = f 1 * z
  simpa only [smul_eq_mul, mul_one, mul_comm] using f.map_smul z (1 : ℂ)

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  [TopologicalSpace B] [ChartedSpace HB B]
  {E : B → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℂ (E b)]
  [∀ b, NormedSpace ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
  [ContMDiffVectorBundle ∞ ℂ E IB]

theorem complex_coordChange_real_smooth
    (e e' : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E → B))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] :
    ContMDiffOn IB 𝓘(ℝ, ℂ →L[ℂ] ℂ) ∞
      (fun b => (e.coordChangeL ℂ e' b).toContinuousLinearMap)
      (e.baseSet ∩ e'.baseSet) := by
  have h : ContMDiffOn IB 𝓘(ℝ, ℂ) ∞
      (fun b => e.coordChangeL ℝ e' b 1) (e.baseSet ∩ e'.baseSet) :=
    (contMDiffOn_coordChangeL (IB := IB) e e').clm_apply contMDiffOn_const
  let L : ℂ →L[ℝ] (ℂ →L[ℂ] ℂ) := (ContinuousLinearMap.lsmul ℂ ℂ).restrictScalars ℝ
  apply (L.contDiff.contMDiff.comp_contMDiffOn h).congr
  intro b hb
  have he := congrArg (fun f : ℂ →L[ℝ] ℂ => f 1) (coordChangeL_restrict e e' b)
  change e.coordChangeL ℂ e' b 1 = e.coordChangeL ℝ e' b 1 at he
  change (e.coordChangeL ℂ e' b).toContinuousLinearMap =
    (ContinuousLinearMap.lsmul ℂ ℂ) (e.coordChangeL ℝ e' b 1)
  rw [← he]
  exact complexLineMap_eq_lsmul _

end KnotHolonomy.ContractRevision20261024.NativeComplexLineCoordinates
