import KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  {V : M → Type*} [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- A rank-one tensor is read by the same anchored adjoint and tangent
trivializations. Only topological uncurrying is used on the actual tangent
space; no norm is assigned to TangentSpace. -/
def anchoredHomRead (a : M) (T : CovariantSobolev.Tensor (n := n) (V := V) 1)
    (z : Model n) : Model n →L[ℝ] F :=
  let q := (extChartAt (𝓡 n) a).symm z
  ((trivializationAt F V a).continuousLinearMapAt ℝ q).comp
    (((ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 n) q) (V q) (0 : Fin 1)).symm (T q)).comp
        ((trivializationAt (Model n) (TangentSpace (𝓡 n)) a).symmL ℝ q))

theorem same_anchored_hom_basis_read_is_the_original_tensor_coefficient
    (a : M) (T : CovariantSobolev.Tensor (n := n) (V := V) 1)
    (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target ∩
      (extChartAt (𝓡 n) a).symm ⁻¹' (trivializationAt F V a).baseSet)
    (i : Fin n) :
    anchoredHomRead F a T z (EuclideanSpace.basisFun (Fin n) ℝ i) =
      (trivializationAt F V a
        ⟨(extChartAt (𝓡 n) a).symm z,
          T ((extChartAt (𝓡 n) a).symm z) (fun _ => chartFrame a z i)⟩).2 := by
  let c := extChartAt (𝓡 n) a
  let q := c.symm z
  let t := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  have hq : q ∈ (chartAt (Model n) a).source := by
    simpa only [q, c, extChartAt_source] using c.map_target hz.1
  have ht := TangentBundle.symmL_trivializationAt (I := 𝓡 n) hq
  rw [(𝓡 n).range_eq_univ, mfderivWithin_univ] at ht
  have he : t.symmL ℝ q (EuclideanSpace.basisFun (Fin n) ℝ i) = chartFrame a z i := by
    rw [ht]
    change mfderiv (𝓡 n) (𝓡 n) c.symm (c q)
      (EuclideanSpace.basisFun (Fin n) ℝ i) = chartFrame a z i
    rw [c.right_inv hz.1]
    rfl
  change (trivializationAt F V a).continuousLinearMapAt ℝ q
    (T q (fun _ => t.symmL ℝ q (EuclideanSpace.basisFun (Fin n) ℝ i))) = _
  rw [he]
  exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
    (F := F) (E := V) ℝ (trivializationAt F V a) hz.2 _

/-- The original SmoothTensor definition already makes its anchored Hom
coefficients smooth. This is local smoothness, with no preferred-frame
measurability or new native Sobolev admission. -/
theorem original_smooth_rank_one_tensor_has_its_smooth_anchored_hom_read
    (a : M) (T : CovariantSobolev.Tensor (n := n) (V := V) 1)
    (hT : CovariantSobolev.SmoothTensor F T) :
    ContDiffOn ℝ ∞ (anchoredHomRead F a T)
      ((extChartAt (𝓡 n) a).target ∩
        (extChartAt (𝓡 n) a).symm ⁻¹' (trivializationAt F V a).baseSet) := by
  let U := (extChartAt (𝓡 n) a).target ∩
    (extChartAt (𝓡 n) a).symm ⁻¹' (trivializationAt F V a).baseSet
  let H := anchoredHomRead F a T
  have hEach (i : Fin n) : ContDiffOn ℝ ∞
      (fun z => H z (EuclideanSpace.basisFun (Fin n) ℝ i)) U := by
    apply (hT a (fun _ : Fin 1 => i)).congr
    intro z hz
    exact same_anchored_hom_basis_read_is_the_original_tensor_coefficient F a T z hz i
  apply contDiffOn_clm_apply.mpr
  intro v
  have hsum : ContDiffOn ℝ ∞
      (fun z => ∑ i : Fin n, v.ofLp i • H z (EuclideanSpace.basisFun (Fin n) ℝ i)) U :=
    ContDiffOn.sum fun i _ => (hEach i).const_smul (v.ofLp i)
  apply hsum.congr
  intro z _
  have hv : (∑ i : Fin n, v.ofLp i • EuclideanSpace.basisFun (Fin n) ℝ i) = v := by
    simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  have h := congrArg (H z) hv
  simp only [map_sum, map_smul] at h
  exact h.symm

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
