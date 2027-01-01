import Reparam710LengthEquality
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing717
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem smoothReparam_speedContinuous_length_eq
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (α : ℝ→M) (reg : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) I 1 α t)
    (cs : ContinuousOn (ambientSpeed I G α) (Icc (0:ℝ) 1)) :
    (∫ t in (0:ℝ)..1,ambientSpeed I G (smoothReparam α) t) =
      ∫ t in (0:ℝ)..1,ambientSpeed I G α t := by
  have sm : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have sub : Real.smoothTransition '' uIcc (0:ℝ) 1 ⊆ Icc (0:ℝ) 1 := by
    rintro x ⟨t,ht,rfl⟩
    exact ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩
  have changevar := intervalIntegral.integral_comp_mul_deriv' (a:=(0:ℝ)) (b:=1)
    (fun t _=>((sm.differentiable (by simp)) t).hasDerivAt)
    (sm.continuous_deriv (by simp)).continuousOn (cs.mono sub)
  calc
    (∫ t in (0:ℝ)..1,ambientSpeed I G (smoothReparam α) t) =
      ∫ t in (0:ℝ)..1,(ambientSpeed I G α ∘ Real.smoothTransition) t * deriv Real.smoothTransition t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [smoothReparam_physicalSpeed I G α reg t]
        exact mul_comm _ _
    _ = ∫ t in (0:ℝ)..1,ambientSpeed I G α t := by
      simpa only [Real.smoothTransition.zero,Real.smoothTransition.one] using changevar

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing717
