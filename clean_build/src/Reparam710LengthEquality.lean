import Reparam710PhysicalSpeed
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem smoothReparam_physicalLength_eq
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (α : ℝ→M) (reg : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) I 1 α t) :
    (∫ t in (0:ℝ)..1,ambientSpeed I G (smoothReparam α) t) =
      ∫ t in (0:ℝ)..1,ambientSpeed I G α t := by
  have sm : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have cs : ContinuousOn (ambientSpeed I G α) (Icc (0:ℝ) 1) :=
    Real.continuous_sqrt.comp_continuousOn (cg.comp_continuousOn (ambientVelocity_continuousOn I α reg))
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

theorem smoothReparam_sameLeg
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (U : Set M) (α : ℝ→M)
    (reg : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) I 1 α t)
    (inside : MapsTo α (Icc (0:ℝ) 1) U) :
    ContMDiff 𝓘(ℝ,ℝ) I 1 (smoothReparam α) ∧
    MapsTo (smoothReparam α) univ U ∧
    smoothReparam α 0=α 0 ∧ smoothReparam α 1=α 1 ∧
    ambientPathLength I G U (α 0) (α 1) (∫ t in (0:ℝ)..1,ambientSpeed I G α t) := by
  have sm := smoothReparam_globalC1 I α reg
  have full : MapsTo (smoothReparam α) univ U := fun t _=>inside ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩
  have e0 : smoothReparam α 0=α 0 := by simp [smoothReparam,Real.smoothTransition.zero]
  have e1 : smoothReparam α 1=α 1 := by simp [smoothReparam,Real.smoothTransition.one]
  refine ⟨sm,full,e0,e1,?_⟩
  have leg := ambientPathLength.leg (I:=I) (G:=G) (U:=U) (smoothReparam α)
    (fun t _=>sm t) (fun t _=>full (mem_univ t))
  rwa [e0,e1,smoothReparam_physicalLength_eq I G cg α reg] at leg
#print axioms smoothReparam_physicalLength_eq
#print axioms smoothReparam_sameLeg
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
