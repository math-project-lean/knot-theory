import Axis708ConcreteConnectorLimit
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
def smoothReparam (α : ℝ→M) : ℝ→M := α ∘ Real.smoothTransition

theorem smoothReparam_globalC1 (α : ℝ→M)
    (reg : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) I 1 α t) :
    ContMDiff 𝓘(ℝ,ℝ) I 1 (smoothReparam α) := by
  have sm : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  intro t
  exact (reg _ ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩).comp t (sm.contMDiff t)

theorem smoothReparam_velocity (α : ℝ→M)
    (reg : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) I 1 α t) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) I (smoothReparam α) t 1 =
      deriv Real.smoothTransition t • mfderiv 𝓘(ℝ,ℝ) I α (Real.smoothTransition t) 1 := by
  have sm : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hc := mfderiv_comp t
    ((reg _ ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩).mdifferentiableAt (by simp))
    ((sm.contMDiff t).mdifferentiableAt (by simp))
  have d : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) Real.smoothTransition t 1=deriv Real.smoothTransition t := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ Real.smoothTransition t 1=_
    exact fderiv_apply_one_eq_deriv
  have h := congrArg (fun L=>L 1) hc
  change mfderiv 𝓘(ℝ,ℝ) I (smoothReparam α) t 1 =
    mfderiv 𝓘(ℝ,ℝ) I α (Real.smoothTransition t)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) Real.smoothTransition t 1) at h
  rw [d] at h
  rw [h]
  dsimp only [smoothReparam,Function.comp_def]
  rw [←map_smul]
  congr 1
  simp only [smul_eq_mul,mul_one]

theorem smoothReparam_physicalSpeed
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (α : ℝ→M) (reg : ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) I 1 α t)
    (t : ℝ) :
    ambientSpeed I G (smoothReparam α) t =
      deriv Real.smoothTransition t * ambientSpeed I G α (Real.smoothTransition t) := by
  change Real.sqrt (G (α (Real.smoothTransition t))
    (mfderiv 𝓘(ℝ,ℝ) I (smoothReparam α) t 1)
    (mfderiv 𝓘(ℝ,ℝ) I (smoothReparam α) t 1)) = _
  rw [smoothReparam_velocity I α reg t]
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change Real.sqrt (deriv Real.smoothTransition t *
    (deriv Real.smoothTransition t *
      G (α (Real.smoothTransition t))
        (mfderiv 𝓘(ℝ,ℝ) I α (Real.smoothTransition t) 1)
        (mfderiv 𝓘(ℝ,ℝ) I α (Real.smoothTransition t) 1))) = _
  rw [←mul_assoc,←sq,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq Real.smoothTransition.monotone.deriv_nonneg]
  rfl
#print axioms smoothReparam_globalC1
#print axioms smoothReparam_velocity
#print axioms smoothReparam_physicalSpeed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
