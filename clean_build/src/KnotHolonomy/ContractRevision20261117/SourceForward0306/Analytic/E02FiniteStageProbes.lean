import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02StageTensorBound
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePhysicalWeakAction
open NativeCompactTestStages NativeFiniteJets

theorem finiteProbe_continuous {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {κ ι : Type*} [Fintype ι] (p : SeminormFamily ℝ E κ) (hp : WithSeminorms p)
    (f : E →ₗ[ℝ] ℝ) (j : ι → κ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ C * ∑ a : ι, p (j a) x) : Continuous f := by
  classical
  let t : Finset κ := Finset.univ.image j
  apply hp.continuous_normedSpace_rng ℝ f
  refine ⟨t,⟨C * Fintype.card ι,mul_nonneg hC (Nat.cast_nonneg _)⟩,?_⟩
  intro x
  change ‖f x‖ ≤ (C * (Fintype.card ι : ℝ)) * (t.sup p) x
  have hb (a : ι) : p (j a) ≤ t.sup p := Finset.le_sup (Finset.mem_image_of_mem j (Finset.mem_univ a))
  calc
    _ ≤ _ := hf x
    _ ≤ C * ∑ _ : ι, (t.sup p) x := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => hb a x)) hC
    _ = _ := by simp [nsmul_eq_mul]; ring

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type*} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V}
variable (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i)
theorem sourceStageSize_probes (R : NativeOrderedTensorData A V B 1) (s : nativeChartStage R.toNativeLinearTransport i K) :
  stageSize R i K hK hU 1 s = ∑ a : Fin 1 → Fin A.dimension,
    actualSourceSeminormFamily R i K hK hU (0,a 0) s := by
  apply Finset.sum_congr rfl; intro a _
  have e : (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)) =
      (fun _ : Fin 1 => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a 0)) :=
    funext fun j => congrArg (fun k => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a k)) (Subsingleton.elim _ _)
  change jetMax 0 (nativeCoefficientStageLinearMap R i _ 1 K hK hU s) = jetMax 0 (nativeCoefficientStageLinearMap R i _ 1 K hK hU s)
  rw [e]
variable (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2)
    (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
theorem scalarStageSize_probes (s : actualTargetTestStage R0 Ra H i K) :
    stageSize R0 i K hK hU 1 s.1 = actualTargetSeminormFamily R0 Ra R2 H i K hK hU (0,Sum.inl ()) s := by
  classical
  rw [stageSize,Fintype.sum_unique]
  change jetMax 0 (nativeCoefficientStageLinearMap R0 i _ 1 K hK hU _) = jetMax 0 (nativeCoefficientStageLinearMap R0 i Fin.elim0 1 K hK hU _)
  have e : (fun j : Fin 0 => EuclideanSpace.basisFun (Fin A.dimension) ℝ ((default : Fin 0 → Fin A.dimension) j)) = (Fin.elim0 : Fin 0 → A.Model) := Subsingleton.elim _ _
  rw [e]
  rfl

theorem sdStageSize_probes (s : actualTargetTestStage R0 Ra H i K) :
    stageSize R2 i K hK hU (Real.sqrt 2)⁻¹ (selfDualStageToOrdered Ra R2 H i K s.2) =
      ∑ a : Fin 2 → Fin A.dimension, actualTargetSeminormFamily R0 Ra R2 H i K hK hU (0,Sum.inr a) s := rfl
#print axioms finiteProbe_continuous
#print axioms sourceStageSize_probes
#print axioms scalarStageSize_probes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePhysicalWeakAction
