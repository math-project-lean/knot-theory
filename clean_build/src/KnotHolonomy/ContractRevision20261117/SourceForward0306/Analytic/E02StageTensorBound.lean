import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03NativeTensorL2Recovery
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePhysicalWeakAction
open NativeCompactTestStages NativeFiniteJets NativeChartWeakJets
variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type*} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ} (R : NativeOrderedTensorData A V B q)
variable (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i) (c : ℝ)
def stageSlot (a : Fin q → Fin A.dimension) := nativeCoefficientStageLinearMap R i (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)) c K hK hU
def stageSize (s : nativeChartStage R.toNativeLinearTransport i K) : ℝ :=
  ∑ a : Fin q → Fin A.dimension, jetMax 0 (stageSlot R i K hK hU c a s)

theorem stageSize_nonneg (s : nativeChartStage R.toNativeLinearTransport i K) : 0 ≤ stageSize R i K hK hU c s :=
  Finset.sum_nonneg (fun a _ => jetMax_nonneg hK _ _)

def decoderTotal := ∑ a : Fin q → Fin A.dimension, ‖actualTensorSlotDecoder (B := B) i a‖

theorem stageTensor_at (s : nativeChartStage R.toNativeLinearTransport i K) (x : A.Model) (hx : x ∈ K) :
    ‖c • s.val.val i x‖ ≤ decoderTotal (B := B) (q := q) i * stageSize R i K hK hU c s := by
  let T := c • s.val.val i x
  let D := fun a : Fin q → Fin A.dimension => actualTensorSlotDecoder (B := B) i a
  let v := fun a : Fin q → Fin A.dimension => nativeColourReadout B i (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)) T
  have hv (a : Fin q → Fin A.dimension) : ‖v a‖ ≤ stageSize R i K hK hU c s := by
    have h := norm_iteratedFDeriv_le_jetMax hK 0 (stageSlot R i K hK hU c a s) 0 le_rfl x hx
    rw [norm_iteratedFDeriv_zero] at h
    have he : v a = (stageSlot R i K hK hU c a s).val x := by
      change nativeColourReadout B i (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (a j)) (c • s.val.val i x) = c • _
      rw [map_smul]
    rw [he]
    exact h.trans (Finset.single_le_sum (f := fun a => jetMax 0 (stageSlot R i K hK hU c a s)) (fun _ _ => jetMax_nonneg hK _ _) (Finset.mem_univ a))
  have hrec : ∑ a, D a (v a) = T := actualTensorSlotDecoder_reconstruct (B := B) i T
  calc
    _ = ‖∑ a, D a (v a)‖ := congrArg norm hrec.symm
    _ ≤ ∑ a, ‖D a (v a)‖ := norm_sum_le _ _
    _ ≤ ∑ a, ‖D a‖ * stageSize R i K hK hU c s := Finset.sum_le_sum fun a _ =>
      ((D a).le_opNorm (v a)).trans (mul_le_mul_of_nonneg_left (hv a) (norm_nonneg _))
    _ = _ := (Finset.sum_mul ..).symm
#print axioms stageTensor_at
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePhysicalWeakAction
