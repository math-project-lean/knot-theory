import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E12PointwiseEnergy
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeCompactMultipliers
open NativeEuclideanL2 NativeFiniteFourier NativeIntegerFourierJets

def totalTensorJetEnergy (d r m : ℕ) (f : NativeE d → NativeE r) (x : NativeE d) : ℝ :=
  ∑ n ∈ Finset.range (m+1), tensorJetEnergy d r n f x

def matrixEnergyEntry (d r s n j : ℕ) (C : ℝ) : ℝ :=
  tensorEncodingConstant d s n * (C^2 *
    ((∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)^2) * tensorDecodingConstant d r (n-j)))

theorem matrixEnergyEntry_nonneg (d r s n j : ℕ) (C : ℝ) :
    0 ≤ matrixEnergyEntry d r s n j C := by
  have hE := (tensorEquivalenceConstants_positive d s n).1.le
  have hD := (tensorEquivalenceConstants_positive d r (n-j)).2.le
  unfold matrixEnergyEntry
  exact mul_nonneg hE (mul_nonneg (sq_nonneg C)
    (mul_nonneg (Finset.sum_nonneg (fun k _ => sq_nonneg _)) hD))

def matrixCoreEnergyConstant (d r s m : ℕ) (C : ℝ) : ℝ :=
  1 + ∑ n ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1), matrixEnergyEntry d r s n j C

theorem matrixCoreEnergyConstant_positive (d r s m : ℕ) (C : ℝ) :
    0 < matrixCoreEnergyConstant d r s m C := by
  have h := Finset.sum_nonneg (s := Finset.range (m+1)) (fun n _ =>
    Finset.sum_nonneg (s := Finset.range (n+1)) (fun j _ =>
      matrixEnergyEntry_nonneg d r s n j C))
  unfold matrixCoreEnergyConstant
  linarith

theorem finiteLeibnizEnergy_entries (d r s n : ℕ) (C : ℝ)
    (f : NativeE d → NativeE r) (x : NativeE d) :
    finiteLeibnizEnergy d r s n C f x =
      ∑ j ∈ Finset.range (n+1), matrixEnergyEntry d r s n j C *
        tensorJetEnergy d r (n-j) f x := by
  unfold finiteLeibnizEnergy matrixEnergyEntry
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem tensorJetEnergy_le_total (d r m n : ℕ) (hn : n ≤ m)
    (f : NativeE d → NativeE r) (x : NativeE d) :
    tensorJetEnergy d r n f x ≤ totalTensorJetEnergy d r m f x :=
  Finset.single_le_sum (fun k _ => tensorJetEnergy_nonneg d r k f x)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

theorem compactMatrix_totalEnergy (d r s m : ℕ) (K : Set (NativeE d))
    (hK : IsCompact K) (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ m P) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : NativeE d → NativeE r, ContDiff ℝ m f → ∀ x,
      totalTensorJetEnergy d s m (fun y => P y (f y)) x ≤
        matrixCoreEnergyConstant d r s m C * totalTensorJetEnergy d r m f x := by
  obtain ⟨C,hC,hbound⟩ := compactMatrix_pointwiseEnergy d r s m K hK P hPK hP
  refine ⟨C,hC,?_⟩
  intro f hf x
  have hnon : 0 ≤ totalTensorJetEnergy d r m f x :=
    Finset.sum_nonneg (fun n _ => tensorJetEnergy_nonneg d r n f x)
  calc
    totalTensorJetEnergy d s m (fun y => P y (f y)) x ≤
        ∑ n ∈ Finset.range (m+1), finiteLeibnizEnergy d r s n C f x :=
      Finset.sum_le_sum (fun n hn => hbound n
        (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) f hf x)
    _ = ∑ n ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1),
        matrixEnergyEntry d r s n j C * tensorJetEnergy d r (n-j) f x := by
      simp_rw [finiteLeibnizEnergy_entries]
    _ ≤ ∑ n ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1),
        matrixEnergyEntry d r s n j C * totalTensorJetEnergy d r m f x := by
      apply Finset.sum_le_sum
      intro n hn
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (matrixEnergyEntry_nonneg d r s n j C)
      exact tensorJetEnergy_le_total d r m (n-j)
        ((Nat.sub_le n j).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) f x
    _ = (∑ n ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1),
        matrixEnergyEntry d r s n j C) * totalTensorJetEnergy d r m f x := by
      simp only [Finset.sum_mul]
    _ ≤ matrixCoreEnergyConstant d r s m C * totalTensorJetEnergy d r m f x := by
      unfold matrixCoreEnergyConstant
      nlinarith

end NativeCompactMultipliers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.matrixCoreEnergyConstant_positive
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.finiteLeibnizEnergy_entries
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.compactMatrix_totalEnergy
