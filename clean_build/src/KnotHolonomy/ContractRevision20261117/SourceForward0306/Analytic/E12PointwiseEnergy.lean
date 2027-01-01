import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E12CoreReadback
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeCompactMultipliers
open NativeEuclideanL2 NativeFiniteFourier NativeIntegerFourierJets

def tensorJetEnergy (d r n : ℕ) (f : NativeE d → NativeE r) (x : NativeE d) : ℝ :=
  tensorCoordinateEnergy d r n (iteratedFDeriv ℝ n f x)

theorem tensorJetEnergy_nonneg (d r n : ℕ) (f : NativeE d → NativeE r) (x : NativeE d) :
    0 ≤ tensorJetEnergy d r n f x := by
  unfold tensorJetEnergy
  rw [← tensorCoefficient_norm_sq]
  positivity

def finiteLeibnizEnergy (d r s n : ℕ) (C : ℝ)
    (f : NativeE d → NativeE r) (x : NativeE d) : ℝ :=
  tensorEncodingConstant d s n *
    (C^2 * ((∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)^2) *
      ∑ j ∈ Finset.range (n + 1),
        tensorDecodingConstant d r (n-j) * tensorJetEnergy d r (n-j) f x))

theorem finiteLeibnizEnergy_nonneg (d r s n : ℕ) (C : ℝ)
    (f : NativeE d → NativeE r) (x : NativeE d) :
    0 ≤ finiteLeibnizEnergy d r s n C f x := by
  have hE := (tensorEquivalenceConstants_positive d s n).1.le
  have hD : ∀ j, 0 ≤ tensorDecodingConstant d r j :=
    fun j => (tensorEquivalenceConstants_positive d r j).2.le
  unfold finiteLeibnizEnergy
  apply mul_nonneg hE
  apply mul_nonneg (sq_nonneg C)
  apply mul_nonneg (Finset.sum_nonneg (fun j _ => sq_nonneg _))
  exact Finset.sum_nonneg (fun j _ =>
    mul_nonneg (hD _) (tensorJetEnergy_nonneg d r (n-j) f x))

/-- A true coordinate-Hilbert energy bound derived from actual tensor
encoding/decoding and the produced finite Leibniz estimate. -/
theorem compactMatrix_pointwiseEnergy (d r s m : ℕ) (K : Set (NativeE d))
    (hK : IsCompact K) (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hPK : tsupport P ⊆ K) (hP : ContDiff ℝ m P) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≤ m, ∀ f : NativeE d → NativeE r,
      ContDiff ℝ m f → ∀ x,
      tensorJetEnergy d s n (fun y => P y (f y)) x ≤ finiteLeibnizEnergy d r s n C f x := by
  obtain ⟨C,hC,hbound⟩ := finiteMatrixLeibnizBound d r s m Set.univ K
    isOpen_univ hK (Set.subset_univ _) P hP.contDiffOn
  refine ⟨C,hC,?_⟩
  intro n hn f hf x
  by_cases hx : x ∈ K
  · have hLB : ‖iteratedFDeriv ℝ n (fun y => P y (f y)) x‖ ≤
        C * ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) *
          ‖iteratedFDeriv ℝ (n-j) f x‖ := by
      simpa only [iteratedFDerivWithin_univ] using hbound n hn x hx f hf.contDiffOn
    have hSum : 0 ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) *
        ‖iteratedFDeriv ℝ (n-j) f x‖ :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    have hSquare : ‖iteratedFDeriv ℝ n (fun y => P y (f y)) x‖^2 ≤
        C^2 * (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) *
          ‖iteratedFDeriv ℝ (n-j) f x‖)^2 := by
      have hp := mul_nonneg hC.le hSum
      nlinarith [norm_nonneg (iteratedFDeriv ℝ n (fun y => P y (f y)) x)]
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n+1))
      (fun j => (n.choose j : ℝ)) (fun j => ‖iteratedFDeriv ℝ (n-j) f x‖)
    have hDecoded : (∑ j ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ (n-j) f x‖^2) ≤
        ∑ j ∈ Finset.range (n+1),
          tensorDecodingConstant d r (n-j) * tensorJetEnergy d r (n-j) f x :=
      Finset.sum_le_sum (fun j _ => tensorOperator_le_coordinateEnergy d r (n-j) _)
    have hE := (tensorEquivalenceConstants_positive d s n).1.le
    have hB : 0 ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)^2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    unfold tensorJetEnergy finiteLeibnizEnergy
    calc
      _ ≤ tensorEncodingConstant d s n * ‖iteratedFDeriv ℝ n (fun y => P y (f y)) x‖^2 :=
        tensorCoordinateEnergy_le_operator d s n _
      _ ≤ tensorEncodingConstant d s n *
          (C^2 * (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) *
            ‖iteratedFDeriv ℝ (n-j) f x‖)^2) :=
        mul_le_mul_of_nonneg_left hSquare hE
      _ ≤ tensorEncodingConstant d s n *
          (C^2 * ((∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)^2) *
            ∑ j ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ (n-j) f x‖^2)) := by
        gcongr
      _ ≤ _ := by
        gcongr
  · have hz := matrixProduct_jet_zero_outside d r s K P hPK f n x hx
    have he : tensorJetEnergy d s n (fun y => P y (f y)) x = 0 := by
      unfold tensorJetEnergy tensorCoordinateEnergy
      rw [hz]
      simp
    rw [he]
    exact finiteLeibnizEnergy_nonneg d r s n C f x

end NativeCompactMultipliers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.tensorJetEnergy_nonneg
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.finiteLeibnizEnergy_nonneg
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.compactMatrix_pointwiseEnergy
