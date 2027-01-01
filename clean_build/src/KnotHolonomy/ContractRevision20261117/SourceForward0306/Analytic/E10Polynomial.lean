import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E10
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeIntegerFourierJets
open NativeEuclideanL2 NativeFiniteFourier

/-- The actual finite ordered-jet polynomial, including the zero slot. -/
def jetPolynomial : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, t => 1 + t * jetPolynomial n t

theorem jetPolynomial_nonneg (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ jetPolynomial m t := by
  induction m with
  | zero => simp [jetPolynomial]
  | succ m ih => simp only [jetPolynomial]; positivity

theorem jetPolynomial_one_le (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    1 ≤ jetPolynomial m t := by
  cases m with
  | zero => rfl
  | succ m =>
    have h := jetPolynomial_nonneg m t ht
    simp only [jetPolynomial]
    nlinarith

theorem jetPolynomial_step (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    jetPolynomial m t ≤ jetPolynomial (m + 1) t := by
  induction m with
  | zero => simp [jetPolynomial, ht]
  | succ m ih =>
    simp only [jetPolynomial] at *
    nlinarith

theorem jetPolynomial_sum (m : ℕ) (t : ℝ) :
    jetPolynomial m t = ∑ n ∈ Finset.range (m + 1), t^n := by
  induction m with
  | zero => simp [jetPolynomial]
  | succ m ih =>
    rw [jetPolynomial, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero]
    rw [Finset.mul_sum, add_comm 1]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    rw [pow_succ]
    ring

theorem jetPolynomial_le_bessel (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    jetPolynomial m t ≤ (1 + t)^m := by
  induction m with
  | zero => simp [jetPolynomial]
  | succ m ih =>
    have hp : 1 ≤ (1 + t)^m := by
      have : (1 : ℝ)^m ≤ (1 + t)^m := by gcongr; linarith
      simpa using this
    rw [jetPolynomial, pow_succ]
    nlinarith

theorem bessel_le_jetPolynomial (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (1 + t)^m ≤ (2 : ℝ)^m * jetPolynomial m t := by
  induction m with
  | zero => simp [jetPolynomial]
  | succ m ih =>
    have hc : 0 ≤ (2 : ℝ)^m := by positivity
    have hp := jetPolynomial_step m t ht
    have htp : t * jetPolynomial m t ≤ jetPolynomial (m + 1) t := by
      simp only [jetPolynomial]; linarith
    have hmul : (1 + t) * (1 + t)^m ≤
        (1 + t) * ((2 : ℝ)^m * jetPolynomial m t) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have hsum : jetPolynomial m t + t * jetPolynomial m t ≤
        2 * jetPolynomial (m + 1) t := by linarith
    have hscaled := mul_le_mul_of_nonneg_left hsum hc
    rw [pow_succ, pow_succ]
    nlinarith

/-- Literal installed Fourier scale, not a convention chosen independently. -/
def fourierJetScale : ℝ := (2 * Real.pi)^2

theorem fourierJetScale_one_le : 1 ≤ fourierJetScale := by
  have hp := Real.pi_gt_three
  unfold fourierJetScale
  nlinarith

def coordinateJetWeight (d m : ℕ) (ξ : NativeE d) : ℝ :=
  jetPolynomial m (fourierJetScale * ‖ξ‖^2)

theorem coordinateJetWeight_upper (d m : ℕ) (ξ : NativeE d) :
    coordinateJetWeight d m ξ ≤ fourierJetScale^m * (1 + ‖ξ‖^2)^m := by
  have hs := fourierJetScale_one_le
  have ht : 0 ≤ fourierJetScale * ‖ξ‖^2 := by positivity
  have hbase : 1 + fourierJetScale * ‖ξ‖^2 ≤
      fourierJetScale * (1 + ‖ξ‖^2) := by nlinarith
  calc
    coordinateJetWeight d m ξ ≤ (1 + fourierJetScale * ‖ξ‖^2)^m :=
      jetPolynomial_le_bessel m _ ht
    _ ≤ (fourierJetScale * (1 + ‖ξ‖^2))^m := by gcongr
    _ = fourierJetScale^m * (1 + ‖ξ‖^2)^m := mul_pow _ _ _

theorem coordinateJetWeight_lower (d m : ℕ) (ξ : NativeE d) :
    (1 + ‖ξ‖^2)^m ≤ (2 : ℝ)^m * coordinateJetWeight d m ξ := by
  have hs := fourierJetScale_one_le
  have ht : 0 ≤ fourierJetScale * ‖ξ‖^2 := by positivity
  have hbase : 1 + ‖ξ‖^2 ≤ 1 + fourierJetScale * ‖ξ‖^2 := by
    nlinarith [sq_nonneg ‖ξ‖]
  calc
    (1 + ‖ξ‖^2)^m ≤ (1 + fourierJetScale * ‖ξ‖^2)^m := by gcongr
    _ ≤ (2 : ℝ)^m * coordinateJetWeight d m ξ :=
      bessel_le_jetPolynomial m _ ht

end NativeIntegerFourierJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeIntegerFourierJets.jetPolynomial_sum
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeIntegerFourierJets.coordinateJetWeight_upper
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeIntegerFourierJets.coordinateJetWeight_lower
