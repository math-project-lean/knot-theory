import P043NativeTensorLeibniz

/-! Exact finite coefficient energy estimates obtained from full covariant
Leibniz.  The explicit dimension factor is deliberately coarse. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Set Function Filter
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeTensorAlgebra
open P026TensorAllSlots
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

def coefficientEnergy {q d : ℕ} (e : Fin d → E) (T : Tensor q E V) : ℝ :=
  ∑ a : Fin q → Fin d, ‖T (fun j => e (a j))‖^2

theorem coefficientEnergy_nonneg {q d : ℕ} (e : Fin d → E) (T : Tensor q E V) :
    0 ≤ coefficientEnergy e T := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem coefficientEnergy_le_l1_sq {q d : ℕ} (e : Fin d → E) (T : Tensor q E V) :
    coefficientEnergy e T ≤ (coefficientL1 e T)^2 := by
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)

theorem coefficientL1_sq_le_energy {q d : ℕ} (e : Fin d → E) (T : Tensor q E V) :
    (coefficientL1 e T)^2 ≤ (d : ℝ)^q * coefficientEnergy e T := by
  simpa only [coefficientL1, coefficientEnergy, one_mul, one_pow,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_pow] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin q → Fin d => (1 : ℝ))
      (fun a : Fin q → Fin d => ‖T (fun j => e (a j))‖))

def jetL1Sum
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {q d : ℕ} (s : E → Tensor q E V) (m : ℕ) (e : Fin d → E) (z : E) : ℝ :=
  ∑ j ∈ Finset.range (m+1), coefficientL1 e (jet Γ A s j z)

def jetEnergy
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {q d : ℕ} (s : E → Tensor q E V) (m : ℕ) (e : Fin d → E) (z : E) : ℝ :=
  ∑ j ∈ Finset.range (m+1), coefficientEnergy e (jet Γ A s j z)

def dimensionBudget (d q m : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range (m+1), (d : ℝ)^(q+j)

theorem dimensionBudget_one_le (d q m : ℕ) : 1 ≤ dimensionBudget d q m := by
  unfold dimensionBudget
  have h : 0 ≤ ∑ j ∈ Finset.range (m+1), (d : ℝ)^(q+j) :=
    Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _
  linarith

theorem dimensionBudget_term (d q m j : ℕ) (hj : j ≤ m) :
    (d : ℝ)^(q+j) ≤ dimensionBudget d q m := by
  have h := Finset.single_le_sum (fun k (_ : k ∈ Finset.range (m+1)) =>
    pow_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) (q+k))
    (show j ∈ Finset.range (m+1) from Finset.mem_range.mpr (by omega))
  unfold dimensionBudget
  linarith

theorem jetEnergy_nonneg
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {q d : ℕ} (s : E → Tensor q E V) (m : ℕ) (e : Fin d → E) (z : E) :
    0 ≤ jetEnergy Γ A s m e z :=
  Finset.sum_nonneg fun _ _ => coefficientEnergy_nonneg _ _

theorem jetL1Sum_nonneg
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {q d : ℕ} (s : E → Tensor q E V) (m : ℕ) (e : Fin d → E) (z : E) :
    0 ≤ jetL1Sum Γ A s m e z :=
  Finset.sum_nonneg fun _ _ => coefficientL1_nonneg _ _

theorem jetL1_le_sum
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {q d : ℕ} (s : E → Tensor q E V) (m j : ℕ) (hj : j ≤ m)
    (e : Fin d → E) (z : E) :
    coefficientL1 e (jet Γ A s j z) ≤ jetL1Sum Γ A s m e z := by
  unfold jetL1Sum
  apply Finset.single_le_sum (fun k _ => coefficientL1_nonneg e (jet Γ A s k z))
  exact Finset.mem_range.mpr (by omega)

theorem jetL1Sum_sq_le_energy
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {q d : ℕ} (s : E → Tensor q E V) (m : ℕ) (e : Fin d → E) (z : E) :
    (jetL1Sum Γ A s m e z)^2 ≤
      (m+1 : ℝ) * dimensionBudget d q m * jetEnergy Γ A s m e z := by
  have hcs : (jetL1Sum Γ A s m e z)^2 ≤ (m+1 : ℝ) *
      ∑ j ∈ Finset.range (m+1), (coefficientL1 e (jet Γ A s j z))^2 := by
    simpa only [jetL1Sum, one_mul, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (m+1)) (fun _ : ℕ => (1 : ℝ))
        (fun j => coefficientL1 e (jet Γ A s j z)))
  calc
    _ ≤ (m+1 : ℝ) * ∑ j ∈ Finset.range (m+1),
        (coefficientL1 e (jet Γ A s j z))^2 := hcs
    _ ≤ (m+1 : ℝ) * ∑ j ∈ Finset.range (m+1),
        dimensionBudget d q m * coefficientEnergy e (jet Γ A s j z) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j hj
      exact (coefficientL1_sq_le_energy e (jet Γ A s j z)).trans
        (mul_le_mul_of_nonneg_right
          (dimensionBudget_term d q m j (by have := Finset.mem_range.mp hj; omega))
          (coefficientEnergy_nonneg _ _))
    _ = _ := by rw [←Finset.mul_sum]; unfold jetEnergy; ring

def scalarSeed (rho : E → ℝ) : E → Tensor 0 E ℝ :=
  fun z => emptyTensor (E := E) (rho z)

@[simp] theorem product_scalarSeed {q : ℕ} (rho : E → ℝ) (s : E → Tensor q E V) :
    (fun z => (product (scalarSeed rho z) (s z)).domDomCongr (finCongr (Nat.zero_add q))) =
      fun z => rho z • s z := by
  funext z
  ext v
  change rho z • s z (fun j => v ((finCongr (Nat.zero_add q)) (Fin.natAdd 0 j))) =
    rho z • s z v
  apply congrArg (fun u => rho z • s z u)
  funext j
  apply congrArg v
  apply Fin.ext
  simp

theorem scalarSeed_smoothOn {U : Set E} (rho : E → ℝ) (h : ContDiffOn ℝ ∞ rho U) :
    ContDiffOn ℝ ∞ (scalarSeed rho) U :=
  (emptyTensor (E := E) (V := ℝ)).contDiff.comp_contDiffOn h

def multiplierBudget (d q m : ℕ) (B : ℝ) : ℝ :=
  (m+1 : ℝ) * 2^m * B * dimensionBudget d q m

theorem multiplierBudget_nonneg (d q m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ multiplierBudget d q m B := by
  unfold multiplierBudget
  have : 0 ≤ dimensionBudget d q m := le_trans (by norm_num) (dimensionBudget_one_le d q m)
  positivity

variable [FiniteDimensional ℝ E]

theorem scalar_mul_jet_l1_bound
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {U : Set E} (hU : IsOpen U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hA : ContDiffOn ℝ ∞ A U)
    {q d : ℕ} (rho : E → ℝ) (s : E → Tensor q E V)
    (hrho : ContDiffOn ℝ ∞ rho U) (hs : ContDiffOn ℝ ∞ s U)
    (m j : ℕ) (hj : j ≤ m) (z : E) (hz : z ∈ U) (e : Fin d → E)
    (B : ℝ) (hB : 0 ≤ B)
    (hjets : ∀ k ≤ m, coefficientL1 e
      (jet Γ (0 : E → E →L[ℝ] ℝ →L[ℝ] ℝ) (scalarSeed rho) k z) ≤ B) :
    coefficientL1 e (jet Γ A (fun y => rho y • s y) j z) ≤
      (2^m*B) * jetL1Sum Γ A s m e z := by
  have hp := product_jet_l1_bound Γ A hU hΓ hA (scalarSeed rho) s
    (scalarSeed_smoothOn rho hrho) hs j z hz e (B * jetL1Sum Γ A s m e z) (by
      intro i k hik
      exact mul_le_mul (hjets i (by omega)) (jetL1_le_sum Γ A s m k (by omega) e z)
        (coefficientL1_nonneg _ _) hB)
  have hr := coefficientL1_jet_reindex Γ A (finCongr (Nat.zero_add q))
    (fun y => product (scalarSeed rho y) (s y)) hU hΓ hA
    (product_smoothOn (scalarSeed rho) s (scalarSeed_smoothOn rho hrho) hs) j z hz e
  rw [product_scalarSeed] at hr
  rw [←hr] at hp
  calc
    _ ≤ 2^j*(B*jetL1Sum Γ A s m e z) := hp
    _ ≤ 2^m*(B*jetL1Sum Γ A s m e z) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
        (mul_nonneg hB (jetL1Sum_nonneg Γ A s m e z))
    _ = _ := by ring

theorem scalar_mul_jet_energy_bound
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {U : Set E} (hU : IsOpen U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hA : ContDiffOn ℝ ∞ A U)
    {q d : ℕ} (rho : E → ℝ) (s : E → Tensor q E V)
    (hrho : ContDiffOn ℝ ∞ rho U) (hs : ContDiffOn ℝ ∞ s U)
    (m : ℕ) (z : E) (hz : z ∈ U) (e : Fin d → E) (B : ℝ) (hB : 0 ≤ B)
    (hjets : ∀ k ≤ m, coefficientL1 e
      (jet Γ (0 : E → E →L[ℝ] ℝ →L[ℝ] ℝ) (scalarSeed rho) k z) ≤ B) :
    jetEnergy Γ A (fun y => rho y • s y) m e z ≤
      (multiplierBudget d q m B)^2 * jetEnergy Γ A s m e z := by
  let N : ℝ := m+1
  let c : ℝ := 2^m*B
  let D : ℝ := dimensionBudget d q m
  let J := jetL1Sum Γ A s m e z
  let F := jetEnergy Γ A s m e z
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hc : 0 ≤ c := mul_nonneg (pow_nonneg (by norm_num) _) hB
  have hD : 1 ≤ D := dimensionBudget_one_le d q m
  have hF : 0 ≤ F := jetEnergy_nonneg Γ A s m e z
  have hDsq : D ≤ D^2 := by nlinarith
  have hpoint (j : ℕ) (hj : j ∈ Finset.range (m+1)) :
      coefficientEnergy e (jet Γ A (fun y => rho y • s y) j z) ≤ c^2*J^2 := by
    have h := scalar_mul_jet_l1_bound Γ A hU hΓ hA rho s hrho hs m j
      (by have := Finset.mem_range.mp hj; omega) z hz e B hB hjets
    exact (coefficientEnergy_le_l1_sq _ _).trans
      (by simpa only [c,J,mul_pow] using
        pow_le_pow_left₀ (coefficientL1_nonneg e _) h 2)
  calc
    _ ≤ ∑ j ∈ Finset.range (m+1), c^2*J^2 := Finset.sum_le_sum hpoint
    _ = N*c^2*J^2 := by simp [N, mul_assoc]
    _ ≤ N*c^2*(N*D*F) :=
      mul_le_mul_of_nonneg_left (jetL1Sum_sq_le_energy Γ A s m e z)
        (mul_nonneg hN (sq_nonneg c))
    _ ≤ N*c^2*(N*D^2*F) := by
      gcongr
    _ = _ := by dsimp [multiplierBudget,N,c,D,F]; ring

#print axioms scalar_mul_jet_energy_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeTensorAlgebra
end
