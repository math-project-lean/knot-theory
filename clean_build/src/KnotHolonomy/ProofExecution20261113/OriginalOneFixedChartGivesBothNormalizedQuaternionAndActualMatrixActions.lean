import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalEnergyBoundsTheNormalizedGaugeInEveryMovingWindow
import KnotHolonomy.ProofExecution20261113.OriginalQuaternionNormalizationKeepsTheCovariantDerivativeSmall
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace Classical
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.ProofExecution20261113
local notation "X" => EuclideanSpace ℝ (Fin 4)
local notation "Q" => Quaternion ℝ
open OriginalQuaternionNormalizationKeepsTheCovariantDerivativeSmall
open private normalized_fderiv from
  KnotHolonomy.ProofExecution20261113.OriginalThePhysicalEnergyBoundsTheNormalizedGaugeInEveryMovingWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedChartGivesBothNormalizedQuaternionAndActualMatrixActions

private def readQ (M : Matrix2) : Q :=
  ⟨(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im⟩

private def unitQ (q : Q) : Q := ‖q‖⁻¹ • q

private def projectQ (q h : Q) : Q :=
  ‖q‖⁻¹ • (h - ⟪unitQ q, h⟫_ℝ • unitQ q)

/- Obtain the Fréchet derivative before fixing the two connection
   coefficients. The norm and the derivative refer to the same field. -/
private theorem normalization_at (x : X) (W : X → Q)
    (hw : DifferentiableAt ℝ W x) (hn : W x ≠ 0) :
    let P := fun z => unitQ (W z)
    DifferentiableAt ℝ P x ∧ ‖P x‖ = 1 ∧
      ∀ v : X, fderiv ℝ P x v = projectQ (W x) (fderiv ℝ W x v) := by
  intro P
  have hzero : (0 : Matrix2) ∈ su2 := by
    rw [KnotHolonomy.Analysis.SU2AngularConnection.mem_su2]
    simp
  obtain ⟨_, _, _, _, _, hnormal⟩ :=
    quaternion_normalization_keeps_the_covariant_derivative_small 0 0 hzero hzero
  obtain ⟨hp, _, _, _, _, _, hd, _⟩ := hnormal (W x) hn
  have hline (f : ℝ → Q) (t : ℝ) (h : Q)
      (hft : f t = W x) (hf : HasDerivAt f h t) :
      HasDerivAt (fun s => ‖f s‖⁻¹ • f s) (projectQ (W x) h) t :=
    (hd f t h hft hf).2
  obtain ⟨hP, hdP⟩ := normalized_fderiv W x hw hn (projectQ (W x)) hline
  exact ⟨hP, hp, hdP⟩

/- The covariant derivative identity uses the actual pair (B,C).
   The entry formula fixes its inverse coordinate map on all matrices. -/
private theorem normalized_row (q h : Q) (B C : Matrix2)
    (hn : q ≠ 0) (hb : B ∈ su2) (hc : C ∈ su2) :
    projectQ q h + readQ B * unitQ q - unitQ q * readQ C =
      projectQ q (h + readQ B * q - q * readQ C) := by
  obtain ⟨_, ψ, _, ht, _, hnormal⟩ :=
    quaternion_normalization_keeps_the_covariant_derivative_small B C hb hc
  obtain ⟨_, _, _, _, _, _, _, hcov⟩ := hnormal q hn
  have hrow :
      projectQ q h + ψ B * unitQ q - unitQ q * ψ C =
        projectQ q (h + ψ B * q - q * ψ C) :=
    (hcov h).2.1
  have eb : ψ B = readQ B := ht B
  have ec : ψ C = readQ C := ht C
  rw [eb, ec] at hrow
  exact hrow

private theorem cancel_projection (p b : Q) (hp : ‖p‖ = 1) :
    -(b * star p) * p = -b := by
  have hinv : star p * p = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
      hp, one_mul, Quaternion.coe_one]
  rw [neg_mul, mul_assoc, hinv, mul_one]

private theorem corrected_row (p h l r b : Q) (hp : ‖p‖ = 1)
    (hb : h + l * p - p * r = b) :
    h + (l + -(b * star p)) * p = p * r := by
  calc
    h + (l + -(b * star p)) * p =
        h + l * p + -(b * star p) * p := by rw [add_mul, add_assoc]
    _ = h + l * p - b := by rw [cancel_projection p b hp, sub_eq_add_neg]
    _ = p * r := by rw [← hb, sub_sub_cancel]

private theorem normalized_action (x v : X) (W : X → Q)
    (B C : Matrix2) (r : Q)
    (hn : W x ≠ 0) (hb : B ∈ su2) (hc : C ∈ su2)
    (hr : fderiv ℝ W x v + readQ B * W x - W x * readQ C = r) :
    let P := fun z => unitQ (W z)
    let a := -(projectQ (W x) r * star (P x))
    ‖P x‖ = 1 →
    fderiv ℝ P x v = projectQ (W x) (fderiv ℝ W x v) →
    fderiv ℝ P x v + (readQ B + a) * P x = P x * readQ C := by
  intro P a hp hd
  have hcov : fderiv ℝ P x v + readQ B * P x - P x * readQ C =
      projectQ (W x) r := by
    rw [hd]
    exact (normalized_row (W x) (fderiv ℝ W x v) B C hn hb hc).trans
      (congrArg (projectQ (W x)) hr)
  exact corrected_row (P x) _ _ _ _ hp hcov

/- Compose the two actions in the indicated order. C acts on the right
   of P and on the left of Y, so no commutativity is needed. -/
private theorem compose_rows (p y dp dy l c r : Q)
    (hp : dp + l * p = p * c)
    (hy : dy + c * y = y * r) :
    p * dy + dp * y + l * (p * y) = p * y * r := by
  calc
    p * dy + dp * y + l * (p * y) =
        p * dy + (dp * y + l * p * y) := by rw [add_assoc, mul_assoc l]
    _ = p * dy + (dp + l * p) * y := by rw [add_mul]
    _ = p * dy + (p * c) * y := by rw [hp]
    _ = p * (dy + c * y) := by rw [mul_add, mul_assoc p c]
    _ = p * y * r := by rw [hy, mul_assoc]

private theorem product_at (x v : X) (P Y : X → Q)
    (hp : DifferentiableAt ℝ P x) (hy : DifferentiableAt ℝ Y x) :
    fderiv ℝ (fun z => P z * Y z) x v =
      P x * fderiv ℝ Y x v + fderiv ℝ P x v * Y x := by
  change fderiv ℝ (P * Y) x v = _
  rw [fderiv_mul' hp hy]
  rfl

private theorem product_action (x v : X) (P Y : X → Q)
    (l c r : Q)
    (hp : DifferentiableAt ℝ P x) (hy : DifferentiableAt ℝ Y x)
    (hP : fderiv ℝ P x v + l * P x = P x * c)
    (hY : fderiv ℝ Y x v + c * Y x = Y x * r) :
    let U := fun z => P z * Y z
    fderiv ℝ U x v + l * U x = U x * r := by
  intro U
  unfold U
  rw [product_at x v P Y hp hy]
  exact compose_rows (P x) (Y x) _ _ l c r hP hY

/- A real linear matrix representation sends the already corrected
   quaternion coefficient to B + ρ a, including its full perturbation. -/
private theorem matrix_row (ρ : Q →L[ℝ] Matrix2)
    (hm : ∀ q r, ρ (q * r) = ρ q * ρ r)
    (hr : ∀ M ∈ su2, ρ (readQ M) = M)
    (B A : Matrix2) (hb : B ∈ su2) (ha : A ∈ su2)
    (u du a : Q) (h : du + (readQ B + a) * u = u * readQ A) :
    ρ du + (B + ρ a) * ρ u = ρ u * A := by
  have hleft : ρ ((readQ B + a) * u) = (B + ρ a) * ρ u := by
    rw [hm, map_add, hr B hb]
  have hright : ρ (u * readQ A) = ρ u * A := by
    rw [hm, hr A ha]
  calc
    ρ du + (B + ρ a) * ρ u = ρ (du + (readQ B + a) * u) := by
      rw [map_add, hleft]
    _ = ρ (u * readQ A) := congrArg ρ h
    _ = ρ u * A := hright

private theorem matrix_derivative (ρ : Q →L[ℝ] Matrix2)
    (x : X) (U : X → Q) (hu : DifferentiableAt ℝ U x) :
    let V := fun z => ρ (U z)
    DifferentiableAt ℝ V x ∧
      ∀ v : X, fderiv ℝ V x v = ρ (fderiv ℝ U x v) := by
  intro V
  have h : HasFDerivAt V (ρ.comp (fderiv ℝ U x)) x :=
    ρ.hasFDerivAt.comp x hu.hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  intro v
  rw [h.fderiv]
  rfl

private theorem matrix_action (x : X) (U : X → Q)
    (A B : Fin 4 → Matrix2) (α : Fin 4 → Q)
    (hu : DifferentiableAt ℝ U x) (hn : ‖U x‖ = 1)
    (hba : ∀ i, B i ∈ su2 ∧ A i ∈ su2)
    (he : ∀ i, fderiv ℝ U x (EuclideanSpace.single i (1 : ℝ)) +
      (readQ (B i) + α i) * U x = U x * readQ (A i))
    (ρ : Q →L[ℝ] Matrix2)
    (hm : ∀ q r, ρ (q * r) = ρ q * ρ r)
    (hr : ∀ M ∈ su2, ρ (readQ M) = M)
    (hs : ∀ q, ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ‖q‖ = 1) :
    let V := fun z => ρ (U z)
    DifferentiableAt ℝ V x ∧ V x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ∀ i, fderiv ℝ V x (EuclideanSpace.single i (1 : ℝ)) +
        (B i + ρ (α i)) * V x = V x * A i := by
  intro V
  obtain ⟨hv, hd⟩ := matrix_derivative ρ x U hu
  refine ⟨hv, (hs (U x)).mpr hn, ?_⟩
  intro i
  have hdir : fderiv ℝ V x (EuclideanSpace.single i (1 : ℝ)) =
      ρ (fderiv ℝ U x (EuclideanSpace.single i (1 : ℝ))) :=
    hd (EuclideanSpace.single i (1 : ℝ))
  rw [hdir]
  exact matrix_row ρ hm hr (B i) (A i) (hba i).1 (hba i).2
    (U x) _ (α i) (he i)

theorem one_fixed_chart_gives_both_normalized_quaternion_and_actual_matrix_actions :
  ∀ (x : X) (W Y : X → Q) (A B C : Fin 4 → Matrix2) (R : Fin 4 → Q),
    let ψ := fun M : Matrix2 =>
      (⟨(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im⟩ : Q)
    let d := fun (u : X → Q) (i : Fin 4) =>
      fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))
    DifferentiableAt ℝ W x → W x ≠ 0 →
    DifferentiableAt ℝ Y x → ‖Y x‖ = 1 →
    (∀ i, B i ∈ su2 ∧ C i ∈ su2 ∧ A i ∈ su2) →
    (∀ i, d W i + ψ (B i) * W x - W x * ψ (C i) = R i) →
    (∀ i, d Y i + ψ (C i) * Y x = Y x * ψ (A i)) →
    let P := fun z => ‖W z‖⁻¹ • W z
    let α := fun i => -((‖W x‖⁻¹ • (R i - ⟪P x, R i⟫_ℝ • P x)) * star (P x))
    let U := fun z => P z * Y z
    DifferentiableAt ℝ P x ∧ ‖P x‖ = 1 ∧
    (∀ i, d P i + (ψ (B i) + α i) * P x = P x * ψ (C i)) ∧
    DifferentiableAt ℝ U x ∧ ‖U x‖ = 1 ∧
    (∀ i, d U i + (ψ (B i) + α i) * U x = U x * ψ (A i)) ∧
    ∀ ρ : Q →L[ℝ] Matrix2,
    (∀ q r, ρ (q * r) = ρ q * ρ r) →
    (∀ M ∈ su2, ρ (ψ M) = M) →
    (∀ q, ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ‖q‖ = 1) →
    let V := fun z => ρ (U z)
    DifferentiableAt ℝ V x ∧ V x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
    ∀ i, fderiv ℝ V x (EuclideanSpace.single i (1 : ℝ)) +
      (B i + ρ (α i)) * V x = V x * A i := by
  intro x W Y A B C R ψ d hw hn hy hy1 hsu hW hY P α U
  obtain ⟨hp, hp1, hdp⟩ := normalization_at x W hw hn
  have hP (i : Fin 4) :
      d P i + (ψ (B i) + α i) * P x = P x * ψ (C i) := by
    let v := EuclideanSpace.single i (1 : ℝ)
    have hdir : fderiv ℝ P x v = projectQ (W x) (fderiv ℝ W x v) := hdp v
    exact normalized_action x v W (B i) (C i) (R i) hn
      (hsu i).1 (hsu i).2.1 (hW i) hp1 hdir
  have hu : DifferentiableAt ℝ U x := hp.mul hy
  have hu1 : ‖U x‖ = 1 := by
    have hunit : ‖P x‖ = 1 := hp1
    change ‖P x * Y x‖ = 1
    rw [norm_mul, hunit, hy1, one_mul]
  have hU (i : Fin 4) :
      d U i + (ψ (B i) + α i) * U x = U x * ψ (A i) :=
    product_action x (EuclideanSpace.single i (1 : ℝ)) P Y
      (ψ (B i) + α i) (ψ (C i)) (ψ (A i)) hp hy (hP i) (hY i)
  refine ⟨hp, hp1, hP, hu, hu1, hU, ?_⟩
  intro ρ hm hr hs
  exact matrix_action x U A B α hu hu1
    (fun i => ⟨(hsu i).1, (hsu i).2.2⟩) hU ρ hm hr hs

private theorem checkedExpected :
  ∀ (x : X) (W Y : X → Q) (A B C : Fin 4 → Matrix2) (R : Fin 4 → Q),
    let ψ := fun M : Matrix2 =>
      (⟨(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im⟩ : Q)
    let d := fun (u : X → Q) (i : Fin 4) =>
      fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))
    DifferentiableAt ℝ W x → W x ≠ 0 →
    DifferentiableAt ℝ Y x → ‖Y x‖ = 1 →
    (∀ i, B i ∈ su2 ∧ C i ∈ su2 ∧ A i ∈ su2) →
    (∀ i, d W i + ψ (B i) * W x - W x * ψ (C i) = R i) →
    (∀ i, d Y i + ψ (C i) * Y x = Y x * ψ (A i)) →
    let P := fun z => ‖W z‖⁻¹ • W z
    let α := fun i => -((‖W x‖⁻¹ • (R i - ⟪P x, R i⟫_ℝ • P x)) * star (P x))
    let U := fun z => P z * Y z
    DifferentiableAt ℝ P x ∧ ‖P x‖ = 1 ∧
    (∀ i, d P i + (ψ (B i) + α i) * P x = P x * ψ (C i)) ∧
    DifferentiableAt ℝ U x ∧ ‖U x‖ = 1 ∧
    (∀ i, d U i + (ψ (B i) + α i) * U x = U x * ψ (A i)) ∧
    ∀ ρ : Q →L[ℝ] Matrix2,
    (∀ q r, ρ (q * r) = ρ q * ρ r) →
    (∀ M ∈ su2, ρ (ψ M) = M) →
    (∀ q, ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ‖q‖ = 1) →
    let V := fun z => ρ (U z)
    DifferentiableAt ℝ V x ∧ V x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
    ∀ i, fderiv ℝ V x (EuclideanSpace.single i (1 : ℝ)) +
      (B i + ρ (α i)) * V x = V x * A i := one_fixed_chart_gives_both_normalized_quaternion_and_actual_matrix_actions

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedChartGivesBothNormalizedQuaternionAndActualMatrixActions
