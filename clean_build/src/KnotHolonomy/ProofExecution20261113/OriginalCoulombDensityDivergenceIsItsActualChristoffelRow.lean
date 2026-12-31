import KnotHolonomy.ProofExecution20261113.OriginalMovedRescalingCombinesItsActualMetricAndForcing
import KnotHolonomy.ProofExecution20261113.OriginalBallMetricChoicesShareTheirActualFirstRows
import KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombDensityDivergenceIsItsActualChristoffelRow

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ MetricField)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows physicalDelta)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (FieldJet metricDelta)
open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeMetricDerivative nativeChristoffel)

def actualChristoffelDivergence (g : MetricField) (a : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V) (x : E4) : V :=
  -(∑ j : Fin 4, ∑ i : Fin 4,
    (g x)⁻¹ j i • (J j i x - ∑ k : Fin 4, nativeChristoffel g x j i k • a k x))

def ExpectedActualDeterminantDerivativeReadsItsJacobiTrace : Prop :=
  ∀ (g : MetricField) (x : E4), (∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) →
    (g x).det ≠ 0 → ∀ k : Fin 4,
      fderiv ℝ (fun y => (g y).det) x (S4StereographicMetric.basis k) =
        (g x).det * (∑ i : Fin 4, ∑ j : Fin 4, (g x)⁻¹ j i * nativeMetricDerivative g x k i j)

def ExpectedActualInverseDerivativeReadsTheSamePhysicalMatrix : Prop :=
  ∀ (g : MetricField) (x : E4), (∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) →
    (g x).det ≠ 0 → ∀ k i j : Fin 4,
      fderiv ℝ (fun y => (g y)⁻¹ i j) x (S4StereographicMetric.basis k) =
        -(∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ i p * nativeMetricDerivative g x k p q * (g x)⁻¹ q j)

def ExpectedActualPhysicalDensityContractsTheSameChristoffel : Prop :=
  ∀ (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ),
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → (∀ x ∈ ClosedBall, (g x).PosDef) →
    physicalCoefficientRows g ρ G n → ∀ x ∈ Ball, ∀ k : Fin 4,
      (∑ j : Fin 4, nativeMetricDerivative G x j j k) =
        -(ρ x) * (∑ j : Fin 4, ∑ i : Fin 4, (g x)⁻¹ j i * nativeChristoffel g x j i k)

def ExpectedActualPhysicalDivergenceIsTheSameChristoffelRow : Prop :=
  ∀ (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ),
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → (∀ x ∈ ClosedBall, (g x).PosDef) →
    physicalCoefficientRows g ρ G n →
    ∀ (a : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V),
      ∀ x ∈ Ball, physicalDelta ρ G a J x = actualChristoffelDivergence g a J x

def ExpectedActualWeakCoulombGraphHasTheSameChristoffelEquation : Prop :=
  ∀ (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ),
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → (∀ x ∈ ClosedBall, (g x).PosDef) →
    physicalCoefficientRows g ρ G n →
      ∀ a : FieldJet 2,
        metricDelta ρ G a =ᵐ[μ]
          actualChristoffelDivergence g (fun i x => (a i).1 x) (fun j i x => (a i).2 j x)

set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 4096

private abbrev Gram := Matrix (Fin 4) (Fin 4) ℝ

private theorem det_by_rows (A : Gram) :
    A.det = ∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 4, A i (σ i) := by
  rw [← Matrix.det_transpose A, Matrix.det_apply']
  rfl

private theorem determinant_differentiable (g : MetricField) (x : E4)
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) :
    DifferentiableAt ℝ (fun y => (g y).det) x := by
  classical
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ =>
    (HasFDerivAt.finsetProd (u := Finset.univ)
      (fun j _ => (hg (σ j) j).hasFDerivAt)).differentiableAt.const_mul _

private theorem determinant_derivative_by_rows (g : MetricField) (x v : E4)
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) :
    fderiv ℝ (fun y => (g y).det) x v =
      ∑ i : Fin 4, ((g x).updateRow i (fun j => fderiv ℝ (fun y => g y i j) x v)).det := by
  classical
  have hp (σ : Equiv.Perm (Fin 4)) : DifferentiableAt ℝ
      (fun y => ∏ i : Fin 4, g y i (σ i)) x :=
    (HasFDerivAt.finsetProd (u := Finset.univ)
      (fun i _ => (hg i (σ i)).hasFDerivAt)).differentiableAt
  have hd (σ : Equiv.Perm (Fin 4)) :
      fderiv ℝ (fun y => ∏ i : Fin 4, g y i (σ i)) x =
        ∑ i : Fin 4, (∏ j ∈ Finset.univ.erase i, g x j (σ j)) •
          fderiv ℝ (fun y => g y i (σ i)) x :=
    fderiv_finsetProd (u := Finset.univ) (g := fun i y => g y i (σ i))
      (fun i _ => hg i (σ i))
  simp only [det_by_rows]
  rw [fderiv_fun_sum fun σ _ => (hp σ).const_mul _]
  simp only [fderiv_const_mul (hp _), _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul]
  simp_rw [hd, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  rw [← Finset.prod_erase_mul Finset.univ
    (fun j => ((g x).updateRow i (fun k => fderiv ℝ (fun y => g y i k) x v)) j (σ j))
    (Finset.mem_univ i)]
  rw [Matrix.updateRow_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hj)]

private theorem determinant_replace_row (A D : Gram) (hA : A.det ≠ 0) (i : Fin 4) :
    (A.updateRow i (D i)).det = A.det * (∑ j : Fin 4, A⁻¹ j i * D i j) := by
  classical
  have hUnit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hRow : (∑ j : Fin 4, (D * A⁻¹) i j • A j) = D i := by
    ext k
    have hCancel : (D * A⁻¹) * A = D := by
      rw [mul_assoc, Matrix.nonsing_inv_mul A hUnit, mul_one]
    have h := congrArg (fun M : Gram => M i k) hCancel
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply] using h
  nth_rw 1 [← hRow]
  rw [Matrix.det_updateRow_sum]
  simp only [smul_eq_mul, Matrix.mul_apply, mul_comm]

theorem the_actual_determinant_derivative_reads_its_jacobi_trace :
    ExpectedActualDeterminantDerivativeReadsItsJacobiTrace := by
  intro g x hg hDet k
  rw [determinant_derivative_by_rows g x _ hg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact determinant_replace_row (g x)
    (Matrix.of fun i j => nativeMetricDerivative g x k i j) hDet i

private theorem inverse_entry_differentiable (g : MetricField) (x : E4)
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) (hDet : (g x).det ≠ 0)
    (i j : Fin 4) : DifferentiableAt ℝ (fun y => (g y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((determinant_differentiable g x hg).inv hDet).mul
  apply determinant_differentiable
  intro k l
  by_cases hk : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simpa only [Matrix.updateRow_ne hk] using hg k l

private theorem derivative_sum_products (a b : Fin 4 → E4 → ℝ) (x v : E4)
    (ha : ∀ j, DifferentiableAt ℝ (a j) x) (hb : ∀ j, DifferentiableAt ℝ (b j) x) :
    fderiv ℝ (fun y => ∑ j : Fin 4, a j y * b j y) x v =
      ∑ j : Fin 4, (fderiv ℝ (a j) x v * b j x + a j x * fderiv ℝ (b j) x v) := by
  rw [fderiv_fun_sum (u := Finset.univ) (A := fun j y => a j y * b j y)
    (fun j _ => (ha j).mul (hb j))]
  simp only [_root_.sum_apply, fderiv_fun_mul (ha _) (hb _),
    _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem the_actual_inverse_derivative_reads_the_same_physical_matrix :
    ExpectedActualInverseDerivativeReadsTheSamePhysicalMatrix := by
  intro g x hg hDet k i j
  let M : Gram := g x
  let v : E4 := S4StereographicMetric.basis k
  let D : Gram := Matrix.of fun p q => fderiv ℝ (fun y => g y p q) x v
  let N : Gram := Matrix.of fun p q => fderiv ℝ (fun y => (g y)⁻¹ p q) x v
  have hUnit : IsUnit M.det := isUnit_iff_ne_zero.mpr hDet
  have hGerm : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
    (determinant_differentiable g x hg).continuousAt.eventually_ne hDet
  have hZero : D * M⁻¹ + M * N = 0 := by
    ext p q
    have he : (fun y => (g y * (g y)⁻¹) p q) =ᶠ[𝓝 x] fun _ => (1 : Gram) p q :=
      hGerm.mono fun y hy => congrArg (fun A : Gram => A p q)
        (Matrix.mul_nonsing_inv (g y) (isUnit_iff_ne_zero.mpr hy))
    simp only [Matrix.mul_apply] at he
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, D, M, N, Matrix.of_apply]
    rw [← Finset.sum_add_distrib]
    rw [← derivative_sum_products (fun l y => g y p l) (fun l y => (g y)⁻¹ l q) x v
      (fun l => hg p l) (fun l => inverse_entry_differentiable g x hg hDet l q)]
    rw [he.fderiv_eq]
    simp
  have hProduct := congrArg (fun A : Gram => M⁻¹ * A) hZero
  rw [mul_add, ← mul_assoc M⁻¹ M N, Matrix.nonsing_inv_mul M hUnit, one_mul, mul_zero] at hProduct
  have hInv : N = -(M⁻¹ * (D * M⁻¹)) := eq_neg_of_add_eq_zero_right hProduct
  have hEntry := congrArg (fun A : Gram => A i j) hInv
  simpa only [Matrix.neg_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc,
    M, N, D, Matrix.of_apply, v, nativeMetricDerivative] using hEntry

private theorem contract_christoffel (H : Gram) (D : Fin 4 → Gram)
    (hSym : ∀ i j, H i j = H j i) (k : Fin 4) :
    (∑ j : Fin 4, (((∑ p : Fin 4, ∑ q : Fin 4, H q p * D j p q) / 2) * H j k -
      (∑ p : Fin 4, ∑ q : Fin 4, H j p * D j p q * H q k))) =
      -(∑ j : Fin 4, ∑ i : Fin 4, H j i * ((1 / 2 : ℝ) * ∑ l : Fin 4,
        H k l * (D j i l + D i j l - D l j i))) := by
  let I := ∑ j : Fin 4, ∑ i : Fin 4, ∑ l : Fin 4, H j i * (H k l * D j i l)
  let S := ∑ j : Fin 4, ∑ i : Fin 4, ∑ l : Fin 4, H j i * (H k l * D l j i)
  have hInverse : (∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, H j p * D j p q * H q k) = I := by
    unfold I
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [hSym q k]
    ring
  have hSwap : (∑ j : Fin 4, ∑ i : Fin 4, ∑ l : Fin 4, H j i * (H k l * D i j l)) = I := by
    unfold I
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [hSym i j]
  have hShuffle : S = ∑ l : Fin 4, ∑ j : Fin 4, ∑ i : Fin 4, H j i * (H k l * D l j i) := by
    unfold S
    calc
      _ = ∑ j : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, H j i * (H k l * D l j i) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hDensity : (∑ j : Fin 4, ((∑ p : Fin 4, ∑ q : Fin 4, H q p * D j p q) / 2) * H j k) =
      (1 / 2 : ℝ) * S := by
    rw [hShuffle]
    simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [hSym q p, hSym l k]
    ring
  have hPull (B : Fin 4 → Fin 4 → Fin 4 → ℝ) :
      (∑ j : Fin 4, ∑ i : Fin 4, H j i * ((1 / 2 : ℝ) * ∑ l : Fin 4, H k l * B j i l)) =
        (1 / 2 : ℝ) * ∑ j : Fin 4, ∑ i : Fin 4, ∑ l : Fin 4, H j i * (H k l * B j i l) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [Finset.sum_sub_distrib, hDensity, hInverse, hPull (fun j i l => D j i l + D i j l - D l j i)]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  change (1 / 2 : ℝ) * S - I = -((1 / 2 : ℝ) * I + (1 / 2 : ℝ) * _ - (1 / 2 : ℝ) * S)
  rw [hSwap]
  ring

theorem the_actual_physical_density_contracts_the_same_christoffel :
    ExpectedActualPhysicalDensityContractsTheSameChristoffel := by
  intro g G ρ n hg hPos hPhysical x hx k
  have hBall : ∀ᶠ y in 𝓝 x, y ∈ Ball := Metric.isOpen_ball.mem_nhds hx
  have hPosDef := hPos x (Metric.ball_subset_closedBall hx)
  have hDet : 0 < (g x).det := hPosDef.det_pos
  obtain ⟨hρPos, hρRead, _⟩ := hPhysical.2.2.1 x (Metric.ball_subset_closedBall hx)
  have hgDiff : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x :=
    fun i j => ((hg i j).differentiable (by simp)) x
  let H : Gram := (g x)⁻¹
  let D (s : Fin 4) : Gram := Matrix.of (nativeMetricDerivative g x s)
  have hSymm : (g x).IsSymm := hPosDef.1.isSymm
  have hInvSymm : Hᵀ = H := by
    dsimp [H]
    rw [Matrix.transpose_nonsing_inv, hSymm.eq]
  have hSym (i j : Fin 4) : H i j = H j i :=
    (congrArg (fun M : Gram => M i j) hInvSymm).symm
  have hρGerm : ρ =ᶠ[𝓝 x] fun y => Real.sqrt (g y).det :=
    hBall.mono fun y hy => (hPhysical.2.2.1 y (Metric.ball_subset_closedBall hy)).2.1
  have hρDeriv (s : Fin 4) : fderiv ℝ ρ x (S4StereographicMetric.basis s) =
      ρ x * ((∑ p : Fin 4, ∑ q : Fin 4, H q p * D s p q) / 2) := by
    have hSquare : (ρ x) ^ 2 = (g x).det := hρRead ▸ Real.sq_sqrt hDet.le
    rw [hρGerm.fderiv_eq, _root_.fderiv_sqrt (determinant_differentiable g x hgDiff) hDet.ne',
      _root_.smul_apply, smul_eq_mul,
      the_actual_determinant_derivative_reads_its_jacobi_trace g x hgDiff hDet.ne',
      ← hρRead, ← hSquare]
    change (1 / (2 * ρ x)) * ((ρ x) ^ 2 * _) = ρ x * (_ / 2)
    simp only [H, D, Matrix.of_apply]
    field_simp [hρPos.ne']
  have hGDeriv (s i j : Fin 4) : nativeMetricDerivative G x s i j =
      ρ x * (((∑ p : Fin 4, ∑ q : Fin 4, H q p * D s p q) / 2) * H i j -
        ∑ p : Fin 4, ∑ q : Fin 4, H i p * D s p q * H q j) := by
    have he : (fun y => G y i j) =ᶠ[𝓝 x] fun y => ρ y * (g y)⁻¹ i j :=
      hBall.mono fun y hy => by
        simpa only [Matrix.smul_apply, smul_eq_mul] using congrArg (fun M : Gram => M i j)
          (hPhysical.2.2.1 y (Metric.ball_subset_closedBall hy)).2.2
    unfold nativeMetricDerivative
    rw [he.fderiv_eq, fderiv_fun_mul ((hPhysical.1.differentiable (by simp)) x)
      (inverse_entry_differentiable g x hgDiff hDet.ne' i j)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [hρDeriv, the_actual_inverse_derivative_reads_the_same_physical_matrix g x hgDiff hDet.ne']
    change ρ x * (- (∑ p : Fin 4, ∑ q : Fin 4, H i p * D s p q * H q j)) +
      H i j * (ρ x * ((∑ p : Fin 4, ∑ q : Fin 4, H q p * D s p q) / 2)) = _
    ring
  simp_rw [hGDeriv]
  rw [← Finset.mul_sum, contract_christoffel H D hSym k]
  change ρ x * (-(∑ j : Fin 4, ∑ i : Fin 4, (g x)⁻¹ j i * nativeChristoffel g x j i k)) = _
  ring

theorem the_actual_physical_divergence_is_the_same_christoffel_row :
    ExpectedActualPhysicalDivergenceIsTheSameChristoffelRow := by
  intro g G ρ n hg hPos hPhysical a J x hx
  obtain ⟨hρPos, _, hValue⟩ := hPhysical.2.2.1 x (Metric.ball_subset_closedBall hx)
  let H : Gram := (g x)⁻¹
  let K (j i k : Fin 4) := nativeChristoffel g x j i k
  have hJet : (∑ j : Fin 4, ∑ i : Fin 4, G x j i • J j i x) =
      ρ x • (∑ j : Fin 4, ∑ i : Fin 4, H j i • J j i x) := by
    simp only [hValue, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul, H]
  have hConn : (∑ j : Fin 4, ∑ k : Fin 4, nativeMetricDerivative G x j j k • a k x) =
      -(ρ x) • (∑ j : Fin 4, ∑ i : Fin 4, H j i • (∑ k : Fin 4, K j i k • a k x)) := by
    have hCoeff (k : Fin 4) : (∑ j : Fin 4, nativeMetricDerivative G x j j k) =
        -(ρ x) * (∑ j : Fin 4, ∑ i : Fin 4, H j i * K j i k) :=
      the_actual_physical_density_contracts_the_same_christoffel g G ρ n hg hPos hPhysical x hx k
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hCoeff, mul_smul]
    rw [← Finset.smul_sum]
    congr 1
    simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
    calc
      _ = ∑ j : Fin 4, ∑ k : Fin 4, ∑ i : Fin 4, H j i • K j i k • a k x := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  change -((ρ x)⁻¹) • (∑ j : Fin 4, ∑ i : Fin 4,
      (nativeMetricDerivative G x j j i • a i x + G x j i • J j i x)) =
    -(∑ j : Fin 4, ∑ i : Fin 4, H j i • (J j i x - ∑ k : Fin 4, K j i k • a k x))
  simp only [Finset.sum_add_distrib, hConn, hJet, smul_add, smul_smul, mul_neg, neg_mul,
    inv_mul_cancel₀ hρPos.ne', neg_neg, one_smul, neg_one_smul, smul_sub, Finset.sum_sub_distrib]
  abel

theorem the_same_actual_weak_coulomb_graph_has_its_christoffel_equation :
    ExpectedActualWeakCoulombGraphHasTheSameChristoffelEquation := by
  intro g G ρ n hg hPos hPhysical a
  exact (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx =>
    the_actual_physical_divergence_is_the_same_christoffel_row g G ρ n hg hPos hPhysical
      (fun i y => (a i).1 y) (fun j i y => (a i).2 j y) x hx

end KnotHolonomy.ProofExecution20261113.OriginalCoulombDensityDivergenceIsItsActualChristoffelRow

#print axioms KnotHolonomy.ProofExecution20261113.OriginalCoulombDensityDivergenceIsItsActualChristoffelRow.the_actual_determinant_derivative_reads_its_jacobi_trace
#print axioms KnotHolonomy.ProofExecution20261113.OriginalCoulombDensityDivergenceIsItsActualChristoffelRow.the_actual_inverse_derivative_reads_the_same_physical_matrix
#print axioms KnotHolonomy.ProofExecution20261113.OriginalCoulombDensityDivergenceIsItsActualChristoffelRow.the_actual_physical_density_contracts_the_same_christoffel
#print axioms KnotHolonomy.ProofExecution20261113.OriginalCoulombDensityDivergenceIsItsActualChristoffelRow.the_actual_physical_divergence_is_the_same_christoffel_row
#print axioms KnotHolonomy.ProofExecution20261113.OriginalCoulombDensityDivergenceIsItsActualChristoffelRow.the_same_actual_weak_coulomb_graph_has_its_christoffel_equation
