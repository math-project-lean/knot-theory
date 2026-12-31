import KnotHolonomy.ProofExecution20261113.OriginalTheActualUniformChartRowsReadAlongEveryBoundedFamilyOfLiftedVelocities

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheActualUniformChartRowsReadAlongEveryBoundedFamilyOfLiftedVelocities
private abbrev loopTransportNormedAddGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] loopTransportNormedAddGroup

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameActualLiftVelocitiesActByTheDifferentiatedPhysicalFrameTransport

universe u

/-- A product entry is the sum of exactly two complex products.  We use
the elementwise norm throughout, including on the intermediate product. -/
private theorem two_by_two_product_bound (A B : Matrix2) :
    ‖A * B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity)).2
  intro i j
  have term (k : Fin 2) :
      ‖A i k * B k j‖ ≤ ‖A‖ * ‖B‖ := by
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
      (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
  calc
    ‖(A * B) i j‖ =
        ‖A i 0 * B 0 j + A i 1 * B 1 j‖ := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    _ ≤ ‖A i 0 * B 0 j‖ + ‖A i 1 * B 1 j‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖A‖ * ‖B‖ := add_le_add (term 0) (term 1)
    _ = 2 * ‖A‖ * ‖B‖ := by ring

/-- The two factors acting on an observed matrix are bounded in the
same norm.  The right factor is the actual star of the left one. -/
private theorem bounds_on_both_sides (U : Matrix2) (hU : U * star U = 1) :
    ‖U‖ ≤ 1 ∧ ‖star U‖ ≤ 1 := by
  have hrow : U * Uᴴ = 1 := hU
  have hsum (i : Fin 2) :
      Complex.normSq (U i 0) + Complex.normSq (U i 1) = 1 := by
    have h := congrArg (fun P : Matrix2 => (P i i).re) hrow
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re] at h
    simpa [Complex.normSq_apply] using h
  have hentry (i j : Fin 2) : ‖U i j‖ ≤ 1 := by
    have hs : Complex.normSq (U i j) ≤ 1 := by
      fin_cases j
      · exact (le_add_of_nonneg_right (Complex.normSq_nonneg (U i 1))).trans (hsum i).le
      · exact (le_add_of_nonneg_left (Complex.normSq_nonneg (U i 0))).trans (hsum i).le
    rw [Complex.normSq_eq_norm_sq] at hs
    nlinarith
  have hu : ‖U‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr hentry
  refine ⟨hu, ?_⟩
  change ‖Uᴴ‖ ≤ 1
  rw [Matrix.norm_conjTranspose]
  exact hu

/-- Only the value of the operator at the chosen time enters the estimate. -/
private theorem frame_bound
    (T : Matrix2 →L[ℝ] Matrix2) (U : Matrix2)
    (hU : U * star U = 1)
    (hT : ∀ M, T M = U * M * star U)
    (A : Matrix2) : ‖T A‖ ≤ 4 * ‖A‖ := by
  rw [hT A]
  obtain ⟨hl, hr⟩ := bounds_on_both_sides U hU
  have hleft : ‖U * A‖ ≤ 2 * ‖A‖ := by
    calc
      ‖U * A‖ ≤ 2 * ‖U‖ * ‖A‖ := two_by_two_product_bound U A
      _ ≤ 2 * 1 * ‖A‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hl (by norm_num)) (norm_nonneg A)
      _ = 2 * ‖A‖ := by rw [mul_one]
  calc
    ‖U * A * star U‖ ≤ 2 * ‖U * A‖ * ‖star U‖ :=
      two_by_two_product_bound (U * A) (star U)
    _ ≤ 2 * (2 * ‖A‖) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hleft (by norm_num)) hr
        (norm_nonneg _) (by positivity)
    _ = 4 * ‖A‖ := by ring

/-- A pointwise conjugation preserves products. The cancellation here uses
the opposite unitary identity to the one used in the norm bound. -/
private theorem frame_product
    (T : Matrix2 →L[ℝ] Matrix2) (D : Matrix2)
    (hD : star D * D = 1)
    (hT : ∀ M, T M = D * M * star D)
    (M N : Matrix2) :
    T (M * N) = T M * T N := by
  have cancel : (D * M * star D) * D = D * M := by
    rw [mul_assoc, hD, mul_one]
  calc
    T (M * N) = D * (M * N) * star D := hT _
    _ = (D * M) * N * star D := by rw [← mul_assoc D M N]
    _ = ((D * M * star D) * D) * N * star D := by rw [cancel]
    _ = (D * M * star D) * (D * N * star D) := by
      simp only [mul_assoc]
    _ = T M * T N := by rw [hT M, hT N]

/-- Differentiate the moving operator itself. Its commutator puts the
same additive correction on both coefficients. -/
private theorem frame_derivative
    (I : Set ℝ) (t : ℝ)
    (q : ℝ → Matrix2) (A B R : Matrix2)
    (T : ℝ → Matrix2 →L[ℝ] Matrix2) (dT : Matrix2 →L[ℝ] Matrix2)
    (hq : HasDerivWithinAt q (q t * A - B * q t) I t)
    (hT : HasDerivWithinAt T dT I t)
    (hd : ∀ M, dT M = T t M * R - R * T t M)
    (hmul : ∀ M N, T t (M * N) = T t M * T t N) :
    HasDerivWithinAt (fun s => T s (q s))
      (T t (q t) * (T t A + R) - (T t B + R) * T t (q t)) I t := by
  have hprod : HasDerivWithinAt (fun s => T s (q s))
      (dT (q t) + T t (q t * A - B * q t)) I t :=
    hT.clm_apply hq
  have hvalue :
      dT (q t) + T t (q t * A - B * q t) =
        T t (q t) * (T t A + R) - (T t B + R) * T t (q t) := by
    calc
      _ = (T t (q t) * R - R * T t (q t)) +
          (T t (q t * A) - T t (B * q t)) := by
        rw [hd, map_sub]
      _ = (T t (q t) * R - R * T t (q t)) +
          (T t (q t) * T t A - T t B * T t (q t)) := by
        rw [hmul (q t) A, hmul B (q t)]
      _ = _ := by
        rw [mul_add, add_mul]
        abel
  rw [hvalue] at hprod
  exact hprod

theorem the_full_transported_chart_coefficients_share_the_corrected_equation_and_the_uniform_cauchy_bound :
  ∀ (W Y : Type u) [Finite W]
    (X : W → Set E4) (Q : W → ℕ → E4 → Matrix2)
    (A B : W → ℕ → Fin 4 → E4 → V) (C : W → Fin 4 → E4 → V),
    let e := S4StereographicMetric.basis
    (∀ w, IsOpen (X w)) →
    (∀ w n, ContDiffOn ℝ 1 (Q w n) (X w)) →
    (∀ w n j z, z ∈ X w →
      fderiv ℝ (Q w n) z (e j) + matrixRead (B w n j z) * Q w n z =
        Q w n z * matrixRead (A w n j z)) →
    (∀ w j, TendstoUniformlyOn (fun n => B w n j) (C w j) atTop (X w)) →
    ∀ (σ : Y → W) (τ : Y → ℝ) (z : Y → ℝ → E4) (v : Y → E4),
    let I₀ := Icc (0 : ℝ) 1
    let a := fun n y => ∑ j : Fin 4, v y j • matrixRead (A (σ y) n j (z y (τ y)))
    let b := fun n y => ∑ j : Fin 4, v y j • matrixRead (B (σ y) n j (z y (τ y)))
    let q := fun n y s => Q (σ y) n (z y s)
    (∀ y, z y (τ y) ∈ X (σ y)) →
    (∀ y, HasDerivWithinAt (z y) (v y) I₀ (τ y)) →
    (∃ D : ℝ, 0 ≤ D ∧ ∀ y j, ‖v y j‖ ≤ D) →
    ∀ (T : Y → ℝ → Matrix2 →L[ℝ] Matrix2)
      (dT : Y → Matrix2 →L[ℝ] Matrix2) (R : Y → Matrix2),
      (∀ y, HasDerivWithinAt (T y) (dT y) I₀ (τ y)) →
      (∀ y M, dT y M = T y (τ y) M * R y - R y * T y (τ y) M) →
      (∀ y, ∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧
        ∀ M, T y (τ y) M = D * M * star D) →
      let G := fun n y s => T y s (q n y s)
      let a₁ := fun n y => T y (τ y) (a n y) + R y
      let b₁ := fun n y => T y (τ y) (b n y) + R y
      (∀ n y, HasDerivWithinAt (G n y)
        (G n y (τ y) * a₁ n y - b₁ n y * G n y (τ y)) I₀ (τ y)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y,
        ‖b₁ m y - b₁ n y‖ < ε) := by
  intro W Y _ X Q A B C e hopen hsmooth hrow hlim
    σ τ z v I₀ a b q hx hz hv T dT R hT hd hunit G a₁ b₁
  have hlift :=
    the_same_classical_gauge_equations_along_the_chosen_lifts_have_uniformly_cauchy_corrected_velocity_coefficients
      W Y X Q A B C hopen hsmooth hrow hlim σ τ z v hx hz hv
  have hq : ∀ n y,
      HasDerivWithinAt (q n y)
        (q n y (τ y) * a n y - b n y * q n y (τ y)) I₀ (τ y) :=
    hlift.1
  have hb : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y,
      ‖b m y - b n y‖ < ε :=
    hlift.2
  constructor
  · intro n y
    obtain ⟨D, _, hright, hconj⟩ := hunit y
    have hmul : ∀ M N, T y (τ y) (M * N) =
        T y (τ y) M * T y (τ y) N :=
      frame_product (T y (τ y)) D hright hconj
    exact frame_derivative I₀ (τ y) (q n y) (a n y) (b n y) (R y)
      (T y) (dT y) (hq n y) (hT y) (hd y) hmul
  · intro ε hε
    obtain ⟨N, hN⟩ := hb (ε / 4) (by positivity)
    refine ⟨N, ?_⟩
    intro m hm n hn y
    obtain ⟨D, hleft, _, hconj⟩ := hunit y
    have hcancel :
        b₁ m y - b₁ n y = T y (τ y) (b m y - b n y) := by
      change (T y (τ y) (b m y) + R y) - (T y (τ y) (b n y) + R y) =
        T y (τ y) (b m y - b n y)
      rw [map_sub, add_sub_add_right_eq_sub]
    calc
      ‖b₁ m y - b₁ n y‖ = ‖T y (τ y) (b m y - b n y)‖ :=
        congrArg (fun M : Matrix2 => ‖M‖) hcancel
      _ ≤ 4 * ‖b m y - b n y‖ :=
        frame_bound (T y (τ y)) D hleft hconj _
      _ < 4 * (ε / 4) :=
        mul_lt_mul_of_pos_left (hN m hm n hn y) (by norm_num)
      _ = ε := by ring

end KnotHolonomy.ProofExecution20261113.OriginalTheSameActualLiftVelocitiesActByTheDifferentiatedPhysicalFrameTransport
