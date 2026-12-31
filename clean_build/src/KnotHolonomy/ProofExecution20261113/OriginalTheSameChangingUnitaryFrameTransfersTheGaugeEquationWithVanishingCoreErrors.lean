import KnotHolonomy.Dots.Development.HolonomyPerturbation.GaugeTransport
import KnotHolonomy.Dots.Development.HolonomyPerturbation.FirstVariation
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option maxRecDepth 30000
set_option maxHeartbeats 53000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameChangingUnitaryFrameTransfersTheGaugeEquationWithVanishingCoreErrors

universe u

/-- The identity is tested on the right by the changing frame. In this
form the two occurrences of its derivative cancel separately. -/
private theorem recover_derivative
    (U V H D dD Q A B L : Matrix2)
    (hu : star U * U = 1)
    (hd : D * star D = 1)
    (hd' : star D * D = 1)
    (hframe : U * D = D * Q)
    (hprod : V * D + U * dD = dD * Q + D * (Q * A - B * Q))
    (hH : H = L - (D * A - dD) * star D) :
    V = U * L - ((D * B - dD) * star D + U * H * star U) * U := by
  let A' := (D * A - dD) * star D
  let B' := (D * B - dD) * star D
  have hA : A' * D = D * A - dD := by
    unfold A'
    rw [mul_assoc, hd', mul_one]
  have hB : B' * D = D * B - dD := by
    unfold B'
    rw [mul_assoc, hd', mul_one]
  have hleft : U * A' * D = D * Q * A - U * dD := by
    rw [mul_assoc, hA, mul_sub, ← mul_assoc, hframe]
  have hright : B' * U * D = D * B * Q - dD * Q := by
    rw [mul_assoc, hframe, ← mul_assoc, hB, sub_mul]
  have htest : V * D = (U * A' - B' * U) * D := by
    apply add_right_cancel (b := U * dD)
    rw [hprod, sub_mul, hleft, hright, mul_sub, ← mul_assoc (D) Q A, ← mul_assoc (D) B Q]
    abel
  have hraw : V = U * A' - B' * U := by
    have hc := congrArg (fun X : Matrix2 => X * star D) htest
    simpa only [mul_assoc, hd, mul_one] using hc
  have hcorrection : (U * H * star U) * U = U * H := by
    rw [mul_assoc, hu, mul_one]
  change V = U * L - (B' + U * H * star U) * U
  rw [hraw, add_mul, hcorrection, hH]
  change U * A' - B' * U = U * L - (B' * U + U * (L - A'))
  rw [mul_sub]
  abel

/-- Both paths agree near the evaluation point within the interval.
Only the existence of a derivative of the conjugated path is needed
before differentiating the product with the frame. -/
private theorem transport_at_one_time
    (g : ℝ → SU2) (D Q : ℝ → Matrix2) (dD A B L : Matrix2)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hD : HasDerivWithinAt D dD (Icc (0 : ℝ) 1) t)
    (hunit : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t,
      D s * star (D s) = 1 ∧ star (D s) * D s = 1)
    (hg : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t,
      (g s : Matrix2) = D s * Q s * star (D s))
    (hQ : HasDerivWithinAt Q (Q t * A - B * Q t) (Icc (0 : ℝ) 1) t) :
    let U := (g t : Matrix2)
    let H := L - (D t * A - dD) * star (D t)
    HasDerivWithinAt (fun s => (g s : Matrix2))
      (U * L - ((D t * B - dD) * star (D t) + U * H * star U) * U)
      (Icc (0 : ℝ) 1) t := by
  intro U H
  let S := Icc (0 : ℝ) 1
  let G := fun s => (g s : Matrix2)
  have hstar : HasDerivWithinAt (fun s => star (D s)) (star dD) S t :=
    matrix_hasDerivWithinAt_conjTranspose hD
  have hDQ := matrix_hasDerivWithinAt_mul hD hQ
  obtain ⟨V, hV⟩ : ∃ V : Matrix2, HasDerivWithinAt G V S t := by
    refine ⟨_, (matrix_hasDerivWithinAt_mul hDQ hstar).congr_of_eventuallyEq_of_mem ?_ ht⟩
    exact hg
  have heq : (fun s => G s * D s) =ᶠ[𝓝[S] t] (fun s => D s * Q s) := by
    filter_upwards [hunit, hg] with s hs he
    change (g s : Matrix2) * D s = D s * Q s
    rw [he, mul_assoc, hs.2, mul_one]
  have hGD := matrix_hasDerivWithinAt_mul hV hD
  have hGD' := hDQ.congr_of_eventuallyEq_of_mem heq ht
  have huniq : UniqueDiffWithinAt ℝ S t :=
    uniqueDiffOn_Icc zero_lt_one t ht
  have hprod : V * D t + U * dD = dD * Q t + D t * (Q t * A - B * Q t) :=
    (hGD.derivWithin huniq).symm.trans (hGD'.derivWithin huniq)
  have hpoint : D t * star (D t) = 1 ∧ star (D t) * D t = 1 :=
    hunit.self_of_nhdsWithin ht
  have hframe : U * D t = D t * Q t := heq.eq_of_nhdsWithin ht
  have hu : star U * U = 1 := (g t).property.1.1
  exact hV.congr_deriv (recover_derivative U V H (D t) dD (Q t) A B L
    hu hpoint.1 hpoint.2 hframe hprod rfl)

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

/-- The estimate applies to the full unitary group and has no dependence
on the time derivative of the frame. -/
private theorem conjugation_bound
    (U X : Matrix2) (hU : U * star U = 1) :
    ‖U * X * star U‖ ≤ 4 * ‖X‖ := by
  obtain ⟨hleft, hright⟩ := bounds_on_both_sides U hU
  have hfirst : ‖U * X‖ ≤ 2 * ‖X‖ := by
    calc
      ‖U * X‖ ≤ 2 * ‖U‖ * ‖X‖ := two_by_two_product_bound U X
      _ ≤ 2 * 1 * ‖X‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hleft (by norm_num)) (norm_nonneg X)
      _ = 2 * ‖X‖ := by ring
  calc
    ‖U * X * star U‖ ≤ 2 * ‖U * X‖ * ‖star U‖ :=
      two_by_two_product_bound _ _
    _ ≤ 2 * (2 * ‖X‖) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hfirst (by norm_num))
        hright (norm_nonneg _) (by positivity)
    _ = 4 * ‖X‖ := by ring

theorem one_uniformly_cauchy_family_of_corrected_coefficients_transfers_the_actual_intertwining_equations :
  ∀ (Y : Type u) (τ : Y → ℝ)
    (g : ℕ → Y → ℝ → SU2) (D : Y → ℝ → Matrix2) (dD : Y → Matrix2)
    (Q : ℕ → Y → ℝ → Matrix2) (A B L : ℕ → Y → Matrix2),
    let I₀ := Icc (0 : ℝ) 1
    (∀ y, τ y ∈ I₀) →
    (∀ y, HasDerivWithinAt (D y) (dD y) I₀ (τ y)) →
    (∀ y, ∀ᶠ s in 𝓝[I₀] (τ y),
      D y s * star (D y s) = 1 ∧ star (D y s) * D y s = 1) →
    (∀ n y, ∀ᶠ s in 𝓝[I₀] (τ y),
      (g n y s : Matrix2) = D y s * Q n y s * star (D y s)) →
    (∀ n y, HasDerivWithinAt (Q n y)
      (Q n y (τ y) * A n y - B n y * Q n y (τ y)) I₀ (τ y)) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y,
      ‖B m y - B n y‖ < ε) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ y,
      ‖L n y - (D y (τ y) * A n y - dD y) * star (D y (τ y))‖ < ε) →
    ∃ C : ℕ → Y → Matrix2,
      (∀ n y, HasDerivWithinAt (fun s => (g n y s : Matrix2))
        ((g n y (τ y) : Matrix2) * L n y - C n y * (g n y (τ y) : Matrix2)) I₀ (τ y)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y,
        ‖C m y - C n y‖ < ε) := by
  intro Y τ g D dD Q A B L I₀ hτ hD hu hg hQ hB hL
  let F := fun y => D y (τ y)
  let U := fun n y => (g n y (τ y) : Matrix2)
  let E := fun n y => L n y - (F y * A n y - dD y) * star (F y)
  let R := fun n y => U n y * E n y * star (U n y)
  let T := fun n y => (F y * B n y - dD y) * star (F y)
  let C := fun n y => T n y + R n y
  refine ⟨C, ?_, ?_⟩
  · intro n y
    exact transport_at_one_time (g n y) (D y) (Q n y) (dD y)
      (A n y) (B n y) (L n y) (τ y) (hτ y) (hD y) (hu y) (hg n y) (hQ n y)
  · have hR (n : ℕ) (y : Y) : ‖R n y‖ ≤ 4 * ‖E n y‖ := by
      have hU : U n y * star (U n y) = 1 := (g n y (τ y)).property.1.2
      exact conjugation_bound (U n y) (E n y) hU
    have hT (m n : ℕ) (y : Y) :
        ‖T m y - T n y‖ ≤ 4 * ‖B m y - B n y‖ := by
      have hF : F y * star (F y) = 1 :=
        ((hu y).self_of_nhdsWithin (hτ y)).1
      have hdiff : T m y - T n y = F y * (B m y - B n y) * star (F y) := by
        unfold T
        rw [← sub_mul, sub_sub_sub_cancel_right, mul_sub]
      rw [hdiff]
      exact conjugation_bound (F y) _ hF
    intro ε hε
    have hsmall : 0 < ε / 12 := by positivity
    obtain ⟨N₁, hN₁⟩ := hB (ε / 12) hsmall
    obtain ⟨N₂, hN₂⟩ := hL (ε / 12) hsmall
    refine ⟨max N₁ N₂, ?_⟩
    intro m hm n hn y
    have hbase : ‖B m y - B n y‖ < ε / 12 :=
      hN₁ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn) y
    have hm' : ‖E m y‖ < ε / 12 :=
      hN₂ m ((le_max_right _ _).trans hm) y
    have hn' : ‖E n y‖ < ε / 12 :=
      hN₂ n ((le_max_right _ _).trans hn) y
    have hsplit : C m y - C n y = T m y - T n y + (R m y - R n y) := by
      unfold C
      abel
    calc
      ‖C m y - C n y‖ ≤ ‖T m y - T n y‖ + ‖R m y - R n y‖ := by
        rw [hsplit]
        exact norm_add_le _ _
      _ ≤ 4 * ‖B m y - B n y‖ + (‖R m y‖ + ‖R n y‖) :=
        add_le_add (hT m n y) (norm_sub_le _ _)
      _ ≤ 4 * ‖B m y - B n y‖ + (4 * ‖E m y‖ + 4 * ‖E n y‖) :=
        add_le_add le_rfl (add_le_add (hR m y) (hR n y))
      _ < ε := by linarith only [hbase, hm', hn']

end KnotHolonomy.ProofExecution20261113.OriginalTheSameChangingUnitaryFrameTransfersTheGaugeEquationWithVanishingCoreErrors
