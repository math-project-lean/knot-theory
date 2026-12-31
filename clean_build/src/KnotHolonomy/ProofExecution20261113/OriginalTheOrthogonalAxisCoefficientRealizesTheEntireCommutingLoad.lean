import KnotHolonomy.ProofExecution20261113.OriginalTheActualAdjointQuarterTurnFixesPreciselyTheHalfTurnKernel

noncomputable section

open MeasureTheory Filter
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 coordinateMatrix)
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace
open private k proj axis_data residual_commutes from KnotHolonomy.ProofExecution20261113.OriginalTheActualAdjointQuarterTurnFixesPreciselyTheHalfTurnKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 8000000

local notation "H" => HilbertSU2

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOrthogonalAxisCoefficientRealizesTheEntireCommutingLoad

universe u

private theorem matrix_inj {a b : H} (e : toMatrix a = toMatrix b) : a = b := by
  apply toActual.injective
  apply Subtype.val_injective
  exact e

/-- The real norm comes from the normalized negative trace. -/
private theorem unit_of_square (j : H) (hj : toMatrix j * toMatrix j = -1) :
    ‖j‖ = 1 := by
  have h := neg_trace_square_re j
  rw [hj] at h
  have ht : (Matrix.trace (-1 : Matrix2)).re = -2 := by
    norm_num [Matrix.trace, Fin.sum_univ_two]
  rw [ht] at h
  nlinarith [norm_nonneg j]

/-- Polarization in the actual trace-free matrices. The right side
uses the complex matrix action before taking the real coefficient. -/
private theorem polar_product (a b : H) :
    toMatrix a * toMatrix b + toMatrix b * toMatrix a =
      Matrix.trace (toMatrix a * toMatrix b) • (1 : Matrix2) := by
  apply Matrix.ext
  intro i l
  fin_cases i <;> fin_cases l <;>
    simp [toMatrix_apply, coordinateMatrix, Matrix.trace,
      Fin.sum_univ_two] <;> ring

private theorem real_trace_scalar (a b : H) :
    Matrix.trace (toMatrix a * toMatrix b) • (1 : Matrix2) =
      (-2 * ⟪a,b⟫_ℝ : ℝ) • (1 : Matrix2) := by
  rw [trace_product]
  apply Matrix.ext
  intro i l
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]

/-- Commutation turns the polarized trace into the whole product. -/
private theorem commuting_product (j b : H)
    (hc : toMatrix j * toMatrix b = toMatrix b * toMatrix j) :
    toMatrix j * toMatrix b = (-⟪j,b⟫_ℝ) • (1 : Matrix2) := by
  have h := polar_product j b
  rw [real_trace_scalar, ← hc] at h
  calc
    toMatrix j * toMatrix b =
        (1 / 2 : ℝ) • (toMatrix j * toMatrix b + toMatrix j * toMatrix b) := by
      (module)
    _ = (1 / 2 : ℝ) • ((-2 * ⟪j,b⟫_ℝ : ℝ) • (1 : Matrix2)) := by rw [h]
    _ = _ := by
      rw [smul_smul, show (1 / 2 : ℝ) * (-2 * ⟪j,b⟫_ℝ) = -⟪j,b⟫_ℝ by ring]

/-- Left multiplication by the negative generator inverts its action. -/
private theorem commuting_axis (j b : H)
    (hj : toMatrix j * toMatrix j = -1)
    (hc : toMatrix j * toMatrix b = toMatrix b * toMatrix j) :
    b = ⟪j,b⟫_ℝ • j := by
  apply matrix_inj
  calc
    toMatrix b = -(toMatrix j * (toMatrix j * toMatrix b)) := by
      rw [← mul_assoc, hj, neg_one_mul, neg_neg]
    _ = -(toMatrix j * ((-⟪j,b⟫_ℝ) • (1 : Matrix2))) := by
      rw [commuting_product j b hc]
    _ = toMatrix (⟪j,b⟫_ℝ • j) := by
      rw [Matrix.mul_smul, mul_one, neg_smul, neg_neg, map_smul]

private theorem adjoint_axis_zero (j : H)
    (hj : toMatrix j * toMatrix j = -1) :
    adjoint (toActual j) j = 0 := by
  have hz : k j j = 0 := by
    apply matrix_inj
    rw [(axis_data j hj j).1, sub_self, smul_zero, map_zero]
  calc
    adjoint (toActual j) j = (2 : ℝ) • k j j := by
      unfold k
      rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    _ = 0 := by rw [hz, smul_zero]

private theorem normal_orthogonal (j b : H)
    (hj : toMatrix j * toMatrix j = -1) :
    ⟪j,proj j b⟫_ℝ = 0 := by
  have hs := adjoint_inner_skew (toActual j) j (k j b)
  rw [adjoint_axis_zero j hj, inner_zero_left] at hs
  have he : ⟪j,adjoint (toActual j) (k j b)⟫_ℝ = 0 := by
    linarith
  change ⟪j,-((1 / 2 : ℝ) • adjoint (toActual j) (k j b))⟫_ℝ = 0
  rw [inner_neg_right, real_inner_smul_right, he, mul_zero, neg_zero]

private theorem axis_split (j : H) (hj : toMatrix j * toMatrix j = -1) (b : H) :
    b - proj j b = ⟪j,b⟫_ℝ • j ∧ ⟪j,proj j b⟫_ℝ = 0 := by
  have ho := normal_orthogonal j b hj
  have h := commuting_axis j (b - proj j b) hj (residual_commutes j hj b)
  rw [inner_sub_right, ho, sub_zero] at h
  exact ⟨h, ho⟩

section Physical

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Only the pairing with the axis must be preserved. -/
private theorem physical_unit (I : W ≃ₗ[ℝ] H) (j : W)
    (hs : toMatrix (I j) * toMatrix (I j) = -1)
    (hi : ∀ b, ⟪I j,I b⟫_ℝ = ⟪j,b⟫_ℝ) :
    ‖j‖ = 1 := by
  have h := hi j
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    unit_of_square _ hs] at h
  nlinarith [norm_nonneg j]

private def scalar_form (j : W) (F : V [⋀^Fin 2]→L[ℝ] W) (r : ℝ) :
    V [⋀^Fin 2]→L[ℝ] ℝ :=
  r • (innerSL ℝ j).compContinuousAlternatingMap F

private theorem scalar_eval (j : W) (F : V [⋀^Fin 2]→L[ℝ] W) (r : ℝ)
    (v : Fin 2 → V) :
    scalar_form j F r v = r * ⟪j,F v⟫_ℝ := by
  rfl

private theorem scalar_bound (j : W) (hj : ‖j‖ = 1)
    (F : V [⋀^Fin 2]→L[ℝ] W) (r : ℝ) (v : Fin 2 → V) :
    ‖scalar_form j F (-r) v‖ ≤ |r| * ‖F v‖ := by
  rw [scalar_eval, Real.norm_eq_abs, abs_mul, abs_neg]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg r)
  simpa only [hj, one_mul] using abs_real_inner_le_norm j (F v)

private theorem scalar_realizes (I : W ≃ₗ[ℝ] H) (j : W)
    (hs : toMatrix (I j) * toMatrix (I j) = -1)
    (hi : ∀ b, ⟪I j,I b⟫_ℝ = ⟪j,b⟫_ℝ)
    (F : V [⋀^Fin 2]→L[ℝ] W) (r : ℝ) (v : Fin 2 → V) :
    scalar_form j F r v • I j = r • (I (F v) - proj (I j) (I (F v))) := by
  rw [(axis_split _ hs (I (F v))).1, hi, smul_smul, scalar_eval]

/-- The two-slot equality alone forces the scalar form, even without
assuming a formula for its values on general tuples. -/
private theorem scalar_forced (I : W ≃ₗ[ℝ] H) (j : W)
    (hs : toMatrix (I j) * toMatrix (I j) = -1)
    (hi : ∀ b, ⟪I j,I b⟫_ℝ = ⟪j,b⟫_ℝ)
    (F : V [⋀^Fin 2]→L[ℝ] W) (r : ℝ)
    (δ : V [⋀^Fin 2]→L[ℝ] ℝ)
    (hd : ∀ x w, δ ![x,w] • I j =
      r • (I (F ![x,w]) - proj (I j) (I (F ![x,w])))) :
    δ = scalar_form j F r := by
  apply ContinuousAlternatingMap.ext
  intro v
  have he : (![v 0,v 1] : Fin 2 → V) = v := by
    funext i
    fin_cases i <;> rfl
  have ht := hd (v 0) (v 1)
  rw [he, ← scalar_realizes I j hs hi F r v] at ht
  have h := congrArg (fun b : H => ⟪I j,b⟫_ℝ) ht
  simpa only [real_inner_smul_right, real_inner_self_eq_norm_sq,
    unit_of_square _ hs, one_pow, mul_one] using h

end Physical

theorem the_orthogonal_axis_coefficient_realizes_the_entire_commuting_load :
    (∀ j : H, toMatrix j * toMatrix j = -1 →
      let C := fun (a b : H) => adjoint (toActual a) b
      let K := fun b : H => (1 / 2 : ℝ) • C j b
      let Q := fun b : H => -K (K b)
      ‖j‖ = 1 ∧ ∀ b : H, b - Q b = ⟪j,b⟫_ℝ • j ∧ ⟪j,Q b⟫_ℝ = 0) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      (I : W ≃ₗ[ℝ] H) (j : W) (F : V [⋀^Fin 2]→L[ℝ] W) (φ η ξ : ℝ),
      toMatrix (I j) * toMatrix (I j) = -1 →
      (∀ b, ⟪I j,I b⟫_ℝ = ⟪j,b⟫_ℝ) →
      let C := fun (a b : H) => adjoint (toActual a) b
      let K := fun b : H => (1 / 2 : ℝ) • C (I j) b
      let Q := fun b : H => -K (K b)
      ∃! γ : V [⋀^Fin 2]→L[ℝ] ℝ,
        (∀ x w, γ ![x,w] • I j =
          -(φ * (η ^ 2 * ξ)) • (I (F ![x,w]) - Q (I (F ![x,w])))) ∧
        (∀ v, γ v = -(φ * (η ^ 2 * ξ)) * ⟪j,F v⟫_ℝ) ∧
        (η = 0 → γ = 0) ∧
        ∀ v, ‖γ v‖ ≤ |φ * (η ^ 2 * ξ)| * ‖F v‖) := by
  constructor
  · intro j hj C K Q
    exact ⟨unit_of_square j hj, axis_split j hj⟩
  · intro V _ _ W _ _ I j F φ η ξ hs hi C K Q
    refine ⟨scalar_form j F (-(φ * (η ^ 2 * ξ))), ?_, ?_⟩
    · refine ⟨fun x w => scalar_realizes I j hs hi F _ ![x,w],
        scalar_eval j F _, ?_, scalar_bound j (physical_unit I j hs hi) F _⟩
      intro hη
      simp [scalar_form, hη]
    · intro δ hd
      exact scalar_forced I j hs hi F _ δ hd.1

private theorem checkedExpected :
  (∀ j : H, toMatrix j * toMatrix j = -1 →
      let C := fun (a b : H) => adjoint (toActual a) b
      let K := fun b : H => (1 / 2 : ℝ) • C j b
      let Q := fun b : H => -K (K b)
      ‖j‖ = 1 ∧ ∀ b : H, b - Q b = ⟪j,b⟫_ℝ • j ∧ ⟪j,Q b⟫_ℝ = 0) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      (I : W ≃ₗ[ℝ] H) (j : W) (F : V [⋀^Fin 2]→L[ℝ] W) (φ η ξ : ℝ),
      toMatrix (I j) * toMatrix (I j) = -1 →
      (∀ b, ⟪I j,I b⟫_ℝ = ⟪j,b⟫_ℝ) →
      let C := fun (a b : H) => adjoint (toActual a) b
      let K := fun b : H => (1 / 2 : ℝ) • C (I j) b
      let Q := fun b : H => -K (K b)
      ∃! γ : V [⋀^Fin 2]→L[ℝ] ℝ,
        (∀ x w, γ ![x,w] • I j =
          -(φ * (η ^ 2 * ξ)) • (I (F ![x,w]) - Q (I (F ![x,w])))) ∧
        (∀ v, γ v = -(φ * (η ^ 2 * ξ)) * ⟪j,F v⟫_ℝ) ∧
        (η = 0 → γ = 0) ∧
        ∀ v, ‖γ v‖ ≤ |φ * (η ^ 2 * ξ)| * ‖F v‖) := the_orthogonal_axis_coefficient_realizes_the_entire_commuting_load.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOrthogonalAxisCoefficientRealizesTheEntireCommutingLoad
