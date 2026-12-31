import KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointFramesSupplyTheActualMatrixTransportAndItsDerivative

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
open OriginalSmoothAdjointFramesSupplyTheActualMatrixTransportAndItsDerivative
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
private abbrev frameTransportNormedGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] frameTransportNormedGroup

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualAdjointReadingsDetermineTheFullDifferentiatedMatrixOperatorAlongTheCurve

/-- Evaluate the product rule on a section with the prescribed value.
Both the value and the derivative of the second reading come from the
same local equality, even if the two readings are unrelated elsewhere. -/
private theorem differentiate_readings
    (F : E4 → V →L[ℝ] V)
    (A B : E4 → V)
    (x v : E4) (a : V)
    (ha : A x = a)
    (hF : DifferentiableAt ℝ F x)
    (hA : DifferentiableAt ℝ A x)
    (hB : DifferentiableAt ℝ B x)
    (hnear : ∀ᶠ y in 𝓝 x, B y = F y (A y)) :
    B x = F x a ∧
    fderiv ℝ B x v = F x (fderiv ℝ A x v) + (fderiv ℝ F x v) a := by
  have heq : B =ᶠ[𝓝 x] (fun y => F y (A y)) := hnear
  have hvalue : B x = F x (A x) := heq.eq_of_nhds
  have hprod := hF.hasFDerivAt.clm_apply hA.hasFDerivAt
  have hsecond : HasFDerivAt B
      ((F x).comp (fderiv ℝ A x) + (fderiv ℝ F x).flip (A x)) x :=
    hprod.congr_of_eventuallyEq heq
  have hmaps := hB.hasFDerivAt.unique hsecond
  have hv := congrArg (fun L : E4 →L[ℝ] V => L v) hmaps
  constructor
  · exact hvalue.trans (congrArg (F x) ha)
  · simpa only [_root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ha] using hv

/-- Conjugation transports the source bracket. Reversing the order of
the bracket then puts the transported section in its first argument. -/
private theorem bracket_change
    (τ : V ≃ₗᵢ[ℝ] V)
    (D : Matrix2)
    (hleft : star D * D = 1)
    (hread : ∀ a : V, matrixRead (τ a) = D * matrixRead a * star D)
    (r₀ r₁ a : V) :
    τ (bracket r₀ a) - bracket r₁ (τ a) =
      bracket (τ a) (r₁ - τ r₀) := by
  obtain ⟨hinj, hsub, _, hbr, _⟩ :=
    the_original_adjoint_rows_read_the_same_unitary_matrix
  have cancel (M : Matrix2) : star D * (D * M) = M := by
    rw [← mul_assoc, hleft, one_mul]
  have hcov : τ (bracket r₀ a) = bracket (τ r₀) (τ a) := by
    apply hinj
    simp only [hbr, hread, mul_sub, sub_mul, mul_assoc]
    simp only [cancel]
  rw [hcov]
  apply hinj
  rw [hsub, hbr, hbr, hbr, hsub, mul_sub, sub_mul]
  abel

/-- Section derivatives cancel before we extend the frame to matrices.
In particular the witnesses for distinct values need no compatibility. -/
private theorem frame_derivative_on_values
    (σ : E4 → V ≃ₗᵢ[ℝ] V)
    (x v : E4) (r₀ r₁ : V)
    (D : Matrix2)
    (hleft : star D * D = 1)
    (hread : ∀ a : V, matrixRead (σ x a) = D * matrixRead a * star D)
    (hsections : ∀ a : V, ∃ A B : E4 → V, A x = a ∧
      DifferentiableAt ℝ A x ∧ DifferentiableAt ℝ B x ∧
      (∀ᶠ y in 𝓝 x, B y = σ y (A y)) ∧
      fderiv ℝ B x v + bracket r₁ (B x) =
        σ x (fderiv ℝ A x v + bracket r₀ (A x))) :
    let F := fun y => (σ y).toContinuousLinearEquiv.toContinuousLinearMap
    DifferentiableAt ℝ F x →
    ∀ a : V, (fderiv ℝ F x v) a = bracket (σ x a) (r₁ - σ x r₀) := by
  intro F hF a
  obtain ⟨A, B, ha, hA, hB, hnear, href⟩ := hsections a
  obtain ⟨hb, hprod⟩ :=
    differentiate_readings F A B x v a ha hF hA hB hnear
  change B x = σ x a at hb
  change fderiv ℝ B x v =
    σ x (fderiv ℝ A x v) + (fderiv ℝ F x v) a at hprod
  have hbalance :
      σ x (fderiv ℝ A x v) +
        ((fderiv ℝ F x v) a + bracket r₁ (σ x a)) =
      σ x (fderiv ℝ A x v) + σ x (bracket r₀ a) := by
    calc
      _ = fderiv ℝ B x v + bracket r₁ (B x) := by
        rw [hprod, hb, add_assoc]
      _ = σ x (fderiv ℝ A x v + bracket r₀ (A x)) := href
      _ = _ := by rw [ha, map_add]
  have hremove :
      (fderiv ℝ F x v) a + bracket r₁ (σ x a) =
        σ x (bracket r₀ a) := add_left_cancel hbalance
  calc
    _ = σ x (bracket r₀ a) - bracket r₁ (σ x a) :=
      eq_sub_iff_add_eq.mpr hremove
    _ = _ := bracket_change (σ x) D hleft hread r₀ r₁ a

/-- The action on the scalar part uses only the right inverse.
The complex scalar on the last summand is moved through multiplication
in the matrix algebra, without assuming that P is complex linear. -/
private theorem conjugation_on_full_space
    (τ : V ≃ₗᵢ[ℝ] V)
    (P : Matrix2 →L[ℝ] Matrix2)
    (D : Matrix2)
    (hright : D * star D = 1)
    (hread : ∀ a : V, matrixRead (τ a) = D * matrixRead a * star D) :
    let pack := fun (c : ℂ) (a b : V) =>
      c • (1 : Matrix2) + matrixRead a + Complex.I • matrixRead b
    (∀ M : Matrix2, ∃ (c : ℂ) (a b : V), M = pack c a b) →
    (∀ (c : ℂ) (a b : V), P (pack c a b) = pack c (τ a) (τ b)) →
    ∀ M, P M = D * M * star D := by
  intro pack hspan hpack M
  obtain ⟨c, a, b, hm⟩ := hspan M
  have hscalar :
      D * (c • (1 : Matrix2)) * star D = c • (1 : Matrix2) := by
    rw [Matrix.mul_smul, mul_one, Matrix.smul_mul, hright]
  have himaginary :
      D * (Complex.I • matrixRead b) * star D =
        Complex.I • matrixRead (τ b) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hread]
  have hparts :
      D * pack c a b * star D =
        D * (c • (1 : Matrix2)) * star D +
          D * matrixRead a * star D +
          D * (Complex.I • matrixRead b) * star D := by
    simp only [pack, mul_add, add_mul]
  calc
    P M = P (pack c a b) := by rw [hm]
    _ = pack c (τ a) (τ b) := hpack c a b
    _ = D * pack c a b * star D := by
      rw [hparts, hscalar, himaginary, ← hread a]
    _ = D * M * star D := by rw [hm]

/-- Pull back the smooth operator and the local existence of implementers
separately. The derivative is taken only on the operator. -/
private theorem restrict_operator
    (W : Set E4)
    (P : E4 → Matrix2 →L[ℝ] Matrix2)
    (z : ℝ → E4) (t : ℝ) (v : E4)
    (hW : IsOpen W) (hx : z t ∈ W)
    (hP : ContDiffOn ℝ ∞ P W)
    (hz : HasDerivAt z v t)
    (hlocal : ∀ y ∈ W, ∃ D : Matrix2,
      D * star D = 1 ∧ star D * D = 1 ∧
      ∀ M, P y M = D * M * star D) :
    HasDerivAt (P ∘ z) (fderiv ℝ P (z t) v) t ∧
    (∀ᶠ s in 𝓝 t, ∃ D : Matrix2,
      D * star D = 1 ∧ star D * D = 1 ∧
      ∀ M, P (z s) M = D * M * star D) := by
  have hnhds : W ∈ 𝓝 (z t) := hW.mem_nhds hx
  have hdiff : DifferentiableAt ℝ P (z t) :=
    (hP.differentiableOn (by simp) (z t) hx).differentiableAt hnhds
  have hcurve : HasDerivAt (P ∘ z) (fderiv ℝ P (z t) v) t :=
    hdiff.hasFDerivAt.comp_hasDerivAt t hz
  have hinside : ∀ᶠ s in 𝓝 t, z s ∈ W :=
    hz.continuousAt.preimage_mem_nhds hnhds
  refine ⟨hcurve, ?_⟩
  filter_upwards [hinside] with s hs
  exact hlocal (z s) hs

theorem the_same_reference_derivative_on_all_section_values_supplies_the_shift_in_every_moving_matrix_reading :
  ∀ (W : Set E4) (σ : E4 → V ≃ₗᵢ[ℝ] V)
    (z : ℝ → E4) (t : ℝ) (v : E4) (r₀ r₁ : V),
    let x := z t
    let F := fun y => (σ y).toContinuousLinearEquiv.toContinuousLinearMap
    let R := r₁ - σ x r₀
    IsOpen W → x ∈ W → ContDiffOn ℝ ∞ F W → HasDerivAt z v t →
    (∀ y ∈ W, ∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧
      ∀ a : V, matrixRead (σ y a) = D * matrixRead a * star D) →
    (∀ a : V, ∃ A B : E4 → V, A x = a ∧
      DifferentiableAt ℝ A x ∧ DifferentiableAt ℝ B x ∧
      (∀ᶠ y in 𝓝 x, B y = σ y (A y)) ∧
      fderiv ℝ B x v + bracket r₁ (B x) = σ x (fderiv ℝ A x v + bracket r₀ (A x))) →
    ∃ (T : ℝ → Matrix2 →L[ℝ] Matrix2) (dT : Matrix2 →L[ℝ] Matrix2),
      HasDerivAt T dT t ∧
      (∀ M, dT M = T t M * matrixRead R - matrixRead R * T t M) ∧
      (∀ s, ∀ a : V, T s (matrixRead a) = matrixRead (σ (z s) a)) ∧
      (∀ᶠ s in 𝓝 t, ∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧
        ∀ M, T s M = D * M * star D) ∧
      ∀ (s : ℝ) (D : Matrix2), D * star D = 1 →
        (∀ a : V, matrixRead (σ (z s) a) = D * matrixRead a * star D) →
        ∀ M, T s M = D * M * star D := by
  intro W σ z t v r₀ r₁ x F R hW hx hF hz hunit hsections
  have hFx : DifferentiableAt ℝ F x :=
    (hF.differentiableOn (by simp) x hx).differentiableAt (hW.mem_nhds hx)
  have hshift : ∀ a : V, (fderiv ℝ F x v) a = bracket (σ x a) R := by
    obtain ⟨D, _, hleft, hread⟩ := hunit x hx
    exact frame_derivative_on_values σ x v r₀ r₁ D hleft hread hsections hFx

  obtain ⟨hspan, P, hP, hvalues, hpack, hd⟩ :=
    a_smooth_adjoint_frame_extends_to_all_complex_matrices_with_the_same_differentiated_commutator
      W σ hW hF
  have hmatrix : ∀ M : Matrix2,
      (fderiv ℝ P x v) M = P x M * matrixRead R - matrixRead R * P x M :=
    hd x hx v R hshift

  -- This implication holds even away from W whenever a witness is supplied.
  have hfull (y : E4) (D : Matrix2)
      (hright : D * star D = 1)
      (hread : ∀ a : V, matrixRead (σ y a) = D * matrixRead a * star D) :
      ∀ M, P y M = D * M * star D :=
    conjugation_on_full_space (σ y) (P y) D hright hread hspan (hpack y)

  have hlocal : ∀ y ∈ W, ∃ D : Matrix2,
      D * star D = 1 ∧ star D * D = 1 ∧
      ∀ M, P y M = D * M * star D := by
    intro y hy
    obtain ⟨D, hright, hleft, hread⟩ := hunit y hy
    exact ⟨D, hright, hleft, hfull y D hright hread⟩

  obtain ⟨hcurve, hnear⟩ :=
    restrict_operator W P z t v hW hx hP hz hlocal
  refine ⟨P ∘ z, fderiv ℝ P x v, hcurve, hmatrix, ?_, hnear, ?_⟩
  · intro s a
    exact hvalues (z s) a
  · intro s D hright hread
    exact hfull (z s) D hright hread

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualAdjointReadingsDetermineTheFullDifferentiatedMatrixOperatorAlongTheCurve
