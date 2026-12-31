import KnotHolonomy.ProofExecution20261113.OriginalWeakEllipticEquationHasItsHessianOnTheSameQuarterBall

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalHomogeneousNeumannHasItsActualInteriorBallHessian

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  let t ← IO.monoMsNow
  let err ← IO.getStderr
  err.putStrLn s!"B976_BOUNDARY {label} {t}"
  err.flush

run_cmd recordBoundary "SOURCE_BEGIN"

private abbrev E := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev m : Measure E := volume
private abbrev B : Set E := Metric.ball (0 : E) 1
private abbrev rvol (Ω : Set E) := m.restrict Ω
private abbrev μ := rvol B
private abbrev LpB := Lp ℝ 2 μ
private abbrev T := PiLp 2 (fun _ : Fin 5 => LpB)
private abbrev d (φ : E → ℝ) (j : Fin 4) (x : E) := fderiv ℝ φ x (b j)
private abbrev value (v : T) : E → ℝ := (v 0 : LpB)
private abbrev gradient (v : T) (j : Fin 4) : E → ℝ := (v j.succ : LpB)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private def WeakOn (Ω : Set E) (u : E → ℝ) (g : Fin 4 → E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ j : Fin 4, (∫ x, g j x * φ x ∂(rvol Ω)) = -(∫ x, u x * d φ j x ∂(rvol Ω))

private theorem zero_outside {f : E → ℝ} {Ω : Set E} (hs : tsupport f ⊆ Ω)
    {x : E} (hx : x ∉ Ω) : f x = 0 := by
  by_contra h
  exact hx (hs (subset_closure h))

private theorem restrict_same_integral {Q Ω : Set E} (hQ : Q ⊆ Ω) {f : E → ℝ}
    (hf : ∀ x ∉ Q, f x = 0) : (∫ x, f x ∂(rvol Q)) = ∫ x, f x ∂(rvol Ω) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero hf).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hf x (fun h => hx (hQ h)))).symm

private theorem restrict_mul_test_integral {Q Ω : Set E} (hQ : Q ⊆ Ω)
    (f : E → ℝ) {φ : E → ℝ} (hφ : tsupport φ ⊆ Q) :
    (∫ x, f x * φ x ∂(rvol Q)) = ∫ x, f x * φ x ∂(rvol Ω) := by
  apply restrict_same_integral hQ
  intro x hx
  rw [zero_outside hφ hx, mul_zero]

private theorem weak_restrict {Q Ω : Set E} (hQ : Q ⊆ Ω) {u : E → ℝ} {g : Fin 4 → E → ℝ}
    (hWeak : WeakOn Ω u g) : WeakOn Q u g := by
  intro φ hφ hc hs j
  have hd : tsupport (d φ j) ⊆ Q := (tsupport_fderiv_apply_subset ℝ (b j)).trans hs
  rw [restrict_mul_test_integral hQ (g j) hs, restrict_mul_test_integral hQ u hd]
  exact hWeak φ hφ hc (hs.trans hQ) j

private theorem derivative_memLp {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (j : Fin 4) : MemLp (d φ j) 2 m := by
  have hd : Continuous (d φ j) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact hd.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ (b j))

private theorem compact_test_jet (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hComp : HasCompactSupport φ)
    (hSupp : tsupport φ ⊆ B) :
    ∃ v : T, WeakOn B (value v) (gradient v) ∧ value v =ᵐ[μ] φ ∧
      ∀ i : Fin 4, gradient v i =ᵐ[μ] d φ i := by
  have hGlobal : MemLp φ 2 m := hφ.continuous.memLp_of_hasCompactSupport hComp
  have hDGlobal (j : Fin 4) : MemLp (d φ j) 2 m := derivative_memLp hφ hComp j
  have hf := hGlobal.restrict B
  have hg (i : Fin 4) := (hDGlobal i).restrict B
  let v : T := WithLp.toLp 2 (Fin.cases (hf.toLp φ) (fun j => (hg j).toLp (d φ j)))
  have hv : value v =ᵐ[μ] φ := hf.coeFn_toLp
  have hd (j : Fin 4) : gradient v j =ᵐ[μ] d φ j := (hg j).coeFn_toLp
  refine ⟨v, ?_, hv, hd⟩
  intro ψ hψ hψC _ j
  have hψGlobal : MemLp ψ 2 m := hψ.continuous.memLp_of_hasCompactSupport hψC
  have hψD : MemLp (d ψ j) 2 m := derivative_memLp hψ hψC j
  have hLeftRep : (∫ x, gradient v j x * ψ x ∂μ) = ∫ x, d φ j x * ψ x ∂μ :=
    integral_congr_ae ((hd j).mul (Filter.EventuallyEq.rfl : ψ =ᵐ[μ] ψ))
  have hRightRep : (∫ x, value v x * d ψ j x ∂μ) = ∫ x, φ x * d ψ j x ∂μ :=
    integral_congr_ae (hv.mul (Filter.EventuallyEq.rfl : d ψ j =ᵐ[μ] d ψ j))
  have hsD : tsupport (d φ j) ⊆ B := (tsupport_fderiv_apply_subset ℝ (b j)).trans hSupp
  have hLeft : (∫ x, d φ j x * ψ x ∂μ) = ∫ x, d φ j x * ψ x ∂m := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    change d φ j x * ψ x = 0
    rw [zero_outside hsD hx, zero_mul]
  have hRight : (∫ x, φ x * d ψ j x ∂μ) = ∫ x, φ x * d ψ j x ∂m := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    change φ x * d ψ j x = 0
    rw [zero_outside hSupp hx, zero_mul]
  have hIBP : (∫ x, φ x * d ψ j x ∂m) = -(∫ x, d φ j x * ψ x ∂m) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hDGlobal j).integrable_mul hψGlobal) (hGlobal.integrable_mul hψD)
      (hGlobal.integrable_mul hψGlobal)
      (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hψ.differentiable (by simp) x)
  rw [hLeftRep, hRightRep, hLeft, hRight, hIBP, neg_neg]

run_cmd recordBoundary "ACTUAL_COMPACT_SMOOTH_NEUMANN_TEST_JET_END"


private abbrev I : Matrix (Fin 4) (Fin 4) ℝ := 1

private theorem identity_bound (i j : Fin 4) : |I i j| ≤ 1 := by
  by_cases h : i = j <;> simp [h]

private theorem identity_coercivity (ξ : Fin 4 → ℝ) :
    (1 : ℝ) * (∑ i : Fin 4, (ξ i) ^ 2) ≤ ∑ i : Fin 4, ∑ j : Fin 4, ξ i * I i j * ξ j := by
  rw [one_mul]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  symm
  rw [Finset.sum_eq_single i]
  · rw [show I i i = 1 from Matrix.one_apply_eq i, mul_one, pow_two]
  · intro j _ hj
    rw [show I i j = 0 from Matrix.one_apply_ne hj.symm, mul_zero, zero_mul]
  · simp

private theorem identity_energy (g : Fin 4 → E → ℝ) (φ : E → ℝ) (η : Measure E) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, I i j * g j x * d φ i x ∂η) =
      ∑ i : Fin 4, ∫ x, g i x * d φ i x ∂η := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.one_apply_eq, one_mul]
  · intro j _ hj
    simp only [Matrix.one_apply_ne hj.symm, zero_mul, integral_zero]
  · simp

private theorem interior_equation {Q : Set E} (hQ : Q ⊆ B) (u : T) (f : LpB)
    (hVariational : ∀ v : T, WeakOn B (value v) (gradient v) →
      (∑ i : Fin 4, ∫ x, gradient u i x * gradient v i x ∂μ) =
        -(∫ x, f x * value v x ∂μ)) :
    ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, I i j * gradient u j x * d φ i x ∂(rvol Q)) =
        -(∫ x, f x * φ x ∂(rvol Q)) := by
  intro φ hφ hc hs
  obtain ⟨v, hWeak, hV, hG⟩ := compact_test_jet φ hφ hc (hs.trans hQ)
  have hTest := hVariational v hWeak
  have hGradient :
      (∑ i : Fin 4, ∫ x, gradient u i x * gradient v i x ∂μ) =
        ∑ i : Fin 4, ∫ x, gradient u i x * d φ i x ∂(rvol Q) := by
    apply Finset.sum_congr rfl
    intro i _
    have hd : tsupport (d φ i) ⊆ Q := (tsupport_fderiv_apply_subset ℝ (b i)).trans hs
    have hRep :
        (∫ x, gradient u i x * gradient v i x ∂μ) = ∫ x, gradient u i x * d φ i x ∂μ :=
      integral_congr_ae ((Filter.EventuallyEq.rfl : gradient u i =ᵐ[μ] gradient u i).mul (hG i))
    exact hRep.trans (restrict_mul_test_integral hQ (gradient u i) hd).symm
  have hValue : (∫ x, f x * value v x ∂μ) = ∫ x, f x * φ x ∂(rvol Q) := by
    have hRep : (∫ x, f x * value v x ∂μ) = ∫ x, f x * φ x ∂μ :=
      integral_congr_ae ((Filter.EventuallyEq.rfl : ((f : E → ℝ)) =ᵐ[μ] f).mul hV)
    exact hRep.trans (restrict_mul_test_integral hQ (f : E → ℝ) hs).symm
  rw [hGradient, hValue] at hTest
  rwa [identity_energy]

run_cmd recordBoundary "SAME_RESTRICTED_IDENTITY_MATRIX_EQUATION_END"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem the_same_original_neumann_solution_has_the_actual_interior_quarter_ball_hessian :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
  let m : Measure E4 := volume;
  let B := Metric.ball (0 : E4) 1;
  let μ := m.restrict B;
  let LpB := Lp ℝ 2 μ;
  let T := PiLp 2 (fun _ : Fin 5 => LpB);
  let V := fun (a : T) => ((a 0 : LpB) : E4 → ℝ);
  let H := fun (a : T) (j : Fin 4) => ((a j.succ : LpB) : E4 → ℝ);
  let W := fun (Ω : Set E4) (v : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ j : Fin 4, (∫ x : E4, g j x * φ x ∂(m.restrict Ω)) =
        -(∫ x : E4, v x * d φ j x ∂(m.restrict Ω));
  ∀ (δ : ℝ) (y : E4), 0 < δ → Metric.ball y δ ⊆ B → ∃ K : ℝ, 0 < K ∧
      let Q := Metric.ball y δ;
      let Q₀ := Metric.ball y (δ/4);
      let ν := m.restrict Q;
      let ν₀ := m.restrict Q₀;
      ∀ (u : T) (f : LpB), W B (V u) (H u) →
        (∀ v : T, W B (V v) (H v) →
          (∑ i : Fin 4, ∫ x : E4, H u i x * H v i x ∂μ) =
            -(∫ x : E4, f x * V v x ∂μ)) →
        ∃ hess : Fin 4 → Fin 4 → Lp ℝ 2 ν₀,
          (∀ j : Fin 4, W Q₀ (H u j) (fun k x => hess k j x)) ∧
          (∀ k j : Fin 4, hess k j = hess j k) ∧
          (∀ k j : Fin 4, ‖hess k j‖ ≤ K * ((eLpNorm (f : E4 → ℝ) 2 ν).toReal +
            δ⁻¹ * ∑ i : Fin 4, (eLpNorm (H u i) 2 ν).toReal))
:= by
  intro E4 b₀ d₀ m₀ B₀ μ₀ LpB₀ T₀ V₀ H₀ W₀ δ y hδ hQ
  obtain ⟨C, hC, hSolve⟩ :=
    OriginalWeakEllipticEquationHasItsHessianOnTheSameQuarterBall.the_original_local_weak_solution_has_its_actual_symmetric_Hessian_on_the_quarter_ball
      y δ 1 0 1 hδ (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro Q Q₀ ν ν₀ u f hWeak hEq
  have hQμ : rvol Q ≤ μ := Measure.restrict_mono hQ le_rfl
  have hContinuity (i j : Fin 4) : ContinuousOn (fun _ : E => I i j) Q := continuousOn_const
  have hBound (x : E) (_hx : x ∈ Q) (i j : Fin 4) : |I i j| ≤ 1 := identity_bound i j
  have hLip (x : E) (_hx : x ∈ Q) (z : E) (_hz : z ∈ Q) (i j : Fin 4) :
      |I i j - I i j| ≤ 0 * ‖x - z‖ := by simp
  have hCoerce (x : E) (_hx : x ∈ Q) (ξ : Fin 4 → ℝ) :
      (1 : ℝ) * (∑ i : Fin 4, (ξ i) ^ 2) ≤ ∑ i : Fin 4, ∑ j : Fin 4, ξ i * I i j * ξ j :=
    identity_coercivity ξ
  have hu : MemLp (value u) 2 (rvol Q) := (Lp.memLp (u 0)).mono_measure hQμ
  have hf : MemLp (f : E → ℝ) 2 (rvol Q) := (Lp.memLp f).mono_measure hQμ
  have hg (j : Fin 4) : MemLp (gradient u j) 2 (rvol Q) :=
    (Lp.memLp (u j.succ)).mono_measure hQμ
  have hFirst : WeakOn Q (value u) (gradient u) := weak_restrict hQ hWeak
  have hSecond := interior_equation hQ u f hEq
  exact hSolve (fun _ => I) hContinuity hBound hLip hCoerce
    (value u) (f : E → ℝ) (gradient u) hu hf hg hFirst hSecond

run_cmd recordBoundary "EXACT_ORIGINAL_INTERIOR_HESSIAN_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalHomogeneousNeumannHasItsActualInteriorBallHessian
