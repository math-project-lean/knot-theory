import KnotHolonomy.ProofExecution20261113.OriginalWeakEllipticEquationHasItsHessianOnTheSameQuarterBall
import KnotHolonomy.ProofExecution20261113.OriginalHomogeneousNeumannHasItsActualInteriorBallHessian
import KnotHolonomy.ProofExecution20261113.OriginalWeakHessiansCommuteWithTheSameWeakDirectionalDerivative

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNeumannSolutionHasAllActualInteriorWeakJets

open scoped BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1008:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_THREE_PUBLISHED_INTERIOR_JET_PARENTS"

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

private theorem directional_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (d f i) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem directional_second_symmetric {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin 4) (x : E) :
    d (d f i) j x = d (d f j) i x := by
  have hD : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hEval (k l : Fin 4) :
      d (d f k) l x =
        fderiv ℝ (fderiv ℝ f) x (b l) (b k) := by
    let eval := ContinuousLinearMap.apply ℝ ℝ (b k)
    have hOuter : HasFDerivAt eval eval (fderiv ℝ f x) := eval.hasFDerivAt
    have hChain := hOuter.comp x (hD x).hasFDerivAt
    exact congrArg (fun L : E →L[ℝ] ℝ => L (b l)) hChain.fderiv
  have hSymm : IsSymmSndFDerivAt ℝ f x := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [hEval i j, hEval j i]
  exact hSymm.eq (b j) (b i)


private abbrev Flat (Q : Set E) (g : Fin 4 → E → ℝ) (f : E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
    (∑ i : Fin 4, ∫ x, g i x * d φ i x ∂(rvol Q)) = -(∫ x, f x * φ x ∂(rvol Q))

private theorem flat_restrict {Q Ω : Set E} (hQ : Q ⊆ Ω) {g : Fin 4 → E → ℝ} {f : E → ℝ}
    (hf : Flat Ω g f) : Flat Q g f := by
  intro φ hφ hc hs
  have hS (i : Fin 4) : tsupport (d φ i) ⊆ Q :=
    (tsupport_fderiv_apply_subset ℝ (b i)).trans hs
  simp_rw [fun i => restrict_mul_test_integral hQ (g i) (hS i),
    restrict_mul_test_integral hQ f hs]
  exact hf φ hφ hc (hs.trans hQ)

private theorem flat_original (u : T) (f : LpB) (fSmooth : E → ℝ)
    (hf : (fun x => f x) =ᵐ[μ] fSmooth)
    (hVar : ∀ v : T, WeakOn B (value v) (gradient v) →
      (∑ i : Fin 4, ∫ x, gradient u i x * gradient v i x ∂μ) = -(∫ x, f x * value v x ∂μ)) :
    Flat B (gradient u) fSmooth := by
  intro φ hφ hc hs
  have h := interior_equation (Q := B) Subset.rfl u f hVar φ hφ hc hs
  rw [identity_energy] at h
  have he : (∫ x, f x * φ x ∂μ) = ∫ x, fSmooth x * φ x ∂μ :=
    integral_congr_ae (hf.mul (EventuallyEq.rfl : φ =ᵐ[μ] φ))
  rw [he] at h
  exact h

private theorem continuous_ball_mem {y : E} {r : ℝ} {f : E → ℝ} (hf : Continuous f) :
    MemLp f 2 (rvol (Metric.ball y r)) := by
  let _ : IsFiniteMeasure (rvol (Metric.ball y r)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  obtain ⟨M,hM⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn hf.continuousOn
  have hconst : MemLp (fun _ : E => M) 2 (rvol (Metric.ball y r)) := memLp_const M
  apply hconst.mono hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := m) Metric.isOpen_ball.measurableSet] with x hx
  exact (hM x (Metric.ball_subset_closedBall hx)).trans (le_abs_self M)

private theorem test_integrable_global {Q : Set E} (hQ : MeasurableSet Q)
    {f φ : E → ℝ} (h : Integrable (fun x => f x * φ x) (rvol Q)) (hs : tsupport φ ⊆ Q) :
    Integrable (fun x => f x * φ x) m := by
  have hi := (integrable_indicator_iff hQ).2 h
  apply hi.congr
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ Q
    · simp [hx]
    · simp [hx, zero_outside hs hx]

private theorem smooth_forcing_ibp {y : E} {r : ℝ} {f φ : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Metric.ball y r) (j : Fin 4) :
    (∫ x, f x * d φ j x ∂(rvol (Metric.ball y r))) =
      -(∫ x, d f j x * φ x ∂(rvol (Metric.ball y r))) := by
  let Q := Metric.ball y r
  have hQ : MeasurableSet Q := Metric.isOpen_ball.measurableSet
  have hDf := continuous_ball_mem (y := y) (r := r) (directional_smooth hf j).continuous
  have hF := continuous_ball_mem (y := y) (r := r) hf.continuous
  have hTest : MemLp φ 2 (rvol Q) := (hφ.continuous.memLp_of_hasCompactSupport (μ := m) hc).restrict Q
  have hDTest := (derivative_memLp hφ hc j).restrict Q
  have hsD : tsupport (d φ j) ⊆ Q := (tsupport_fderiv_apply_subset ℝ (b j)).trans hs
  have hGlobal : (∫ x, f x * d φ j x ∂m) = -(∫ x, d f j x * φ x ∂m) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (test_integrable_global hQ (hDf.integrable_mul hTest) hs)
      (test_integrable_global hQ (hF.integrable_mul hDTest) hsD)
      (test_integrable_global hQ (hF.integrable_mul hTest) hs)
      (fun x _ => hf.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)
  have hFull (g : E → ℝ) {ψ : E → ℝ} (hS : tsupport ψ ⊆ Q) :
      (∫ x, g x * ψ x ∂(rvol Q)) = ∫ x, g x * ψ x ∂m :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [zero_outside hS hx, mul_zero])
  rw [hFull f hsD, hFull (d f j) hs]
  exact hGlobal

private theorem flat_derivative {y : E} {r : ℝ} {f : E → ℝ} {g : Fin 4 → E → ℝ}
    (G : Fin 4 → Fin 4 → E → ℝ) (hf : ContDiff ℝ ∞ f)
    (hEq : Flat (Metric.ball y r) g f)
    (hG : ∀ j, WeakOn (Metric.ball y r) (g j) (fun k => G k j))
    (hSymm : ∀ k j, G k j = G j k) (j : Fin 4) :
    Flat (Metric.ball y r) (fun k => G k j) (d f j) := by
  intro φ hφ hComp hSupp
  let Q := Metric.ball y r
  have hSuppD (k : Fin 4) : tsupport (d φ k) ⊆ Q :=
    (tsupport_fderiv_apply_subset ℝ (b k)).trans hSupp
  have hOld := hEq (d φ j) (directional_smooth hφ j) (hComp.fderiv_apply ℝ (b j)) (hSuppD j)
  calc
    _ = ∑ k : Fin 4, ∫ x, G j k x * d φ k x ∂(rvol Q) :=
      Finset.sum_congr rfl (fun k _ => integral_congr_ae (Eventually.of_forall fun x =>
        congrArg (fun p : E → ℝ => p x * d φ k x) (hSymm k j)))
    _ = ∑ k : Fin 4, -(∫ x, g k x * d (d φ k) j x ∂(rvol Q)) :=
      Finset.sum_congr rfl (fun k _ =>
        hG k (d φ k) (directional_smooth hφ k) (hComp.fderiv_apply ℝ (b k)) (hSuppD k) j)
    _ = ∑ k : Fin 4, -(∫ x, g k x * d (d φ j) k x ∂(rvol Q)) :=
      Finset.sum_congr rfl (fun k _ => by simp only [fun x => directional_second_symmetric hφ k j x])
    _ = -(∑ k : Fin 4, ∫ x, g k x * d (d φ j) k x ∂(rvol Q)) := Finset.sum_neg_distrib _
    _ = -(∫ x, d f j x * φ x ∂(rvol Q)) := by
      rw [hOld, neg_neg, smooth_forcing_ibp hf hφ hComp hSupp]

run_cmd recordBoundary "SAME_COMPACT_TEST_AND_DIFFERENTIATED_FLAT_EQUATION"

private theorem quarter_hessian {y : E} {r : ℝ} (hr : 0 < r) {u f : E → ℝ} {g : Fin 4 → E → ℝ}
    (hu : MemLp u 2 (rvol (Metric.ball y r))) (hf : MemLp f 2 (rvol (Metric.ball y r)))
    (hg : ∀ i, MemLp (g i) 2 (rvol (Metric.ball y r)))
    (hWeak : WeakOn (Metric.ball y r) u g) (hEq : Flat (Metric.ball y r) g f) :
    ∃ H : Fin 4 → Fin 4 → Lp ℝ 2 (rvol (Metric.ball y (r/4))),
      (∀ j, WeakOn (Metric.ball y (r/4)) (g j) (fun k x => H k j x)) ∧
        ∀ k j, H k j = H j k := by
  obtain ⟨_,_,h⟩ :=
    OriginalWeakEllipticEquationHasItsHessianOnTheSameQuarterBall.the_original_local_weak_solution_has_its_actual_symmetric_Hessian_on_the_quarter_ball
      y r 1 0 1 hr (by norm_num) (by norm_num) (by norm_num)
  have hEqI (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ Metric.ball y r) :
      (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, I i j * g j x * d φ i x ∂(rvol (Metric.ball y r))) =
        -(∫ x, f x * φ x ∂(rvol (Metric.ball y r))) := by
    rw [identity_energy]
    exact hEq φ hφ hc hs
  obtain ⟨H,hH,hSymm,_⟩ := h (fun _ => I) (fun _ _ => continuousOn_const)
    (fun _ _ => identity_bound) (fun _ _ _ _ _ _ => by simp)
    (fun _ _ => identity_coercivity) u f g hu hf hg hWeak hEqI
  exact ⟨H,hH,hSymm⟩

private abbrev Field := E → ℝ
private abbrev Word := List (Fin 4)
private def force (f : Field) (w : Word) : Field := w.foldl d f

private theorem force_append (f : Field) (w : Word) (i : Fin 4) :
    force f (w ++ [i]) = d (force f w) i := by
  simp only [force, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem force_smooth {f : Field} (hf : ContDiff ℝ ∞ f) (w : Word) : ContDiff ℝ ∞ (force f w) := by
  induction w using List.reverseRecOn with
  | nil => exact hf
  | append_singleton w i ih => exact (force_append f w i).symm ▸ directional_smooth ih i

private structure Stage (Q : Set E) (f base : Field) (first : Fin 4 → Field) (N : ℕ) where
  z : Word → Field
  g : Word → Fin 4 → Field
  read : z [] = base
  readGrad : ∀ j, g [] j = first j
  rows : ∀ w, w.length ≤ N → MemLp (z w) 2 (rvol Q) ∧
    (∀ j, MemLp (g w j) 2 (rvol Q)) ∧ WeakOn Q (z w) (g w) ∧ Flat Q (g w) (force f w)
  edge : ∀ w, w.length < N → ∀ j : Fin 4, z (w ++ [j]) = g w j

private def extendWords {A : Type} (N : ℕ) (old : Word → A) (new : Word → Fin 4 → A) (w : Word) : A :=
  if w.length ≤ N then old w else
    match w.reverse with
    | [] => old w
    | j :: reversePrefix => new reversePrefix.reverse j

private theorem extendWords_old {A : Type} {N : ℕ} (old : Word → A) (new : Word → Fin 4 → A)
    (w : Word) (hw : w.length ≤ N) : extendWords N old new w = old w := by
  simp only [extendWords, ite_eq_left hw]

private theorem extendWords_new {A : Type} {N : ℕ} (old : Word → A) (new : Word → Fin 4 → A)
    (w : Word) (hw : w.length = N) (j : Fin 4) : extendWords N old new (w ++ [j]) = new w j := by
  simp [extendWords,List.length_append,hw,List.reverse_append]

private theorem Stage.advance {y : E} {r : ℝ} (hr : 0 < r) {f base : Field} {first : Fin 4 → Field}
    {N : ℕ} (S : Stage (Metric.ball y r) f base first N) (hf : ContDiff ℝ ∞ f) :
    Nonempty (Stage (Metric.ball y (r/4)) f base first (N+1)) := by
  let Ω := Metric.ball y r
  let Q := Metric.ball y (r/4)
  have hQ : Q ⊆ Ω := Metric.ball_subset_ball (div_lt_self hr (by norm_num)).le
  have hMeasure : rvol Q ≤ rvol Ω := Measure.restrict_mono hQ le_rfl
  have hHess (w : Word) (hw : w.length = N) :
      ∃ H : Fin 4 → Fin 4 → Lp ℝ 2 (rvol Q),
        (∀ j, WeakOn Q (S.g w j) (fun k x => H k j x)) ∧ ∀ k j, H k j = H j k := by
    obtain ⟨hu,hg,hW,hEq⟩ := S.rows w hw.le
    exact quarter_hessian hr hu (continuous_ball_mem (force_smooth hf w).continuous) hg hW hEq
  let H (w : Word) (hw : w.length = N) : Fin 4 → Fin 4 → Lp ℝ 2 (rvol Q) := (hHess w hw).choose
  let nextGrad (w : Word) (j k : Fin 4) : Field :=
    if hw : w.length = N then (H w hw k j : Field) else 0
  let z := extendWords N S.z S.g
  let g := extendWords N S.g nextGrad
  have hZold (w : Word) (hw : w.length ≤ N) : z w = S.z w := extendWords_old _ _ w hw
  have hGold (w : Word) (hw : w.length ≤ N) : g w = S.g w := extendWords_old _ _ w hw
  have hZnew (w : Word) (hw : w.length = N) (j : Fin 4) : z (w ++ [j]) = S.g w j :=
    extendWords_new _ _ w hw j
  have hGnew (w : Word) (hw : w.length = N) (j : Fin 4) :
      g (w ++ [j]) = fun k => (H w hw k j : Field) := by
    change extendWords N S.g nextGrad (w ++ [j]) = _
    rw [extendWords_new _ _ w hw]
    funext k
    exact dite_eq_left hw
  have novel (w : Word) (hw : w.length = N) (j : Fin 4) :
      MemLp (z (w ++ [j])) 2 (rvol Q) ∧ (∀ k, MemLp (g (w ++ [j]) k) 2 (rvol Q)) ∧
        WeakOn Q (z (w ++ [j])) (g (w ++ [j])) ∧ Flat Q (g (w ++ [j])) (force f (w ++ [j])) := by
    rw [hZnew w hw, hGnew w hw]
    obtain ⟨_,hg,_,hEq⟩ := S.rows w hw.le
    obtain ⟨hW,hSymm⟩ := (hHess w hw).choose_spec
    refine ⟨(hg j).mono_measure hMeasure, fun k => Lp.memLp (H w hw k j), hW j,?_⟩
    rw [force_append]
    exact flat_derivative (fun k l => (H w hw k l : Field)) (force_smooth hf w)
      (flat_restrict hQ hEq) hW (fun k l => congrArg (fun p : Lp ℝ 2 (rvol Q) => (p : Field)) (hSymm k l)) j
  refine ⟨⟨z,g,(hZold [] (Nat.zero_le N)).trans S.read,
    fun j => (congrFun (hGold [] (Nat.zero_le N)) j).trans (S.readGrad j), ?_, ?_⟩⟩
  · intro w hw
    by_cases h : w.length ≤ N
    · rw [hZold w h,hGold w h]
      obtain ⟨hu,hg,hW,hF⟩ := S.rows w h
      exact ⟨hu.mono_measure hMeasure, fun j => (hg j).mono_measure hMeasure,
        weak_restrict hQ hW, flat_restrict hQ hF⟩
    · cases w using List.reverseRecOn with
      | nil => exact (h (Nat.zero_le N)).elim
      | append_singleton v j =>
        simp only [List.length_append, List.length_singleton] at h hw
        exact novel v (by omega) j
  · intro w hw j
    rw [hGold w (by omega)]
    by_cases h : w.length = N
    · exact hZnew w h j
    · have hlt : w.length < N := by omega
      rw [hZold (w ++ [j]) (by simp only [List.length_append, List.length_singleton]; omega)]
      exact S.edge w hlt j

private abbrev radius (δ : ℝ) (N : ℕ) := δ/(4 : ℝ)^(N+1)

private theorem radius_next (δ : ℝ) (N : ℕ) : radius δ (N+1) = radius δ N / 4 := by
  change δ / (4 : ℝ) ^ (N+1+1) = δ / (4 : ℝ) ^ (N+1) / 4
  rw [pow_succ (4 : ℝ) (N+1), div_div]

private theorem interior_tower (δ : ℝ) (y : E) (hδ : 0 < δ) (hB : Metric.ball y δ ⊆ B)
    (u : T) (f : LpB) (fSmooth : Field) (hSmooth : ContDiff ℝ ∞ fSmooth)
    (hf : (fun x => f x) =ᵐ[μ] fSmooth) (hWeak : WeakOn B (value u) (gradient u))
    (hVar : ∀ v : T, WeakOn B (value v) (gradient v) →
       (∑ i : Fin 4, ∫ x, gradient u i x * gradient v i x ∂μ) = -(∫ x, f x * value v x ∂μ)) :
    ∀ N, Nonempty (Stage (Metric.ball y (radius δ N)) fSmooth (value u) (gradient u) N) := by
  have hBase : Metric.ball y (radius δ 0) ⊆ B :=
    (Metric.ball_subset_ball (show radius δ 0 ≤ δ by simpa [radius] using (div_lt_self hδ (by norm_num : (1 : ℝ) < 4)).le)).trans hB
  have hEq := flat_original u f fSmooth hf hVar
  intro N
  induction N with
  | zero =>
    refine ⟨⟨fun _ => value u, fun _ => gradient u, rfl, fun _ => rfl, ?_, ?_⟩⟩
    · intro w hw
      have he : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      subst w
      have hμ : rvol (Metric.ball y (radius δ 0)) ≤ μ := Measure.restrict_mono hBase le_rfl
      exact ⟨(Lp.memLp (u 0)).mono_measure hμ, fun j => (Lp.memLp (u j.succ)).mono_measure hμ,
        weak_restrict hBase hWeak, flat_restrict hBase hEq⟩
    · intro w hw
      omega
  | succ N ih =>
    obtain ⟨S⟩ := ih
    have hRad : 0 < radius δ N := div_pos hδ (by positivity)
    simpa only [radius_next] using S.advance hRad hSmooth

theorem same_original_neumann_solution_has_all_finite_interior_weak_jets :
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
  let EqFlat := fun (Q : Set E4) (g : Fin 4 → E4 → ℝ) (f : E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      (∑ i : Fin 4, ∫ x : E4, g i x * d φ i x ∂(m.restrict Q)) =
        -(∫ x : E4, f x * φ x ∂(m.restrict Q));
  ∀ (δ : ℝ) (y : E4), 0 < δ → Metric.ball y δ ⊆ B →
    ∀ (u : T) (f : LpB) (fSmooth : E4 → ℝ),
      ContDiff ℝ ∞ fSmooth → (fun x => f x) =ᵐ[μ] fSmooth →
      W B (V u) (H u) →
      (∀ v : T, W B (V v) (H v) →
        (∑ i : Fin 4, ∫ x : E4, H u i x * H v i x ∂μ) =
          -(∫ x : E4, f x * V v x ∂μ)) →
      ∀ N : ℕ,
        let Q := Metric.ball y (δ/(4 : ℝ)^(N+1));
        let ν := m.restrict Q;
        let force := fun (w : List (Fin 4)) => w.foldl (fun g i => d g i) fSmooth;
        ∃ (Z : List (Fin 4) → E4 → ℝ)
          (G : List (Fin 4) → Fin 4 → E4 → ℝ),
          Z [] =ᵐ[ν] (V u : E4 → ℝ) ∧
          (∀ j : Fin 4, G [] j =ᵐ[ν] (H u j : E4 → ℝ)) ∧
          (∀ w : List (Fin 4), w.length ≤ N →
            MemLp (Z w) 2 ν ∧ (∀ j : Fin 4, MemLp (G w j) 2 ν) ∧
            W Q (Z w) (G w) ∧ EqFlat Q (G w) (force w)) ∧
          ∀ (w : List (Fin 4)), w.length < N → ∀ j : Fin 4,
            Z (w ++ [j]) =ᵐ[ν] G w j := by
  intro E4 b₀ d₀ m₀ B₀ μ₀ LpB₀ T₀ V₀ H₀ W₀ Eq₀ δ y hδ hB
    u f fSmooth hSmooth hf hWeak hVar N Q ν force₀
  obtain ⟨S⟩ := interior_tower δ y hδ hB u f fSmooth hSmooth hf hWeak hVar N
  exact ⟨S.z,S.g,EventuallyEq.of_eq S.read,fun j => EventuallyEq.of_eq (S.readGrad j),
    S.rows,fun w hw j => EventuallyEq.of_eq (S.edge w hw j)⟩

run_cmd recordBoundary "SAME_ORIGINAL_INTERIOR_JETS_AND_FORCING"

end KnotHolonomy.ProofExecution20261113.OriginalNeumannSolutionHasAllActualInteriorWeakJets
