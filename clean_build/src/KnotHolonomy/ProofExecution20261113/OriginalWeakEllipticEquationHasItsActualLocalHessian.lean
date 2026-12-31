import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import KnotHolonomy.ProofExecution20261113.OriginalBoundedDifferenceQuotientsGiveAnActualWeakDerivative
import KnotHolonomy.ProofExecution20261113.OriginalWeakEllipticEquationBoundsItsActualGradientDifferences

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakEllipticEquationHasItsActualLocalHessian

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B968:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8c5037563a63_B968_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev B : Set E := Metric.ball 0 1
private abbrev U : Set E := Metric.ball 0 (1/4)
private abbrev m : Measure E := volume
private abbrev μ := m.restrict B
private abbrev ν := m.restrict U
private abbrev d (f : E → ℝ) (i : Fin 4) (x : E) := fderiv ℝ f x (b i)
private abbrev F := Lp ℝ 2 μ
private abbrev LocalL2 := Lp ℝ 2 ν
private abbrev A := PiLp 2 (fun _ : Fin 5 => F)
private abbrev X (a : A) : E → ℝ := (a 0 : F)
private abbrev G (a : A) (i : Fin 4) : E → ℝ := (a i.succ : F)

private def weak (a : A) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
    ∀ j : Fin 4, (∫ x, G a j x * φ x ∂μ) = -(∫ x, X a x * d φ j x ∂μ)

private def weakSecond (a : A) (k j : Fin 4) (H : LocalL2) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ x, H x * φ x ∂ν) = -(∫ x, G a j x * d φ k x ∂ν)

private theorem small_ball_subset : U ⊆ B := Metric.ball_subset_ball (by norm_num)

private theorem pairing_on_smaller_ball (f : E → ℝ) {ψ : E → ℝ} (hs : tsupport ψ ⊆ U) :
    (∫ x, f x * ψ x ∂ν) = ∫ x, f x * ψ x ∂μ := by
  have hSmall : ∀ x ∉ U, f x * ψ x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),mul_zero]
  have hLarge : ∀ x ∉ B, f x * ψ x = 0 := fun x hx => hSmall x (fun h => hx (small_ball_subset h))
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hSmall).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero hLarge).symm

private theorem mixed_smooth_test {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (j k : Fin 4) (x : E) :
    d (d φ k) j x = d (d φ j) k x := by
  have hGrad : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hDeriv := (hGrad.differentiable (by decide) x).hasFDerivAt
  have read (i l : Fin 4) :
      d (d φ i) l x = fderiv ℝ (fderiv ℝ φ) x (b l) (b i) := by
    let eval : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (b i)
    have hf : fderiv ℝ (d φ i) x = eval.comp (fderiv ℝ (fderiv ℝ φ) x) :=
      (eval.hasFDerivAt.comp x hDeriv).fderiv
    change (fderiv ℝ (d φ i) x) (b l) = _
    rw [hf]
    rfl
  rw [read k j,read j k]
  exact (hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (b j) (b k)

private theorem commute_weak_test {a : A} (ha : weak a) (k j : Fin 4)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hComp : HasCompactSupport φ)
    (hSupp : tsupport φ ⊆ U) :
    (∫ x, G a k x * d φ j x ∂ν) = ∫ x, G a j x * d φ k x ∂ν := by
  have hD (i : Fin 4) : ContDiff ℝ ∞ (d φ i) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hK (i : Fin 4) : HasCompactSupport (d φ i) := hComp.fderiv_apply ℝ (b i)
  have hS (i : Fin 4) : tsupport (d φ i) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ (b i)).trans hSupp
  calc
    _ = ∫ x, G a k x * d φ j x ∂μ := pairing_on_smaller_ball (G a k) (hS j)
    _ = -(∫ x, X a x * d (d φ j) k x ∂μ) :=
      ha (d φ j) (hD j) (hK j) ((hS j).trans small_ball_subset) k
    _ = -(∫ x, X a x * d (d φ k) j x ∂μ) := by
      apply congrArg Neg.neg
      apply integral_congr_ae
      exact Eventually.of_forall fun x => congrArg (fun v => X a x * v) (mixed_smooth_test hφ k j x)
    _ = ∫ x, G a j x * d φ k x ∂μ :=
      (ha (d φ k) (hD k) (hK k) ((hS k).trans small_ball_subset) j).symm
    _ = _ := (pairing_on_smaller_ball (G a j) (hS k)).symm

run_cmd recordBoundary "ACTUAL_MIXED_WEAK_TESTS"

theorem the_same_original_weak_solution_has_its_unique_symmetric_local_Hessian :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let B := Metric.ball (0 : E4) 1;
  let m : Measure E4 := volume;
  let μ := m.restrict B;
  let F := Lp ℝ 2 μ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let W := fun (V : Set E4) (u : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∀ j : Fin 4, (∫ x : E4, g j x * φ x ∂(m.restrict V)) =
        -(∫ x : E4, u x * d φ j x ∂(m.restrict V));
  let X := fun (a : A) => ((a 0 : F) : E4 → ℝ);
  let G := fun (a : A) (j : Fin 4) => ((a j.succ : F) : E4 → ℝ);
  let K := Metric.ball (0 : E4) (3/4);
  let U := Metric.ball (0 : E4) (1/4);
  let ν := m.restrict U;
  ∀ (coercivity L M : ℝ), 0 < coercivity → 0 ≤ L → 0 ≤ M →
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : E4 → Matrix (Fin 4) (Fin 4) ℝ),
        (∀ x ∈ B, ∀ i j : Fin 4, |D x i j| ≤ M) →
        (∀ x ∈ B, ∀ y ∈ B, ∀ i j : Fin 4, |D x i j - D y i j| ≤ L * ‖x-y‖) →
        (∀ x ∈ B, ∀ ξ : Fin 4 → ℝ,
          coercivity * (∑ i : Fin 4, (ξ i)^2) ≤
            ∑ i : Fin 4, ∑ j : Fin 4, ξ i * D x i j * ξ j) →
        ∀ (u : A) (f : F), W B (X u) (G u) →
          (∀ v : A, W B (X v) (G v) →
            (∀ᵐ x : E4 ∂μ, x ∉ K → X v x = 0) →
            (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4,
              D x i j * G u j x * G v i x ∂μ) =
              -(∫ x : E4, f x * X v x ∂μ)) →
          let L := Lp ℝ 2 ν;
          let Second := fun (H : Fin 4 → Fin 4 → L) =>
            ∀ (k j : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ →
              HasCompactSupport φ → tsupport φ ⊆ U →
              (∫ x : E4, H k j x * φ x ∂ν) =
                -(∫ x : E4, G u j x * d φ k x ∂ν);
          ∃ H : Fin 4 → Fin 4 → L,
            Second H ∧ (∀ k j : Fin 4, ‖H k j‖ ≤ C * (‖f‖ + ∑ i : Fin 4, ‖u i.succ‖)) ∧
            (∀ k j : Fin 4, H k j = H j k) ∧
            ∀ H' : Fin 4 → Fin 4 → L, Second H' → H' = H := by
  intro E4 basis B₀ m₀ μ₀ F₀ A₀ d₀ W₀ X₀ G₀ K₀ U₀ ν₀ c L M hc hL hM
  obtain ⟨C,hC,hEstimate⟩ :=
    OriginalWeakEllipticEquationBoundsItsActualGradientDifferences.the_same_weak_solution_has_bounded_actual_gradient_difference_quotients
      c L M hc hL hM
  refine ⟨C,hC,?_⟩
  intro D hBound hLip hEll a f ha hEq L₂ Second
  have hQ := hEstimate D hBound hLip hEll a f ha hEq
  let N := C * (‖f‖ + ∑ i : Fin 4, ‖a i.succ‖)
  have hN : 0 ≤ N := mul_nonneg hC.le (add_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hEach (k j : Fin 4) :
      ∃ H : LocalL2, ‖H‖ ≤ N ∧ weakSecond a k j H ∧
        ∀ H' : LocalL2, weakSecond a k j H' → H' = H :=
    OriginalBoundedDifferenceQuotientsGiveAnActualWeakDerivative.the_bounded_actual_difference_quotients_have_their_unique_weak_directional_derivative
      (1/4) (by norm_num) (by norm_num) k (a j.succ) N (1/8) hN
      (by norm_num) (by norm_num) (hQ k j)
  choose H hNorm hSecond hUnique using hEach
  refine ⟨H,hSecond,hNorm,?_,?_⟩
  · intro k j
    symm
    apply hUnique k j
    intro φ hφ hK hS
    exact (hSecond j k φ hφ hK hS).trans (congrArg Neg.neg (commute_weak_test ha k j hφ hK hS))
  · intro H' hH'
    funext k j
    exact hUnique k j (H' k j) (hH' k j)

run_cmd recordBoundary "ACTUAL_HESSIAN_EXISTS_SYMMETRIC_AND_UNIQUE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalWeakEllipticEquationHasItsActualLocalHessian
