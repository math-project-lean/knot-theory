import KnotHolonomy.ProofExecution20261113.OriginalReflectedCollarHasItsSmoothActualTangentialCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalReflectedNeumannEquationDeterminesItsActualNormalHessian

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNeumannPositiveHalfHasSmoothNormalRecoveryCoefficients

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B995:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_cc20349f5dc0_B995_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B995" then
    IO.FS.withFile "B995_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev t (z : X) := inner ℝ z (b n)
private abbrev tang (z : X) := z - t z • b n
private abbrev ball (r : ℝ) := Metric.ball (0 : X) r
private abbrev μ (r : ℝ) := (volume : Measure X).restrict (ball r)

private theorem normal_norm : ‖b n‖ = 1 := by
  have h := (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.norm_eq_one n
  simpa only [EuclideanSpace.basisFun_apply, b, S4StereographicMetric.basis] using h

private theorem abs_t_le_norm (z : X) : |t z| ≤ ‖z‖ := by
  simpa only [t, normal_norm, mul_one] using abs_real_inner_le_norm z (b n)

private theorem tang_norm_le (z : X) : ‖tang z‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h : ‖tang z‖ ^ 2 = ‖z‖ ^ 2 - 2 * (t z * t z) + t z ^ 2 := by
    rw [tang, norm_sub_sq_real, norm_smul, normal_norm, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right]
  nlinarith [sq_nonneg (t z)]

private theorem zero_test_integral (r : ℝ) (p q : X → ℝ) :
    (∫ x, p x * (0 : Lp ℝ 2 (μ r)) x * q x ∂(μ r)) = 0 := by
  have h0 : (fun x => (0 : Lp ℝ 2 (μ r)) x) =ᵐ[μ r] (fun _ => (0 : ℝ)) := Lp.coeFn_zero ℝ 2 (μ r)
  calc
    _ = ∫ x, p x * (0 : ℝ) * q x ∂(μ r) :=
      integral_congr_ae ((Filter.EventuallyEq.rfl.mul h0).mul Filter.EventuallyEq.rfl)
    _ = 0 := by simp

private theorem derivative_bound {r R : ℝ} (hR : r < R) (k : ℕ)
    {f : X → ℝ} (hf : ContDiffOn ℝ ∞ f (ball R)) :
    ∃ A : ℝ, ∀ x ∈ Metric.closedBall (0 : X) r, ‖iteratedFDeriv ℝ k f x‖ ≤ A := by
  have h := hf.continuousOn_iteratedFDerivWithin (m := k) (by simp) Metric.isOpen_ball.uniqueDiffOn
  have hCont : ContinuousOn (iteratedFDeriv ℝ k f) (ball R) :=
    h.congr (fun x hx => (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) k Metric.isOpen_ball hx).symm)
  exact (isCompact_closedBall (0 : X) r).exists_bound_of_continuousOn
    (hCont.mono (Metric.closedBall_subset_ball hR))

private theorem finite_derivative_bound {ι : Type} [Fintype ι] {r R : ℝ}
    (hR : r < R) (k : ℕ) (f : ι → X → ℝ) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (ball R)) :
    ∃ A : ℝ, ∀ i : ι, ∀ x ∈ Metric.closedBall (0 : X) r, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ A := by
  classical
  choose A hA using fun i => derivative_bound hR k (hf i)
  let M : ℝ := ∑ i : ι, max (A i) 0
  refine ⟨M, fun i x hx => (hA i x hx).trans ?_⟩
  exact (le_max_left (A i) 0).trans
    (Finset.single_le_sum (f := fun j => max (A j) 0)
      (fun j _ => le_max_right (A j) 0) (Finset.mem_univ i))

private theorem quotient_split (S : Finset (Fin 4)) (f h u a denom : ℝ)
    (c dc g H : Fin 4 → Fin 4 → ℝ) :
    (f + h * u - ∑ i ∈ S, ∑ j ∈ S, a * (c i j * H i j + dc i j * g i j)) / denom =
      denom⁻¹ * f + h * denom⁻¹ * u +
        ∑ i ∈ S, ∑ j ∈ S, (-(a * dc i j) * denom⁻¹ * g i j + -(a * c i j) * denom⁻¹ * H i j) := by
  have hSum : (∑ i ∈ S, ∑ j ∈ S, a * (c i j * H i j + dc i j * g i j)) * denom⁻¹ =
        -(∑ i ∈ S, ∑ j ∈ S,
          (-(a * dc i j) * denom⁻¹ * g i j + -(a * c i j) * denom⁻¹ * H i j)) := by
    simp only [Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [div_eq_mul_inv, sub_mul, add_mul, hSum]
  ring

run_cmd recordBoundary "ORIGINAL_COORDINATE_BOUNDS_AND_EXACT_FINITE_QUOTIENT_SPLIT"

set_option linter.unusedTactic false in
theorem the_same_positive_half_normal_hessian_has_smooth_bounded_coefficients :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun z : E4 => inner ℝ z (b n);
  let tang := fun z : E4 => z - t z • b n;
  let θ := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) =>
    O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n);
  let F := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => (1 - t z) • θ O z;
  let D := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => fderiv ℝ (F O) z;
  let G : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun O z i j => inner ℝ (D O z (b i)) (D O z (b j));
  let vol := fun O z => Real.sqrt (Matrix.det (G O z));
  let inverse := fun O z => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (G O z);
  let A := fun O z i j => vol O z * inverse O z i j;
  let fold := fun z : E4 => z - (t z - |t z|) • b n;
  let C := fun (O : E4 ≃ₗᵢ[ℝ] E4) (i j : Fin 4) (z : E4) =>
    if i = n ∧ j = n then vol O (tang z)
    else if i ≠ n ∧ j ≠ n then A O (tang z) i j
    else 0;
  let m : Measure E4 := volume;
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
  let tangential : Finset (Fin 4) := Finset.univ.erase n;
  let a := fun x : E4 => 1 - t x;
  let normal := fun O x => a x ^ 3 * C O n n x;
  let cF := fun O x => (normal O x)⁻¹;
  let cN := fun O x => 3 * a x ^ 2 * C O n n x * cF O x;
  let cG := fun O i j x => -(a x * d (C O i j) i x) * cF O x;
  let cH := fun O i j x => -(a x * C O i j x) * cF O x;
  ∀ (r R : ℝ), 0 < r → r < R → R < 1 →

    let Q := Metric.ball (0 : E4) r;
    let ν := m.restrict Q;
    let P := Q ∩ {x : E4 | 0 < t x};
    let JetL2 := Lp ℝ 2 ν;
    ∀ O : E4 ≃ₗᵢ[ℝ] E4,
      let QR := Metric.ball (0 : E4) R;
      (∀ x ∈ QR, 0 < normal O x) ∧
      ContDiffOn ℝ ∞ (cF O) QR ∧ ContDiffOn ℝ ∞ (cN O) QR ∧
      (∀ i j, ContDiffOn ℝ ∞ (cG O i j) QR ∧ ContDiffOn ℝ ∞ (cH O i j) QR) ∧
      (∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Metric.closedBall (0 : E4) r,
        ‖iteratedFDeriv ℝ k (cF O) x‖ ≤ M ∧ ‖iteratedFDeriv ℝ k (cN O) x‖ ≤ M ∧
        ∀ i j, ‖iteratedFDeriv ℝ k (cG O i j) x‖ ≤ M ∧
          ‖iteratedFDeriv ℝ k (cH O i j) x‖ ≤ M) ∧
      ∀ (f : JetL2) (g : Fin 4 → JetL2) (H : Fin 4 → Fin 4 → JetL2),
        (∀ j : Fin 4, ∀ φ : E4 → ℝ,
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
          ∀ i : Fin 4, (∫ x : E4, H i j x * φ x ∂ν) = -(∫ x : E4, g j x * d φ i x ∂ν)) →
        (∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
          (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, A O (fold x) i j * g j x * d φ i x ∂ν) =
            -(∫ x : E4, f x * φ x ∂ν)) →
        let rhs := fun x : E4 => cF O x * f x + cN O x * g n x +
          ∑ i ∈ tangential, ∑ j ∈ tangential,
            (cG O i j x * g j x + cH O i j x * H i j x);
        (fun x => H n n x) =ᵐ[m.restrict P] rhs ∧ MemLp rhs 2 (m.restrict P) := by
  intro E4 b n t tang θ F D G vol inverse A fold C m d tangential a normal cF cN cG cH r R hr hrR hR
    Q ν P JetL2 O QR
  have hC (i j : Fin 4) : ContDiffOn ℝ ∞ (C O i j) QR := by
    have h :=
      OriginalReflectedCollarHasItsSmoothActualTangentialCoefficients.the_original_reflected_collar_has_its_smooth_tangential_coefficient_fields_of_every_order.2.2.1 O i j
    apply h.1.mono
    intro x hx
    have hNorm : ‖x‖ < R := by simpa only [QR, Metric.mem_ball, dist_zero_right] using hx
    exact (tang_norm_le x).trans_lt (hNorm.trans hR)
  have hAbs (x : E4) (hx : x ∈ QR) : |t x| < 1 := by
    have hNorm : ‖x‖ < R := by simpa only [QR, Metric.mem_ball, dist_zero_right] using hx
    exact (abs_t_le_norm x).trans_lt (hNorm.trans hR)
  have hRpos : 0 < R := hr.trans hrR
  have hZero (ψ : E4 → ℝ) : (∫ x, (0 : Lp ℝ 2 (m.restrict QR)) x * ψ x ∂(m.restrict QR)) = 0 := by
    simpa only [one_mul] using zero_test_integral R (fun _ => 1) ψ
  obtain ⟨hNormalAbs, _⟩ :=
    OriginalReflectedNeumannEquationDeterminesItsActualNormalHessian.the_same_original_reflected_equation_recovers_the_normal_normal_weak_hessian
      R hRpos hR O (0 : Lp ℝ 2 (m.restrict QR)) (fun _ => 0) (fun _ _ => 0)
      (by
        intro j φ _ _ _ i
        rw [hZero φ, hZero (d φ i), neg_zero])
      (by
        intro φ _ _ _
        have hTerm (i j : Fin 4) :
            (∫ x, A O (fold x) i j * (0 : Lp ℝ 2 (m.restrict QR)) x * d φ i x ∂(m.restrict QR)) = 0 :=
          zero_test_integral R (fun x => A O (fold x) i j) (d φ i)
        change (∑ i : Fin 4, ∑ j : Fin 4,
          ∫ x, A O (fold x) i j * (0 : Lp ℝ 2 (m.restrict QR)) x * d φ i x ∂(m.restrict QR)) =
          -(∫ x, (0 : Lp ℝ 2 (m.restrict QR)) x * φ x ∂(m.restrict QR))
        rw [hZero φ, neg_zero]
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => hTerm i j)
  have hNormal (x : E4) (hx : x ∈ QR) : 0 < normal O x := by
    have hPos : 0 < 1 - |t x| := sub_pos.mpr (hAbs x hx)
    have hCpos : 0 < C O n n x :=
      (mul_pos_iff_of_pos_left (pow_pos hPos 3)).mp (hNormalAbs x hx)
    have hApos : 0 < a x := sub_pos.mpr ((le_abs_self _).trans_lt (hAbs x hx))
    exact mul_pos (pow_pos hApos 3) hCpos
  have ha : ContDiffOn ℝ ∞ a QR :=
    (contDiff_const.sub (contDiff_id.inner ℝ contDiff_const)).contDiffOn
  have hF : ContDiffOn ℝ ∞ (cF O) QR :=
    ((ha.pow 3).mul (hC n n)).inv (fun x hx => (hNormal x hx).ne')
  have hN : ContDiffOn ℝ ∞ (cN O) QR :=
    ((contDiffOn_const.mul (ha.pow 2)).mul (hC n n)).mul hF
  have hG (i j : Fin 4) : ContDiffOn ℝ ∞ (cG O i j) QR := by
    have hD : ContDiffOn ℝ ∞ (d (C O i j) i) QR :=
      ((hC i j).fderiv_of_isOpen Metric.isOpen_ball (m := ∞) (by simp)).clm_apply contDiffOn_const
    exact ((ha.mul hD).neg).mul hF
  have hH (i j : Fin 4) : ContDiffOn ℝ ∞ (cH O i j) QR :=
    ((ha.mul (hC i j)).neg).mul hF
  run_tac liftM (recordBoundary "SAME_POSITIVE_DENOMINATOR_AND_SMOOTH_COEFFICIENTS")
  refine ⟨hNormal, hF, hN, fun i j => ⟨hG i j, hH i j⟩, ?_, ?_⟩
  · intro k
    obtain ⟨MF, hMF⟩ := derivative_bound hrR k hF
    obtain ⟨MN, hMN⟩ := derivative_bound hrR k hN
    obtain ⟨MG, hMG⟩ := finite_derivative_bound hrR k
      (fun ij : Fin 4 × Fin 4 => cG O ij.1 ij.2) (fun ij => hG ij.1 ij.2)
    obtain ⟨MH, hMH⟩ := finite_derivative_bound hrR k
      (fun ij : Fin 4 × Fin 4 => cH O ij.1 ij.2) (fun ij => hH ij.1 ij.2)
    let M := max (max 0 (max MF MN)) (max MG MH)
    have hM₁ : max MF MN ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have hM₂ : max MG MH ≤ M := le_max_right _ _
    refine ⟨M, (le_max_left _ _).trans (le_max_left _ _), fun x hx => ?_⟩
    exact ⟨(hMF x hx).trans ((le_max_left _ _).trans hM₁),
      (hMN x hx).trans ((le_max_right _ _).trans hM₁),
      fun i j => ⟨(hMG (i,j) x hx).trans ((le_max_left _ _).trans hM₂),
        (hMH (i,j) x hx).trans ((le_max_right _ _).trans hM₂)⟩⟩
  · intro f g H hWeak hEq rhs
    have hrUnit : r < 1 := hrR.trans hR
    obtain ⟨_, hRead⟩ :=
      OriginalReflectedNeumannEquationDeterminesItsActualNormalHessian.the_same_original_reflected_equation_recovers_the_normal_normal_weak_hessian
        r hr hrUnit O f g H hWeak hEq
    have hP : IsOpen P := Metric.isOpen_ball.inter
      (isOpen_lt continuous_const (continuous_id.inner continuous_const))
    have hPm : m.restrict P ≤ ν := Measure.restrict_mono inter_subset_left le_rfl
    have hReadP := hRead.filter_mono hPm.absolutelyContinuous.ae_le
    have hSame : (fun x => H n n x) =ᵐ[m.restrict P] rhs := by
      filter_upwards [hReadP, ae_restrict_mem (μ := m) hP.measurableSet] with x hReadx hx
      have ht : 0 < t x := hx.2
      change H n n x =
        (f x + 3 * (1 - |t x|)^2 * (if 0 < t x then (1 : ℝ) else if t x < 0 then -1 else 0) *
          C O n n x * g n x -
          ∑ i ∈ tangential, ∑ j ∈ tangential,
            (1 - |t x|) * (C O i j x * H i j x + d (C O i j) i x * g j x)) /
          ((1 - |t x|)^3 * C O n n x) at hReadx
      rw [abs_of_pos ht, ite_eq_left ht, mul_one] at hReadx
      exact hReadx.trans (quotient_split tangential (f x) (3 * a x ^ 2 * C O n n x) (g n x)
        (a x) (normal O x) (fun i j => C O i j x) (fun i j => d (C O i j) i x)
        (fun _ j => g j x) (fun i j => H i j x))
    exact ⟨hSame, (memLp_congr_ae hSame).mp ((Lp.memLp (H n n)).mono_measure hPm)⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalNeumannPositiveHalfHasSmoothNormalRecoveryCoefficients
