import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2Mollifier
import KnotHolonomy.ProofExecution20261113.FourCoordinateActualRealMollifierWeakGradient
import KnotHolonomy.ProofExecution20261113.FourCoordinateActualHolderMollifierUniformLimit
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateActualContinuousWeakGradientClassicalC1

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter Function
open scoped _root_.Topology MeasureTheory ContDiff ENNReal NNReal Pointwise BigOperators BoundedContinuousFunction InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B495:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4302f1c299ab_B495_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B495" then
    IO.FS.withFile "B495_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"


private abbrev E4Dual := E4 →L[ℝ] ℝ

private def coordinatesToDerivative (a : Fin 4 → ℝ) : E4Dual :=
  ∑ i : Fin 4, a i • innerSL ℝ (basis i)

private theorem coordinatesToDerivative_apply_basis (a : Fin 4 → ℝ) (j : Fin 4) :
    coordinatesToDerivative a (basis j) = a j := by
  have hBasis : (EuclideanSpace.basisFun (Fin 4) ℝ : Fin 4 → E4) = basis := by
    funext i
    rw [EuclideanSpace.basisFun_apply, basis]
  have hOrthonormal : Orthonormal ℝ basis := hBasis ▸
    (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal
  simp only [coordinatesToDerivative, sum_apply, smul_apply, innerSL_apply_apply,
    orthonormal_iff_ite.mp hOrthonormal, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hij
    simp [hij]
  · simp

private theorem derivative_ext_original_basis (L₁ L₂ : E4Dual)
    (h : ∀ i : Fin 4, L₁ (basis i) = L₂ (basis i)) : L₁ = L₂ := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext
  intro i
  change L₁ (EuclideanSpace.basisFun (Fin 4) ℝ i) =
    L₂ (EuclideanSpace.basisFun (Fin 4) ℝ i)
  simpa only [EuclideanSpace.basisFun_apply, basis] using h i

private theorem norm_coordinatesToDerivative_sub (a b : Fin 4 → ℝ) (B : Fin 4 → ℝ)
    (r : ℝ) (h : ∀ i, ‖a i - b i‖ ≤ B i * r) :
    ‖coordinatesToDerivative a - coordinatesToDerivative b‖ ≤
      (∑ i : Fin 4, B i * ‖innerSL ℝ (basis i)‖) * r := by
  have hSub : coordinatesToDerivative a - coordinatesToDerivative b =
      ∑ i : Fin 4, (a i - b i) • innerSL ℝ (basis i) := by
    unfold coordinatesToDerivative
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul (a i) (b i) (innerSL ℝ (basis i))).symm
  rw [hSub]
  calc
    ‖∑ i : Fin 4, (a i - b i) • innerSL ℝ (basis i)‖ ≤
        ∑ i : Fin 4, ‖(a i - b i) • innerSL ℝ (basis i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, (B i * ‖innerSL ℝ (basis i)‖) * r := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul]
      calc
        ‖a i - b i‖ * ‖innerSL ℝ (basis i)‖ ≤
            (B i * r) * ‖innerSL ℝ (basis i)‖ :=
          mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
        _ = (B i * ‖innerSL ℝ (basis i)‖) * r := mul_right_comm _ _ _
    _ = _ := (Finset.sum_mul _ _ _).symm

run_cmd recordBoundary "ORIGINAL_BASIS_READOUT_AND_OPERATOR_NORM_READY"

theorem original_actual_continuous_weak_gradient_is_classical_c1 :
  let μ : Measure E4 := volume;
  let WD := fun (i : Fin 4) (u v : E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x : E4 => v x * φ x) μ ∧
      Integrable (fun x : E4 => u x * fderiv ℝ φ x (basis i)) μ ∧
      (∫ x : E4, v x * φ x ∂μ) = -(∫ x : E4, u x * fderiv ℝ φ x (basis i) ∂μ);
  ∀ (K : Set E4) (u : E4 → ℝ) (g : Fin 4 → E4 → ℝ),
    IsCompact K → MemLp u 6 μ → Function.support u ⊆ K →
    (∀ i, MemLp (g i) 6 μ ∧ Function.support (g i) ⊆ K ∧ WD i u (g i)) →
    Continuous u → (∀ i, Continuous (g i)) →
    ∀ (A : ℝ) (B : Fin 4 → ℝ), 0 ≤ A → (∀ i, 0 ≤ B i) →
    (∀ x y : E4, ‖u x - u y‖ ≤ A * (dist x y) ^ (1 / 3 : ℝ)) →
    (∀ (i : Fin 4) (x y : E4), ‖g i x - g i y‖ ≤ B i * (dist x y) ^ (1 / 3 : ℝ)) →
    let L := fun x : E4 => ∑ i : Fin 4, (g i x) • (innerSL ℝ (basis i));
    ContDiff ℝ 1 u ∧ (∀ x : E4, HasFDerivAt u (L x) x) ∧
      ∀ (x : E4) (i : Fin 4), fderiv ℝ u x (basis i) = g i x := by
  intro μ WD K u g hK hu huK hg hUCont hGCont A B hA hB hUHolder hGHolder L
  obtain ⟨k, _, hkSmooth, hkBall, _, hkNonneg, hkMass, _⟩ :=
    S4FourCoordinateL2Mollifier.exists_actual_four_coordinate_l2_mollification
  have hkPos : ∀ z : E4, 0 ≤ k z := fun z => (hkNonneg z).1
  let M (ε : ℝ) (f : E4 → ℝ) (x : E4) : ℝ :=
    ∫ z : E4, k z • f (x - ε • z) ∂μ
  have hSmooth (ε : ℝ) (hε : 0 < ε) :
      ContDiff ℝ ∞ (M ε u) ∧
        (∀ i, ContDiff ℝ ∞ (M ε (g i))) ∧
        ∀ x i, fderiv ℝ (M ε u) x (basis i) = M ε (g i) x :=
    FourCoordinateActualRealMollifierWeakGradient.original_actual_real_mollification_commutes_with_all_weak_gradient_coordinates
      k hkSmooth hkBall.le hkPos hkMass K u g hK hu huK hg ε hε
  have hUUniform : TendstoUniformly (fun ε => M ε u) u (𝓝[>] (0 : ℝ)) :=
    (FourCoordinateActualHolderMollifierUniformLimit.original_same_holder_field_mollifier_uniform_limit
      k hkSmooth hkBall.le hkPos hkMass u hUCont A hA hUHolder).2
  have hGError (i : Fin 4) (ε : ℝ) (x : E4) :
      ‖M ε (g i) x - g i x‖ ≤ B i * |ε| ^ (1 / 3 : ℝ) :=
    (FourCoordinateActualHolderMollifierUniformLimit.original_same_holder_field_mollifier_uniform_limit
      k hkSmooth hkBall.le hkPos hkMass (g i) (hGCont i) (B i) (hB i) (hGHolder i)).1 ε x
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hScaleZero : Tendsto ε atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hScale : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hScaleZero, Eventually.of_forall hε⟩
  let D (n : ℕ) (x : E4) : E4Dual :=
    coordinatesToDerivative (fun i => M (ε n) (g i) x)
  have hD (n : ℕ) (x : E4) : HasFDerivAt (M (ε n) u) (D n x) x := by
    have hSmoothNow := hSmooth (ε n) (hε n)
    have hEq : fderiv ℝ (M (ε n) u) x = D n x := by
      apply derivative_ext_original_basis
      intro i
      rw [show D n x (basis i) = M (ε n) (g i) x from
        coordinatesToDerivative_apply_basis _ _]
      exact hSmoothNow.2.2 x i
    rw [← hEq]
    exact (hSmoothNow.1.differentiable (by simp) x).hasFDerivAt
  let C : ℝ := ∑ i : Fin 4, B i * ‖innerSL ℝ (basis i)‖
  have hDNorm (n : ℕ) (x : E4) :
      ‖D n x - L x‖ ≤ C * |ε n| ^ (1 / 3 : ℝ) :=
    norm_coordinatesToDerivative_sub _ _ B _ (fun i => hGError i (ε n) x)
  have hPowerCont : Continuous (fun r : ℝ => C * |r| ^ (1 / 3 : ℝ)) :=
    continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).comp continuous_abs)
  have hPower : Tendsto (fun n : ℕ => C * |ε n| ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    have hLimit := (hPowerCont.continuousAt (x := 0)).tendsto.comp hScaleZero
    change Tendsto (fun n : ℕ => C * |ε n| ^ (1 / 3 : ℝ)) atTop
      (𝓝 (C * |(0 : ℝ)| ^ (1 / 3 : ℝ))) at hLimit
    rw [abs_zero, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), mul_zero] at hLimit
    exact hLimit
  have hDUniform : TendstoUniformly D L atTop := by
    apply Metric.tendstoUniformly_iff.2
    intro δ hδ
    filter_upwards [(tendsto_order.1 hPower).2 δ hδ] with n hn x
    rw [dist_comm, dist_eq_norm]
    exact (hDNorm n x).trans_lt hn
  have hDiff (x : E4) : HasFDerivAt u (L x) x :=
    hasFDerivAt_of_tendstoUniformly hDUniform hD
      (fun y => (hUUniform.tendsto_at y).comp hScale) x
  have hFderiv : fderiv ℝ u = L := funext fun x => (hDiff x).fderiv
  have hL : Continuous L := by
    exact continuous_finsetSum _ fun i _ => (hGCont i).smul continuous_const
  refine ⟨contDiff_one_iff_fderiv.2 ⟨fun x => (hDiff x).differentiableAt, ?_⟩, hDiff, ?_⟩
  · rw [hFderiv]
    exact hL
  · intro x i
    rw [hFderiv]
    exact coordinatesToDerivative_apply_basis (fun j => g j x) i

run_cmd recordBoundary "ACTUAL_UNIFORM_DERIVATIVE_AND_CLASSICAL_C1_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateActualContinuousWeakGradientClassicalC1
