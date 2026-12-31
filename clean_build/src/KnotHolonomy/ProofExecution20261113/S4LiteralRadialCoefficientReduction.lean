import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open Set Function Filter MeasureTheory KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped Interval BigOperators Pointwise ContDiff InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4LiteralRadialCoefficientReduction

private def recordBoundary (stage : String) : IO Unit := do
  IO.eprintln s!"B695:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private abbrev Coord := E4 × E4
private abbrev Fiber := EuclideanSpace ℂ (Fin 8)
private abbrev Op := Fiber →L[ℂ] Fiber

private def frameVector (i : Fin 4) : Coord := (S4StereographicMetric.basis i, 0)

private def directional (i : Fin 4) (Q : Coord → Op) (z : Coord) : Op :=
  fderiv ℝ Q z (frameVector i)

private def covariant (A : Fin 4 → Coord → Op) (i : Fin 4) (Q : Coord → Op) (z : Coord) : Op :=
  directional i Q z + A i z * Q z

private def starReal : Op →L[ℝ] Op := (starL' ℝ : Op ≃L[ℝ] Op).toContinuousLinearMap

private theorem op_mul_smul (P Q : Op) (a : ℝ) : P * (a • Q) = a • (P * Q) := by
  apply ContinuousLinearMap.ext
  intro v
  change P (a • Q v) = a • P (Q v)
  exact P.map_smul_of_tower a (Q v)

private theorem directional_smooth {Ω : Set Coord} (hΩ : IsOpen Ω) {Q : Coord → Op}
    (hQ : ContDiffOn ℝ ∞ Q Ω) (i : Fin 4) : ContDiffOn ℝ ∞ (directional i Q) Ω :=
  (hQ.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const

private theorem directional_add {f g : Coord → Op} {z : Coord} (i : Fin 4)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    directional i (fun w => f w + g w) z = directional i f z + directional i g z := by
  change (fderiv ℝ (f + g) z) (frameVector i) = _
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

private theorem directional_mul {f g : Coord → Op} {z : Coord} (i : Fin 4)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    directional i (fun w => f w * g w) z = f z * directional i g z + directional i f z * g z := by
  unfold directional
  rw [fderiv_fun_mul' hf hg]
  rfl

private theorem directional_congr {Ω : Set Coord} (hΩ : IsOpen Ω) {f g : Coord → Op}
    (h : EqOn f g Ω) {z : Coord} (hz : z ∈ Ω) (i : Fin 4) :
    directional i f z = directional i g z := by
  have hNear : ∀ᶠ w in 𝓝 z, w ∈ Ω := hΩ.mem_nhds hz
  have he : f =ᶠ[𝓝 z] g := hNear.mono fun _ hw => h hw
  exact DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) (frameVector i)

private theorem covariant_congr {Ω : Set Coord} (hΩ : IsOpen Ω)
    (A : Fin 4 → Coord → Op) {f g : Coord → Op} (h : EqOn f g Ω) {z : Coord}
    (hz : z ∈ Ω) (i : Fin 4) : covariant A i f z = covariant A i g z := by
  unfold covariant
  rw [directional_congr hΩ h hz, h hz]

private theorem zero_real_smul (P : Op) : (0 : ℝ) • P = 0 := zero_smul ℝ P

private theorem real_smul_zero (a : ℝ) : a • (0 : Op) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change a • (0 : Fiber) = 0
  exact smul_zero (A := Fiber) a

private theorem smul_id_sub (s t : ℝ) : (s - t) • (1 : Op) =
    s • (1 : Op) - t • (1 : Op) := sub_smul s t (1 : Op)

private theorem sum_smul_id {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    (∑ i, s i • (1 : Op)) = (∑ i, s i) • (1 : Op) := by
  let m : ℝ →L[ℝ] Op := ContinuousLinearMap.toSpanSingleton ℝ (1 : Op)
  exact (map_sum m s Finset.univ).symm

private def scalarDerivative (i : Fin 4) (a : Coord → ℝ) (z : Coord) : ℝ :=
  fderiv ℝ a z (frameVector i)

private def operatorForm (A : Fin 4 → Coord → Op)
    (g : Fin 4 → Fin 4 → Coord → ℝ) (LC : Fin 4 → Fin 4 → Fin 4 → Coord → ℝ)
    (V f : Coord → Op) (z : Coord) : Op :=
  -(∑ i : Fin 4, ∑ j : Fin 4, g i j z •
    (covariant A i (covariant A j f) z -
      ∑ k : Fin 4, LC k i j z • covariant A k f z)) + V z * f z

private def scalarTerm (a : Coord → ℝ) (LC : Fin 4 → Fin 4 → Fin 4 → Coord → ℝ)
    (i j : Fin 4) (z : Coord) : ℝ :=
  scalarDerivative i (scalarDerivative j a) z -
    ∑ k : Fin 4, LC k i j z * scalarDerivative k a z

private def linearTerm (A : Fin 4 → Coord → Op) (a : Coord → ℝ)
    (LC : Fin 4 → Fin 4 → Fin 4 → Coord → ℝ) (i j : Fin 4) (z : Coord) : Op :=
  directional i (A j) z + ((a z)⁻¹ * scalarDerivative i a z) • A j z +
    ((a z)⁻¹ * scalarDerivative j a z) • A i z -
      ∑ k : Fin 4, LC k i j z • A k z

private def amplitudeField (a : Coord → ℝ) (z : Coord) : Op := a z • (1 : Op)

private theorem directional_smul {a : Coord → ℝ} {Q : Coord → Op} {z : Coord}
    (ha : DifferentiableAt ℝ a z) (hQ : DifferentiableAt ℝ Q z) (i : Fin 4) :
    directional i (fun w => a w • Q w) z =
      a z • directional i Q z + scalarDerivative i a z • Q z := by
  unfold directional scalarDerivative
  rw [fderiv_fun_smul ha hQ]
  rfl

private theorem directional_amplitude {a : Coord → ℝ} {z : Coord}
    (ha : DifferentiableAt ℝ a z) (i : Fin 4) :
    directional i (amplitudeField a) z = scalarDerivative i a z • (1 : Op) := by
  exact DFunLike.congr_fun (ha.hasFDerivAt.smul_const (1 : Op)).fderiv (frameVector i)

private theorem scalar_derivative_smooth {Ω : Set Coord} (hΩ : IsOpen Ω)
    {a : Coord → ℝ} (ha : ContDiffOn ℝ ∞ a Ω) (i : Fin 4) :
    ContDiffOn ℝ ∞ (scalarDerivative i a) Ω :=
  (ha.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const

private theorem operator_congr {Ω : Set Coord} (hΩ : IsOpen Ω)
    (A : Fin 4 → Coord → Op) (g : Fin 4 → Fin 4 → Coord → ℝ)
    (LC : Fin 4 → Fin 4 → Fin 4 → Coord → ℝ) (V : Coord → Op)
    {f F : Coord → Op} (h : EqOn f F Ω) {z : Coord} (hz : z ∈ Ω) :
    operatorForm A g LC V f z = operatorForm A g LC V F z := by
  have hFirst (i : Fin 4) : EqOn (covariant A i f) (covariant A i F) Ω :=
    fun _ hw => covariant_congr hΩ A h hw i
  have hSecond (i j : Fin 4) :
      covariant A i (covariant A j f) z = covariant A i (covariant A j F) z :=
    covariant_congr hΩ A (hFirst j) hz i
  simp only [operatorForm, h hz, hSecond, fun i => hFirst i hz]

private theorem amplitude_first {Ω : Set Coord} (hΩ : IsOpen Ω)
    {A : Fin 4 → Coord → Op} {a : Coord → ℝ} (ha : ContDiffOn ℝ ∞ a Ω)
    (j : Fin 4) : EqOn (covariant A j (amplitudeField a))
      (fun w => scalarDerivative j a w • (1 : Op) + a w • A j w) Ω := by
  intro w hw
  unfold covariant
  rw [directional_amplitude ((ha.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)) j]
  rw [amplitudeField, op_mul_smul, mul_one]

private theorem amplitude_second {Ω : Set Coord} (hΩ : IsOpen Ω)
    {A : Fin 4 → Coord → Op} {a : Coord → ℝ}
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (i j : Fin 4) {z : Coord} (hz : z ∈ Ω) :
    covariant A i (covariant A j (amplitudeField a)) z =
      scalarDerivative i (scalarDerivative j a) z • (1 : Op) +
      (a z • directional i (A j) z + scalarDerivative i a z • A j z) +
      (scalarDerivative j a z • A i z + a z • (A i z * A j z)) := by
  rw [covariant_congr hΩ A (amplitude_first (A := A) hΩ ha j) hz i]
  have haAt : DifferentiableAt ℝ a z :=
    (ha.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hAAt : DifferentiableAt ℝ (A j) z :=
    ((hA j).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hda : DifferentiableAt ℝ (scalarDerivative j a) z :=
    ((scalar_derivative_smooth hΩ ha j).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hleft : DifferentiableAt ℝ (amplitudeField (scalarDerivative j a)) z :=
    hda.smul (differentiableAt_const _)
  have hright := haAt.smul hAAt
  unfold covariant
  rw [show directional i (fun w => scalarDerivative j a w • (1 : Op) + a w • A j w) z =
        directional i (amplitudeField (scalarDerivative j a)) z +
          directional i (fun w => a w • A j w) z from directional_add i hleft hright]
  rw [directional_amplitude hda i, directional_smul haAt hAAt i]
  simp only [mul_add, op_mul_smul, mul_one]

private theorem diagonal_coeff_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : Fin 4 → Fin 4 → E) :
    (∑ i : Fin 4, ∑ j : Fin 4, (if i = j then (1 : ℝ) else 0) • T i j) =
      ∑ i : Fin 4, T i i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hij : i ≠ j := Ne.symm hji
    simp only [ite_eq_right hij, zero_smul]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private theorem interval_id_half : (∫ t in (0 : ℝ)..1, t) = (1 / 2 : ℝ) := by
  have hLeft : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have hRight : IntervalIntegrable (fun t : ℝ => 1 - t) volume 0 1 :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  have hReflection : (∫ t in (0 : ℝ)..1, 1 - t) = (∫ t in (0 : ℝ)..1, t) := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) (fun t : ℝ => t) 1)
  have hOne : (∫ t in (0 : ℝ)..1, (t + (1 - t))) = 1 := by
    have hEq : (fun t : ℝ => t + (1 - t)) = fun _ => 1 := by
      funext t; ring
    rw [hEq, intervalIntegral.integral_const]
    norm_num
  rw [intervalIntegral.integral_add hLeft hRight, hReflection] at hOne
  linarith

run_cmd recordBoundary "LOCAL_DIRECTIONAL_CALCULUS_AND_SAME_INTERVAL_HALF"

private theorem amplitude_row {Ω : Set Coord} (hΩ : IsOpen Ω)
    (A : Fin 4 → Coord → Op) (a : Coord → ℝ)
    (LC : Fin 4 → Fin 4 → Fin 4 → Coord → ℝ)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    (i j : Fin 4) {z : Coord} (hz : z ∈ Ω) (ha0 : a z ≠ 0) :
    (a z)⁻¹ • (covariant A i (covariant A j (amplitudeField a)) z -
      ∑ k : Fin 4, LC k i j z • covariant A k (amplitudeField a) z) =
      ((a z)⁻¹ * scalarTerm a LC i j z) • (1 : Op) +
        linearTerm A a LC i j z + A i z * A j z := by
  have hLC : (∑ k : Fin 4, LC k i j z • covariant A k (amplitudeField a) z) =
      (∑ k : Fin 4, LC k i j z * scalarDerivative k a z) • (1 : Op) +
        a z • (∑ k : Fin 4, LC k i j z • A k z) := by
    calc
      _ = ∑ k : Fin 4, ((LC k i j z * scalarDerivative k a z) • (1 : Op) +
            a z • (LC k i j z • A k z)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [amplitude_first (A := A) hΩ ha k hz, smul_add, smul_smul,
          smul_comm (LC k i j z) (a z)]
      _ = _ := by rw [Finset.sum_add_distrib, sum_smul_id, Finset.smul_sum]
  rw [amplitude_second hΩ hA ha i j hz, hLC]
  unfold scalarTerm linearTerm
  simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ ha0, one_smul, mul_sub, smul_id_sub]
  abel

private theorem amplitude_operator {Ω : Set Coord} (hΩ : IsOpen Ω)
    (A : Fin 4 → Coord → Op) (a : Coord → ℝ)
    (g : Fin 4 → Fin 4 → Coord → ℝ) (LC : Fin 4 → Fin 4 → Fin 4 → Coord → ℝ)
    (V : Coord → Op) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) Ω) (ha : ContDiffOn ℝ ∞ a Ω)
    {z : Coord} (hz : z ∈ Ω) (ha0 : a z ≠ 0) :
    -((a z)⁻¹ • operatorForm A g LC V (amplitudeField a) z) =
      ((a z)⁻¹ * (∑ i : Fin 4, ∑ j : Fin 4, g i j z * scalarTerm a LC i j z)) • (1 : Op) +
      (∑ i : Fin 4, ∑ j : Fin 4, g i j z • linearTerm A a LC i j z) +
      (∑ i : Fin 4, ∑ j : Fin 4, g i j z • (A i z * A j z)) - V z := by
  let T (i j : Fin 4) := covariant A i (covariant A j (amplitudeField a)) z -
      ∑ k : Fin 4, LC k i j z • covariant A k (amplitudeField a) z
  let C (i j : Fin 4) := ((a z)⁻¹ * scalarTerm a LC i j z) • (1 : Op) +
      linearTerm A a LC i j z + A i z * A j z
  have hC (i j : Fin 4) : (a z)⁻¹ • T i j = C i j :=
    amplitude_row hΩ A a LC hA ha i j hz ha0
  have hSum : (a z)⁻¹ • (∑ i : Fin 4, ∑ j : Fin 4, g i j z • T i j) =
      ∑ i : Fin 4, ∑ j : Fin 4, g i j z • C i j := by
    simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_comm (a z)⁻¹ (g i j z), hC]
  have hSplit : (∑ i : Fin 4, ∑ j : Fin 4, g i j z • C i j) =
      ((a z)⁻¹ * (∑ i : Fin 4, ∑ j : Fin 4, g i j z * scalarTerm a LC i j z)) • (1 : Op) +
      (∑ i : Fin 4, ∑ j : Fin 4, g i j z • linearTerm A a LC i j z) +
      (∑ i : Fin 4, ∑ j : Fin 4, g i j z • (A i z * A j z)) := by
    have hReorder (i j : Fin 4) : g i j z * ((a z)⁻¹ * scalarTerm a LC i j z) =
        (a z)⁻¹ * (g i j z * scalarTerm a LC i j z) := by ring
    simp only [C, smul_add, smul_smul, Finset.sum_add_distrib, hReorder, Finset.mul_sum]
    simp only [sum_smul_id]
  change -((a z)⁻¹ • (-(∑ i : Fin 4, ∑ j : Fin 4, g i j z • T i j) +
    V z * (a z • (1 : Op)))) = _
  rw [smul_add, smul_neg, hSum, hSplit, op_mul_smul, mul_one, smul_smul,
    inv_mul_cancel₀ ha0, one_smul]
  abel

private theorem operator_center {Ω : Set Coord} (hΩ : IsOpen Ω)
    (A : Fin 4 → Coord → Op) (g : Fin 4 → Fin 4 → Coord → ℝ)
    (LC : Fin 4 → Fin 4 → Fin 4 → Coord → ℝ) (V H : Coord → Op)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    {z : Coord} (hz : z ∈ Ω) (hG : ∀ i j, g i j z = if i = j then 1 else 0)
    (hLC : ∀ k i j, LC k i j z = 0) (hAz : ∀ i, A i z = 0)
    (hTrace : (∑ i : Fin 4, directional i (A i) z) = 0) :
    operatorForm A g LC V H z =
      -(∑ i : Fin 4, directional i (directional i H) z) + V z * H z := by
  have diffAt {Q : Coord → Op} (hQ : ContDiffOn ℝ ∞ Q Ω) : DifferentiableAt ℝ Q z :=
    (hQ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have h2 (i j : Fin 4) : covariant A i (covariant A j H) z =
      directional i (directional j H) z + directional i (A j) z * H z := by
    unfold covariant
    rw [directional_add i (diffAt (directional_smooth hΩ hH j)) (diffAt ((hA j).mul hH)),
      directional_mul i (diffAt (hA j)) (diffAt hH)]
    simp only [hAz, zero_mul, zero_add, add_zero]
  have hSum : (∑ i : Fin 4, ∑ j : Fin 4, g i j z •
      (covariant A i (covariant A j H) z - ∑ k : Fin 4, LC k i j z • covariant A k H z)) =
      ∑ i : Fin 4, directional i (directional i H) z := by
    simp only [hG, hLC, zero_real_smul, Finset.sum_const_zero, sub_zero, h2]
    rw [diagonal_coeff_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hTrace, zero_mul, add_zero]
  unfold operatorForm
  rw [hSum]

run_cmd recordBoundary "EXACT_AMPLITUDE_OPERATOR_AND_CENTER_CONTRACTION"

set_option linter.unusedTactic false in
theorem the_actual_normal_operator_reduces_the_same_first_and_second_radial_coefficients :
  let Z := E4 × E4;
  let F₈ := EuclideanSpace ℂ (Fin 8);
  let M := F₈ →L[ℂ] F₈;
  let d := fun (i : Fin 4) (f : Z → M) (z : Z) =>
    fderiv ℝ f z (S4StereographicMetric.basis i, (0 : E4));
  let dR := fun (i : Fin 4) (f : Z → ℝ) (z : Z) =>
    fderiv ℝ f z (S4StereographicMetric.basis i, (0 : E4));
  ∀ (r : ℝ) (Y : Set E4), 0 < r → IsOpen Y →
  let Ω := Metric.ball (0 : E4) r ×ˢ Y;
  ∀ (R : Z → M) (a : Z → ℝ) (A : Fin 4 → Z → M)
    (gInv : Fin 4 → Fin 4 → Z → ℝ) (LC : Fin 4 → Fin 4 → Fin 4 → Z → ℝ) (V : Z → M)
    (Pnorm : (Z → M) → Z → M) (U : ℕ → Z → M),
    ContDiffOn ℝ ∞ R Ω → ContDiffOn ℝ ∞ a Ω →
    (∀ i, ContDiffOn ℝ ∞ (A i) Ω) →
    (∀ z ∈ Ω, a z ≠ 0 ∧ (R z).adjoint * R z = (1 : M) ∧ R z * (R z).adjoint = (1 : M)) →
    (∀ y ∈ Y, a (0,y) = 1 ∧ (∀ i, dR i a (0,y) = 0) ∧
      (∑ i : Fin 4, dR i (dR i a) (0,y)) = 2 ∧
      (∀ i j, gInv i j (0,y) = if i = j then 1 else 0) ∧
      (∀ k i j, LC k i j (0,y) = 0) ∧
      (∀ i, A i (0,y) = (0 : M)) ∧ (∑ i : Fin 4, d i (A i) (0,y)) = 0) →
    (∀ j, ContDiffOn ℝ ∞ (U j) Ω) →
    (∀ f g : Z → M, EqOn f g Ω → EqOn (Pnorm f) (Pnorm g) Ω) →
  let nabla := fun (i : Fin 4) (f : Z → M) (z : Z) => d i f z + A i z * f z;
  let P := fun (f : Z → M) (z : Z) =>
    -(∑ i : Fin 4, ∑ j : Fin 4, gInv i j z •
      (nabla i (nabla j f) z - ∑ k : Fin 4, LC k i j z • nabla k f z)) + V z * f z;
    (∀ f : Z → M, ContDiffOn ℝ ∞ f Ω → ∀ z ∈ Ω,
      (R z).adjoint * Pnorm (fun w => R w * f w) z = P f z) →
    (∀ z : Z, U 0 z = a z • R z) →
    (∀ (j : ℕ) (z : Z), U (j+1) z = a z • (R z * (-∫ s in (0 : ℝ)..1, (s ^ j) •
      ((R (s • z.1,z.2)).adjoint *
        (((a (s • z.1,z.2))⁻¹ : ℝ) • Pnorm (U j) (s • z.1,z.2)))))) →
  let W := fun (j : ℕ) (z : Z) => (R z).adjoint * U j z;
  let q := fun z : Z => (a z)⁻¹ *
    (∑ i : Fin 4, ∑ j : Fin 4, gInv i j z *
      (dR i (dR j a) z - ∑ k : Fin 4, LC k i j z * dR k a z));
  let L := fun z : Z =>
    (∑ i : Fin 4, ∑ j : Fin 4, gInv i j z •
      (d i (A j) z + ((a z)⁻¹ * dR i a z) • A j z + ((a z)⁻¹ * dR j a z) • A i z -
        ∑ k : Fin 4, LC k i j z • A k z));
  let Q := fun z : Z => ∑ i : Fin 4, ∑ j : Fin 4, gInv i j z • (A i z * A j z);
  let f := fun z : Z => q z • (1 : M) + L z + Q z - V z;
    (∀ z ∈ Ω, W 0 z = a z • (1 : M) ∧
      W 1 z = a z • ∫ s in (0 : ℝ)..1, f (s • z.1,z.2)) ∧
    (∀ y ∈ Y, q (0,y) = 2 ∧ L (0,y) = (0 : M) ∧
      W 1 (0,y) = (2 : ℝ) • (1 : M) - V (0,y) ∧
      W 2 (0,y) = (1/2 : ℝ) • (∑ i : Fin 4, d i (d i (W 1)) (0,y)) -
        (1/2 : ℝ) • (V (0,y) * W 1 (0,y))) := by
  intro Z F₈ M d dR r Y hr hY Ω R a A gInv LC V Pnorm U hR ha hA hUn hCenter hU hLocal
    nabla P hConjugate hU0 hRec W q L Q f
  have hΩ : IsOpen Ω := Metric.isOpen_ball.prod hY
  have hLeft (z : Z) (hz : z ∈ Ω) : star (R z) * R z = 1 := (hUn z hz).2.1
  have hRight (z : Z) (hz : z ∈ Ω) : R z * star (R z) = 1 := (hUn z hz).2.2
  have hW (j : ℕ) : ContDiffOn ℝ ∞ (W j) Ω :=
    (starReal.contDiff.comp_contDiffOn hR).mul (hU j)
  have hRU (j : ℕ) : EqOn (fun w => R w * W j w) (U j) Ω := by
    intro w hw
    change R w * (star (R w) * U j w) = U j w
    rw [← mul_assoc, hRight w hw, one_mul]
  have hP (j : ℕ) (w : Z) (hw : w ∈ Ω) : star (R w) * Pnorm (U j) w = P (W j) w := by
    have h := hConjugate (W j) (hW j) w hw
    rw [hLocal _ _ (hRU j) hw] at h
    exact h
  have hW0 (z : Z) (hz : z ∈ Ω) : W 0 z = a z • (1 : M) := by
    change star (R z) * U 0 z = _
    rw [hU0 z, op_mul_smul, hLeft z hz]
  have hRay (z : Z) (hz : z ∈ Ω) (s : ℝ) (hs : s ∈ [[(0 : ℝ), 1]]) :
      (s • z.1,z.2) ∈ Ω := by
    rw [uIcc_of_le zero_le_one] at hs
    refine ⟨Metric.mem_ball.mpr ?_, hz.2⟩
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    have hn : ‖z.1‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz.1
    have hsNorm : s * ‖z.1‖ ≤ ‖z.1‖ := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg z.1))
    exact hsNorm.trans_lt hn
  have hWRec (j : ℕ) (z : Z) (hz : z ∈ Ω) :
      W (j+1) z = a z • (-∫ s in (0 : ℝ)..1, (s ^ j) •
        (((a (s • z.1,z.2))⁻¹ : ℝ) • P (W j) (s • z.1,z.2))) := by
    change star (R z) * U (j+1) z = _
    rw [hRec j z, op_mul_smul, ← mul_assoc, hLeft z hz, one_mul]
    apply congrArg (fun t : M => a z • (-t))
    apply intervalIntegral.integral_congr
    intro s hs
    let w : Z := (s • z.1,z.2)
    change (s ^ j) • (star (R w) * ((a w)⁻¹ • Pnorm (U j) w)) =
      (s ^ j) • ((a w)⁻¹ • P (W j) w)
    rw [op_mul_smul, hP j w (hRay z hz s hs)]
  have hW1 (z : Z) (hz : z ∈ Ω) :
      W 1 z = a z • ∫ s in (0 : ℝ)..1, f (s • z.1,z.2) := by
    rw [hWRec 0 z hz, ← intervalIntegral.integral_neg]
    apply congrArg (fun t : M => a z • t)
    apply intervalIntegral.integral_congr
    intro s hs
    let w : Z := (s • z.1,z.2)
    have hw : w ∈ Ω := hRay z hz s hs
    have hEq : EqOn (W 0) (amplitudeField a) Ω := fun z hz => hW0 z hz
    have hP0 : P (W 0) w = operatorForm A gInv LC V (amplitudeField a) w :=
      operator_congr hΩ A gInv LC V hEq hw
    change -((s ^ (0 : ℕ)) • ((a w)⁻¹ • P (W 0) w)) = f w
    rw [pow_zero, one_smul, hP0]
    exact amplitude_operator hΩ A a gInv LC V hA ha hw (hUn w hw).1
  run_tac do liftM (recordBoundary "SAME_U_RECURRENCE_CONJUGATED_ON_ALL_NORMAL_RAYS")
  refine ⟨fun z hz => ⟨hW0 z hz, hW1 z hz⟩, ?_⟩
  intro y hy
  let z₀ : Z := (0,y)
  have hz₀ : z₀ ∈ Ω := ⟨Metric.mem_ball_self hr, hy⟩
  obtain ⟨ha0, _, hDa, hG, hLC, hA0, hATrace⟩ := hCenter y hy
  have ha0' : a z₀ = 1 := ha0
  have hq : q z₀ = 2 := by
    have hDiag := diagonal_coeff_sum (E := ℝ) (fun i j => dR i (dR j a) z₀)
    simp only [smul_eq_mul] at hDiag
    have hLC0 (k i j : Fin 4) : LC k i j z₀ = 0 := hLC k i j
    have hG0 (i j : Fin 4) : gInv i j z₀ = if i = j then 1 else 0 := hG i j
    simp only [q, ha0', inv_one, one_mul, hLC0, zero_mul, Finset.sum_const_zero,
      sub_zero, hG0, hDiag]
    exact hDa
  have hZeroSmul (c : ℝ) : c • (0 : M) = 0 := real_smul_zero c
  have hL : L z₀ = (0 : M) := by
    have hA0' (i : Fin 4) : A i z₀ = 0 := hA0 i
    have hG0 (i j : Fin 4) : gInv i j z₀ = if i = j then 1 else 0 := hG i j
    have hTerms (i j : Fin 4) :
        d i (A j) z₀ + ((a z₀)⁻¹ * dR i a z₀) • A j z₀ +
          ((a z₀)⁻¹ * dR j a z₀) • A i z₀ -
            ∑ k : Fin 4, LC k i j z₀ • A k z₀ = d i (A j) z₀ := by
      simp only [hA0', hZeroSmul, add_zero, Finset.sum_const_zero, sub_zero]
    simp only [L, hG0, hTerms]
    rw [diagonal_coeff_sum]
    exact hATrace
  have hQ : Q z₀ = (0 : M) := by
    have hA0' (i : Fin 4) : A i z₀ = 0 := hA0 i
    change (∑ i : Fin 4, ∑ j : Fin 4, gInv i j z₀ • (A i z₀ * A j z₀)) = 0
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [hA0' i, zero_mul]
    exact hZeroSmul _
  have hRay0 (s : ℝ) : (s • z₀.1, z₀.2) = z₀ := by simp [z₀]
  have hW1c : W 1 z₀ = (2 : ℝ) • (1 : M) - V z₀ := by
    rw [hW1 z₀ hz₀]
    simp only [hRay0, intervalIntegral.integral_const, sub_zero, one_smul, ha0',
      f, hq, hL, hQ, add_zero]
  have hPW1 : P (W 1) z₀ = -(∑ i : Fin 4, d i (d i (W 1)) z₀) + V z₀ * W 1 z₀ :=
    operator_center hΩ A gInv LC V (W 1) hA (hW 1) hz₀ hG hLC hA0 hATrace
  have hW2 : W 2 z₀ = (1/2 : ℝ) • (∑ i : Fin 4, d i (d i (W 1)) z₀) -
      (1/2 : ℝ) • (V z₀ * W 1 z₀) := by
    calc
      _ = a z₀ • (-∫ s in (0 : ℝ)..1, (s ^ (1 : ℕ)) •
          (((a (s • z₀.1,z₀.2))⁻¹ : ℝ) • P (W 1) (s • z₀.1,z₀.2))) := hWRec 1 z₀ hz₀
      _ = -((1 / 2 : ℝ) • P (W 1) z₀) := by
        simp only [hRay0, pow_one, ha0', inv_one, one_smul,
          intervalIntegral.integral_smul_const, interval_id_half]
      _ = _ := by
        rw [hPW1, smul_add, smul_neg, neg_add, neg_neg, sub_eq_add_neg]
  exact ⟨hq, hL, hW1c, hW2⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4LiteralRadialCoefficientReduction
