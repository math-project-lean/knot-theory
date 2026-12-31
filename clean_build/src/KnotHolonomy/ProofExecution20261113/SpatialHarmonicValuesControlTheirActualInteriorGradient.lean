import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SpatialHarmonicValuesControlTheirActualInteriorGradient

def ExpectedWholeB2410 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let μ := (volume : Measure E)
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := fun (i : Fin 3) (f : E → ℝ) (x : E) => fderiv ℝ f x (basis i)
  let gradSq := fun (f : E → ℝ) (x : E) => ∑ i : Fin 3, (D i f x) ^ 2
  ∀ (O : Set E), IsOpen O → IsCompact (closure O) →
    ∀ (u χ : E → ℝ), ContDiff ℝ ∞ u → ContDiff ℝ ∞ χ →
      HasCompactSupport χ → tsupport χ ⊆ O →
      (∀ x ∈ O, (∑ i : Fin 3, D i (D i u) x) = 0) →
      (∫ x, (χ x) ^ 2 * gradSq u x ∂μ) =
        -(∫ x, ∑ i : Fin 3, 2 * χ x * u x * D i χ x * D i u x ∂μ) ∧
      (∫ x, (χ x) ^ 2 * gradSq u x ∂μ) ≤
        4 * (∫ x, (u x) ^ 2 * gradSq χ x ∂μ) ∧
      ∀ (A : Set E), MeasurableSet A → (∀ x ∈ A, χ x = 1) →
        ∀ B : ℝ, 0 ≤ B → (∀ x ∈ O, gradSq χ x ≤ B) →
          (∫ x in A, gradSq u x ∂μ) ≤ 4 * B * (∫ x in O, (u x) ^ 2 ∂μ)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def axis (i : Fin 3) : E3 := EuclideanSpace.basisFun (Fin 3) ℝ i

private def direction (i : Fin 3) (f : E3 → ℝ) (x : E3) : ℝ :=
  fderiv ℝ f x (axis i)

private def gradientSquare (f : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i : Fin 3, (direction i f x) ^ 2

private theorem smooth_direction (i : Fin 3) {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (direction i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem compact_square {f : E3 → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => (f x) ^ 2) := by
  apply HasCompactSupport.of_support_subset_isCompact hf
  intro x hx
  apply subset_tsupport
  change f x ≠ 0
  intro h
  exact hx (by simp [h])

private theorem direction_cutoff_test (u χ : E3 → ℝ)
    (hu : ContDiff ℝ ∞ u) (hχ : ContDiff ℝ ∞ χ) (i : Fin 3) (x : E3) :
    direction i (fun z => (χ z) ^ 2 * u z) x =
      (χ x) ^ 2 * direction i u x + 2 * χ x * u x * direction i χ x := by
  have huDiff : DifferentiableAt ℝ u x := hu.differentiable (by simp) x
  have hχDiff : DifferentiableAt ℝ χ x := hχ.differentiable (by simp) x
  have hχSqDiff : DifferentiableAt ℝ (fun z => (χ z) ^ 2) x := hχDiff.pow 2
  have hMul : fderiv ℝ (fun z => (χ z) ^ 2 * u z) x =
      (χ x) ^ 2 • fderiv ℝ u x + u x • fderiv ℝ (fun z => (χ z) ^ 2) x :=
    fderiv_fun_mul hχSqDiff huDiff
  have hPow : fderiv ℝ (fun z => (χ z) ^ 2) x = (2 • χ x ^ (2 - 1)) • fderiv ℝ χ x :=
    fderiv_fun_pow 2 hχDiff
  unfold direction
  rw [hMul, hPow]
  norm_num [add_apply, smul_apply, smul_eq_mul, two_nsmul]
  ring

/-- The compactly supported cutoff test gives the local harmonic Green identity
and the resulting interior gradient estimate for the same function. -/
theorem the_spatial_harmonic_values_control_their_actual_interior_gradient : ExpectedWholeB2410 := by
  classical
  intro O hO hClosure u χ hu hχ hχSupport hχIn hHarmonic
  let energyTerm (i : Fin 3) (x : E3) := (χ x) ^ 2 * (direction i u x) ^ 2
  let crossTerm (i : Fin 3) (x : E3) := 2 * χ x * u x * direction i χ x * direction i u x
  let cutoffTerm (i : Fin 3) (x : E3) := (u x) ^ 2 * (direction i χ x) ^ 2
  let test (x : E3) := (χ x) ^ 2 * u x
  let laplaceTerm (i : Fin 3) (x : E3) := test x * direction i (direction i u) x
  let energy (x : E3) := (χ x) ^ 2 * gradientSquare u x
  let cross (x : E3) := ∑ i : Fin 3, crossTerm i x
  let cutoffEnergy (x : E3) := (u x) ^ 2 * gradientSquare χ x
  have hχOff (x : E3) (hx : x ∉ O) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport (f := χ) (fun hs => hx (hχIn hs))
  have hDχOff (x : E3) (hx : x ∉ O) (i : Fin 3) : direction i χ x = 0 := by
    unfold direction
    rw [fderiv_of_notMem_tsupport ℝ (fun hs => hx (hχIn hs)), zero_apply]
  have hχSqSupport : HasCompactSupport (fun x => (χ x) ^ 2) := compact_square hχSupport
  have hTestSupport : HasCompactSupport test := hχSqSupport.mul_right
  have hTest : ContDiff ℝ ∞ test := (hχ.pow 2).mul hu
  have hDu (i : Fin 3) := smooth_direction i hu
  have hDχ (i : Fin 3) := smooth_direction i hχ
  have hEnergyTerm (i : Fin 3) : Integrable (energyTerm i) volume :=
    ((hχ.continuous.pow 2).mul ((hDu i).continuous.pow 2)).integrable_of_hasCompactSupport
      hχSqSupport.mul_right
  have hCrossTerm (i : Fin 3) : Integrable (crossTerm i) volume :=
    ((((continuous_const.mul hχ.continuous).mul hu.continuous).mul (hDχ i).continuous).mul
      (hDu i).continuous).integrable_of_hasCompactSupport
        hχSupport.mul_left.mul_right.mul_right.mul_right
  have hCutoffTerm (i : Fin 3) : Integrable (cutoffTerm i) volume := by
    have hSupp : HasCompactSupport (direction i χ) := hχSupport.fderiv_apply ℝ (axis i)
    have hSqSupp : HasCompactSupport (fun x => (direction i χ x) ^ 2) := compact_square hSupp
    exact ((hu.continuous.pow 2).mul ((hDχ i).continuous.pow 2)).integrable_of_hasCompactSupport
      hSqSupp.mul_left
  have hLaplaceTerm (i : Fin 3) : Integrable (laplaceTerm i) volume :=
    (hTest.continuous.mul (smooth_direction i (hDu i)).continuous).integrable_of_hasCompactSupport
      hTestSupport.mul_right
  have hCoordinate (i : Fin 3) :
      (∫ x, laplaceTerm i x) = -((∫ x, energyTerm i x) + (∫ x, crossTerm i x)) := by
    have hDTest : Integrable (fun x => direction i test x * direction i u x) volume :=
      ((smooth_direction i hTest).continuous.mul (hDu i).continuous).integrable_of_hasCompactSupport
        ((hTestSupport.fderiv_apply ℝ (axis i)).mul_right)
    have hTestDu : Integrable (fun x => test x * direction i u x) volume :=
      (hTest.continuous.mul (hDu i).continuous).integrable_of_hasCompactSupport hTestSupport.mul_right
    have hIBP : (∫ x, laplaceTerm i x) = -(∫ x, direction i test x * direction i u x) :=
      integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
        (f := test) (g := direction i u) (v := axis i) hDTest (hLaplaceTerm i) hTestDu
        (fun x _ => hTest.differentiable (by simp) x)
        (fun x _ => (hDu i).differentiable (by simp) x)
    have hExpand (x : E3) : direction i test x * direction i u x = energyTerm i x + crossTerm i x := by
      change direction i (fun z => (χ z) ^ 2 * u z) x * direction i u x = _
      rw [direction_cutoff_test u χ hu hχ i x]
      simp only [energyTerm, crossTerm]
      ring
    have hIntAdd : (∫ x, energyTerm i x + crossTerm i x) =
        (∫ x, energyTerm i x) + (∫ x, crossTerm i x) :=
      integral_add (hEnergyTerm i) (hCrossTerm i)
    simp only [hExpand, hIntAdd] at hIBP
    exact hIBP
  have hEnergySum (x : E3) : (∑ i : Fin 3, energyTerm i x) = energy x := by
    simp only [energyTerm, energy, gradientSquare, Finset.mul_sum]
  have hCutoffSum (x : E3) : (∑ i : Fin 3, cutoffTerm i x) = cutoffEnergy x := by
    simp only [cutoffTerm, cutoffEnergy, gradientSquare, Finset.mul_sum]
  have hEnergy : Integrable energy volume := by
    simpa only [hEnergySum] using
      (integrable_finsetSum (μ := (volume : Measure E3)) Finset.univ (fun i _ => hEnergyTerm i))
  have hCross : Integrable cross volume :=
    integrable_finsetSum Finset.univ (fun i _ => hCrossTerm i)
  have hCutoff : Integrable cutoffEnergy volume := by
    simpa only [hCutoffSum] using
      (integrable_finsetSum (μ := (volume : Measure E3)) Finset.univ (fun i _ => hCutoffTerm i))
  have hLaplaceOff (x : E3) : (∑ i : Fin 3, laplaceTerm i x) = 0 := by
    simp only [laplaceTerm, ← Finset.mul_sum]
    by_cases hx : x ∈ O
    · have hs : (∑ i : Fin 3, direction i (direction i u) x) = 0 := hHarmonic x hx
      rw [hs, mul_zero]
    · simp [test, hχOff x hx]
  have hSumZero : (∑ i : Fin 3, ∫ x, laplaceTerm i x) = 0 := by
    rw [← integral_finsetSum Finset.univ (fun i _ => hLaplaceTerm i)]
    simp only [hLaplaceOff, integral_zero]
  have hSumIBP :
      (∑ i : Fin 3, ∫ x, laplaceTerm i x) = -((∫ x, energy x) + (∫ x, cross x)) := by
    calc
      (∑ i : Fin 3, ∫ x, laplaceTerm i x)
          = ∑ i : Fin 3, -((∫ x, energyTerm i x) + ∫ x, crossTerm i x) :=
        Finset.sum_congr rfl (fun i _ => hCoordinate i)
      _ = -((∫ x, energy x) + ∫ x, cross x) := by
        rw [Finset.sum_neg_distrib, Finset.sum_add_distrib,
          ← integral_finsetSum Finset.univ (fun i _ => hEnergyTerm i),
          ← integral_finsetSum Finset.univ (fun i _ => hCrossTerm i)]
        simp only [hEnergySum, cross]
  have hGreen : (∫ x, energy x) = -(∫ x, cross x) := by linarith
  have hPoint (x : E3) : -cross x ≤ (1 / 2 : ℝ) * energy x + 2 * cutoffEnergy x := by
    have hYoung (i : Fin 3) :
        -crossTerm i x ≤ (1 / 2 : ℝ) * energyTerm i x + 2 * cutoffTerm i x := by
      dsimp [crossTerm, energyTerm, cutoffTerm]
      nlinarith [sq_nonneg (χ x * direction i u x + 2 * u x * direction i χ x)]
    calc
      -cross x = ∑ i : Fin 3, -crossTerm i x := by simp only [cross, Finset.sum_neg_distrib]
      _ ≤ ∑ i : Fin 3, ((1 / 2 : ℝ) * energyTerm i x + 2 * cutoffTerm i x) :=
        Finset.sum_le_sum (fun i _ => hYoung i)
      _ = (1 / 2 : ℝ) * (∑ i : Fin 3, energyTerm i x) + 2 * (∑ i : Fin 3, cutoffTerm i x) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = _ := by rw [hEnergySum, hCutoffSum]
  have hHalf : Integrable (fun x => (1 / 2 : ℝ) * energy x) volume := hEnergy.const_mul _
  have hTwice : Integrable (fun x => (2 : ℝ) * cutoffEnergy x) volume := hCutoff.const_mul _
  have hIntYoung :
      -(∫ x, cross x) ≤ (1 / 2 : ℝ) * (∫ x, energy x) + 2 * (∫ x, cutoffEnergy x) := by
    have hRight : (∫ x, (1 / 2 : ℝ) * energy x + 2 * cutoffEnergy x) =
        (∫ x, (1 / 2 : ℝ) * energy x) + (∫ x, 2 * cutoffEnergy x) := integral_add hHalf hTwice
    have hI : (∫ x, -cross x) ≤ ∫ x, (1 / 2 : ℝ) * energy x + 2 * cutoffEnergy x :=
      integral_mono hCross.neg (hHalf.add hTwice) hPoint
    rw [integral_neg, hRight, integral_const_mul, integral_const_mul] at hI
    exact hI
  have hCaccioppoli : (∫ x, energy x) ≤ 4 * (∫ x, cutoffEnergy x) := by
    rw [← hGreen] at hIntYoung
    linarith
  refine ⟨hGreen, hCaccioppoli, ?_⟩
  intro A hA hχOne B _hB hBound
  have hUOn : IntegrableOn (fun x => (u x) ^ 2) O volume :=
    ((hu.continuous.pow 2).continuousOn.integrableOn_compact hClosure).mono_set subset_closure
  have hOffCutoff (x : E3) (hx : x ∉ O) : cutoffEnergy x = 0 := by
    simp [cutoffEnergy, gradientSquare, hDχOff x hx]
  have hBoundO : (∫ x, cutoffEnergy x) ≤ B * (∫ x in O, (u x) ^ 2) := by
    calc
      (∫ x, cutoffEnergy x) = ∫ x in O, cutoffEnergy x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hOffCutoff).symm
      _ ≤ ∫ x in O, B * (u x) ^ 2 := by
        apply setIntegral_mono_on hCutoff.integrableOn (hUOn.const_mul B) hO.measurableSet
        intro x hx
        have hG : gradientSquare χ x ≤ B := hBound x hx
        calc
          cutoffEnergy x ≤ (u x) ^ 2 * B := mul_le_mul_of_nonneg_left hG (sq_nonneg _)
          _ = B * (u x) ^ 2 := mul_comm _ _
      _ = B * (∫ x in O, (u x) ^ 2) := integral_const_mul _ _
  change (∫ x in A, gradientSquare u x) ≤ 4 * B * (∫ x in O, (u x) ^ 2)
  calc
    (∫ x in A, gradientSquare u x) = ∫ x in A, energy x := by
      apply setIntegral_congr_fun hA
      intro x hx
      simp [energy, hχOne x hx]
    _ ≤ ∫ x, energy x := by
      apply setIntegral_le_integral hEnergy
      exact Filter.Eventually.of_forall fun x =>
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg (direction i u x))
    _ ≤ 4 * (∫ x, cutoffEnergy x) := hCaccioppoli
    _ ≤ 4 * B * (∫ x in O, (u x) ^ 2) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hBoundO (by norm_num : 0 ≤ (4 : ℝ))


end KnotHolonomy.ProofExecution20261113.SpatialHarmonicValuesControlTheirActualInteriorGradient
