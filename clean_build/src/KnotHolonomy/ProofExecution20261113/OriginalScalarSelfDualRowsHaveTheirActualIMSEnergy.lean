import KnotHolonomy.FullContracts20261013.ASDGeometry
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

open Set MeasureTheory
open scoped _root_.Topology BigOperators ContDiff

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualRowsHaveTheirActualIMSEnergy

open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)

def ExpectedSelfDualContraction : Prop :=
  let M := Fin 4 → Fin 4 → ℝ
  let coefficientSquare := fun (F : M) => ∑ i : Fin 6, (F (pairFirst i) (pairSecond i)) ^ 2
  ∀ (F : M),
    (∀ i j, F j i = -F i j) →
    (∀ i : Fin 6, F (pairFirst i) (pairSecond i) =
      F (pairFirst (complementaryPair i)) (pairSecond (complementaryPair i))) →
    ∀ w : Fin 4 → ℝ,
      (∑ i : Fin 4, (∑ j : Fin 4, w j * F j i) ^ 2) =
        (∑ j : Fin 4, (w j) ^ 2) * coefficientSquare F / 2

def ExpectedSameScalarIMSEnergy : Prop :=
  let E := EuclideanSpace ℝ (Fin 4)
  let M := Fin 4 → Fin 4 → ℝ
  ∀ (O : Set E) (μ : Measure E) (basis : E → Fin 4 → E)
    (lower : E → M →L[ℝ] (Fin 4 → ℝ)) (F : E → M) (χ : Fin 3 → E → ℝ),
    IsOpen O →
    (∀ i, ContinuousOn (fun x => basis x i) O) → ContinuousOn lower O →
    (∀ i j, ContDiffOn ℝ ∞ (fun x => F x i j) O) →
    (∀ k, ContDiffOn ℝ ∞ (χ k) O) →
    (∀ x ∈ O, ∀ i j, F x j i = -F x i j) →
    (∀ x ∈ O, ∀ i : Fin 6, F x (pairFirst i) (pairSecond i) =
      F x (pairFirst (complementaryPair i)) (pairSecond (complementaryPair i))) →
    (∀ x ∈ O, (∑ k : Fin 3, (χ k x) ^ 2) = 1) →
    let m := μ.restrict O
    let direction := fun (h : E → ℝ) (j : Fin 4) (x : E) => fderiv ℝ h x (basis x j)
    let D := fun (H : E → M) (x : E) (i : Fin 4) =>
      -(∑ j : Fin 4, direction (fun y => H y j i) j x) + lower x (H x) i
    let cut := fun (k : Fin 3) (x : E) (i j : Fin 4) => χ k x * F x i j
    let energy := fun x : E => ∑ i : Fin 6, (F x (pairFirst i) (pairSecond i)) ^ 2
    let q := fun (H : E → M) (x : E) => ∑ i : Fin 4, (D H x i) ^ 2
    let gradSquare := fun x : E => ∑ k : Fin 3, ∑ j : Fin 4, (direction (χ k) j x) ^ 2
    let error := fun x : E => gradSquare x * energy x / 2
    (∀ x ∈ O, ∀ k i, D (cut k) x i =
      χ k x * D F x i - ∑ j : Fin 4, direction (χ k) j x * F x j i) ∧
    (∀ x ∈ O, (∑ k : Fin 3, q (cut k) x) = q F x + error x) ∧
    ∀ (K : Set E) (C : ℝ), IsCompact K → 0 ≤ C →
      (∀ x ∈ O, gradSquare x ≤ C) →
      (∀ x ∈ O, x ∉ K → (χ 0 x = 0 ∧ ∀ k j, direction (χ k) j x = 0)) →
      Integrable energy m → Integrable (q F) m →
      (∀ k, Integrable (q (cut k)) m) ∧ Integrable error m ∧
      (∑ k : Fin 3, (∫ x, q (cut k) x ∂m)) = (∫ x, q F x ∂m) + (∫ x, error x ∂m) ∧
      (∫ x, error x ∂m) ≤ (C / 2) * (∫ x in K, energy x ∂m) ∧
      ∀ gap : ℝ, 0 < gap →
        (∀ k : Fin 3, k ≠ 0 →
          gap * (∫ x, (χ k x) ^ 2 * energy x ∂m) ≤ ∫ x, q (cut k) x ∂m) →
        gap * (∫ x, energy x ∂m) ≤
          (∫ x, q F x ∂m) + (gap + C / 2) * (∫ x in K, energy x ∂m)

set_option maxHeartbeats 1200000

theorem the_original_self_dual_coefficients_have_their_actual_contraction_norm :
    ExpectedSelfDualContraction := by
  intro F skew selfDual w
  have eq23 : F 2 3 = F 0 1 := (selfDual 0).symm
  have eq31 : F 3 1 = F 0 2 := (selfDual 1).symm
  have eq12 : F 1 2 = F 0 3 := (selfDual 2).symm
  have diagonal (i : Fin 4) : F i i = 0 := by linarith [skew i i]
  have coeff :
      (∑ i : Fin 6, (F (pairFirst i) (pairSecond i)) ^ 2) =
        2 * ((F 0 1) ^ 2 + (F 0 2) ^ 2 + (F 0 3) ^ 2) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (F 0 1) ^ 2 + ((F 0 2) ^ 2 + ((F 0 3) ^ 2 +
      ((F 2 3) ^ 2 + ((F 3 1) ^ 2 + (F 1 2) ^ 2)))) = _
    rw [eq23, eq31, eq12]
    ring
  change (∑ i : Fin 4, (∑ j : Fin 4, w j * F j i) ^ 2) =
    (∑ j : Fin 4, (w j) ^ 2) * (∑ i : Fin 6, (F (pairFirst i) (pairSecond i)) ^ 2) / 2
  rw [coeff]
  simp only [Fin.sum_univ_four, diagonal, skew 0 1, skew 0 2, skew 0 3, skew 2 3,
    skew 3 1, skew 1 2, eq23, eq31, eq12]
  ring

theorem the_same_scalar_codifferential_cutoffs_have_their_actual_ims_energy :
    ExpectedSameScalarIMSEnergy := by
  classical
  intro O μ basis lower F χ openO basisContinuous lowerContinuous smoothF smoothχ skew selfDual partition
  let m := μ.restrict O
  let direction := fun (h : EuclideanSpace ℝ (Fin 4) → ℝ) (j : Fin 4) x =>
    fderiv ℝ h x (basis x j)
  let D := fun (H : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 4)) i =>
    -(∑ j : Fin 4, direction (fun y => H y j i) j x) + lower x (H x) i
  let cut := fun (k : Fin 3) x (i j : Fin 4) => χ k x * F x i j
  let energy := fun x => ∑ i : Fin 6, (F x (pairFirst i) (pairSecond i)) ^ 2
  let q := fun (H : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ) x =>
    ∑ i : Fin 4, (D H x i) ^ 2
  let gradSquare := fun x => ∑ k : Fin 3, ∑ j : Fin 4, (direction (χ k) j x) ^ 2
  let error := fun x => gradSquare x * energy x / 2
  let loss := fun x (k : Fin 3) (i : Fin 4) =>
    ∑ j : Fin 4, direction (χ k) j x * F x j i

  have dχ (x) (hx : x ∈ O) (k : Fin 3) : DifferentiableAt ℝ (χ k) x :=
    ((smoothχ k).differentiableOn (by simp) x hx).differentiableAt (openO.mem_nhds hx)
  have dF (x) (hx : x ∈ O) (i j : Fin 4) : DifferentiableAt ℝ (fun y => F y i j) x :=
    ((smoothF i j).differentiableOn (by simp) x hx).differentiableAt (openO.mem_nhds hx)
  have leibniz (x) (hx : x ∈ O) (k : Fin 3) (i : Fin 4) :
      D (cut k) x i = χ k x * D F x i - loss x k i := by
    have derivative (j : Fin 4) :
        direction (fun y => cut k y j i) j x =
          χ k x * direction (fun y => F y j i) j x + direction (χ k) j x * F x j i := by
      simp only [direction, cut]
      rw [fderiv_fun_mul (dχ x hx k) (dF x hx j i)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    have lowerScale : lower x (cut k x) i = χ k x * lower x (F x) i := by
      change (lower x (χ k x • F x)) i = _
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    simp only [D, loss, lowerScale, derivative]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

  have partitionDerivative (x) (hx : x ∈ O) (j : Fin 4) :
      (∑ k : Fin 3, χ k x * direction (χ k) j x) = 0 := by
    have localPartition : (fun y => ∑ k : Fin 3, χ k y * χ k y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      (show ∀ᶠ y in 𝓝 x, y ∈ O from openO.mem_nhds hx).mono fun y hy => by
        simpa only [pow_two] using partition y hy
    have linearEquality := localPartition.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_sum (u := Finset.univ) (A := fun k y => χ k y * χ k y)
      (fun k _ => (dχ x hx k).mul (dχ x hx k)), fderiv_const_apply] at linearEquality
    have productDerivative (k : Fin 3) := fderiv_fun_mul (dχ x hx k) (dχ x hx k)
    simp_rw [productDerivative] at linearEquality
    have atBasis :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => L (basis x j)) linearEquality
    simp only [sum_apply, add_apply,
      smul_apply, zero_apply, smul_eq_mul,
      Finset.sum_add_distrib] at atBasis
    simpa only [direction, add_self_eq_zero] using atBasis

  have ims (x) (hx : x ∈ O) : (∑ k : Fin 3, q (cut k) x) = q F x + error x := by
    have cancel (i : Fin 4) : (∑ k : Fin 3, χ k x * loss x k i) = 0 := by
      simp only [loss, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, partitionDerivative x hx j, zero_mul]
    have component (i : Fin 4) :
        (∑ k : Fin 3, (χ k x * D F x i - loss x k i) ^ 2) =
          (D F x i) ^ 2 + ∑ k : Fin 3, (loss x k i) ^ 2 := by
      calc
        _ = ∑ k : Fin 3, ((χ k x) ^ 2 * (D F x i) ^ 2 -
            (2 * D F x i) * (χ k x * loss x k i) + (loss x k i) ^ 2) := by
          apply Finset.sum_congr rfl
          intro k _
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            partition x hx, cancel i, one_mul, mul_zero, sub_zero]
    have contraction (k : Fin 3) :
        (∑ i : Fin 4, (loss x k i) ^ 2) =
          (∑ j : Fin 4, (direction (χ k) j x) ^ 2) * energy x / 2 :=
      the_original_self_dual_coefficients_have_their_actual_contraction_norm
        (F x) (skew x hx) (selfDual x hx) (fun j => direction (χ k) j x)
    calc
      _ = ∑ i : Fin 4, ∑ k : Fin 3, (χ k x * D F x i - loss x k i) ^ 2 := by
        simp only [q, leibniz x hx]
        exact Finset.sum_comm
      _ = ∑ i : Fin 4, ((D F x i) ^ 2 + ∑ k : Fin 3, (loss x k i) ^ 2) :=
        Finset.sum_congr rfl (fun i _ => component i)
      _ = q F x + ∑ k : Fin 3, ∑ i : Fin 4, (loss x k i) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ = _ := by
        simp_rw [contraction]
        rw [← Finset.sum_div, ← Finset.sum_mul]

  refine ⟨leibniz, ims, ?_⟩
  intro K C compactK nonnegativeC gradBound support energyIntegrable formIntegrable
  let weighted := fun (k : Fin 3) x => (χ k x) ^ 2 * energy x
  have hOmeas := openO.measurableSet
  have hKmeas := compactK.measurableSet
  have aeO : ∀ᵐ x ∂m, x ∈ O := ae_restrict_mem hOmeas
  have continuousDirection (g : EuclideanSpace ℝ (Fin 4) → ℝ) (hg : ContDiffOn ℝ ∞ g O) (j : Fin 4) :
      ContinuousOn (direction g j) O :=
    (hg.continuousOn_fderiv_of_isOpen openO (by simp)).clm_apply (basisContinuous j)
  have continuousEnergy : ContinuousOn energy O :=
    continuousOn_finsetSum _ fun i _ => ((smoothF (pairFirst i) (pairSecond i)).continuousOn).pow 2
  have continuousGrad : ContinuousOn gradSquare O :=
    continuousOn_finsetSum _ fun k _ =>
      continuousOn_finsetSum _ fun j _ => (continuousDirection (χ k) (smoothχ k) j).pow 2
  have continuousQ (H : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
      (hH : ∀ i j, ContDiffOn ℝ ∞ (fun x => H x i j) O) :
      ContinuousOn (q H) O := by
    have hHcont : ContinuousOn H O :=
      continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => (hH i j).continuousOn
    have hLower : ContinuousOn (fun x => lower x (H x)) O :=
      lowerContinuous.clm_apply hHcont
    exact continuousOn_finsetSum _ fun i _ =>
      (((continuousOn_finsetSum _ fun j _ => continuousDirection (fun y => H y j i) (hH j i) j).neg).add
        (continuousOn_pi.mp hLower i)).pow 2
  have nonnegativeEnergy (x) : 0 ≤ energy x :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have nonnegativeGrad (x) : 0 ≤ gradSquare x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have nonnegativeError (x) : 0 ≤ error x :=
    div_nonneg (mul_nonneg (nonnegativeGrad x) (nonnegativeEnergy x)) (by norm_num)
  have nonnegativeQ (H : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ) (x) : 0 ≤ q H x :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have boundError : ∀ᵐ x ∂m, error x ≤ (C / 2) * K.indicator energy x := by
    filter_upwards [aeO] with x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
      calc
        error x ≤ C * energy x / 2 := by
          unfold error
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (gradBound x hx) (nonnegativeEnergy x)) (by norm_num)
        _ = (C / 2) * energy x := by ring
    · have hz (k : Fin 3) (j : Fin 4) : direction (χ k) j x = 0 :=
        (support x hx hxK).2 k j
      simp [error, gradSquare, hz, Set.indicator_of_notMem hxK]
  have indicatorIntegrable : Integrable (K.indicator energy) m := energyIntegrable.indicator hKmeas
  have errorMajorant : Integrable (fun x => (C / 2) * K.indicator energy x) m :=
    indicatorIntegrable.const_mul (C / 2)
  have errorIntegrable : Integrable error m := by
    refine errorMajorant.mono' (((continuousGrad.mul continuousEnergy).div_const 2).aestronglyMeasurable hOmeas) ?_
    filter_upwards [boundError] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (nonnegativeError x)] using hx

  have cutIntegrable (k : Fin 3) : Integrable (q (cut k)) m := by
    have smoothCut (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => cut k x i j) O :=
      (smoothχ k).mul (smoothF i j)
    refine (formIntegrable.add errorIntegrable).mono'
      ((continuousQ (cut k) smoothCut).aestronglyMeasurable hOmeas) ?_
    filter_upwards [aeO] with x hx
    change ‖q (cut k) x‖ ≤ q F x + error x
    rw [Real.norm_eq_abs, abs_of_nonneg (nonnegativeQ (cut k) x), ← ims x hx]
    exact Finset.single_le_sum (fun j _ => nonnegativeQ (cut j) x) (Finset.mem_univ k)

  have integralIMS :
      (∑ k : Fin 3, (∫ x, q (cut k) x ∂m)) = (∫ x, q F x ∂m) + (∫ x, error x ∂m) := by
    rw [← integral_finsetSum Finset.univ (fun k _ => cutIntegrable k),
      ← integral_add formIntegrable errorIntegrable]
    exact integral_congr_ae (aeO.mono fun x hx => ims x hx)
  have errorIntegral :
      (∫ x, error x ∂m) ≤ (C / 2) * (∫ x in K, energy x ∂m) := by
    calc
      _ ≤ ∫ x, (C / 2) * K.indicator energy x ∂m :=
        integral_mono_ae errorIntegrable errorMajorant boundError
      _ = _ := by rw [integral_const_mul, integral_indicator hKmeas]
  refine ⟨cutIntegrable, errorIntegrable, integralIMS, errorIntegral, ?_⟩

  have weightBound (x) (hx : x ∈ O) (k : Fin 3) : weighted k x ≤ energy x := by
    have hs : (χ k x) ^ 2 ≤ 1 := by
      rw [← partition x hx]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (χ j x)) (Finset.mem_univ k)
    calc
      weighted k x ≤ 1 * energy x := mul_le_mul_of_nonneg_right hs (nonnegativeEnergy x)
      _ = energy x := one_mul _
  have weightedIntegrable (k : Fin 3) : Integrable (weighted k) m := by
    have hmeas : AEStronglyMeasurable (weighted k) m :=
      (((smoothχ k).continuousOn.pow 2).mul continuousEnergy).aestronglyMeasurable hOmeas
    refine energyIntegrable.mono' hmeas ?_
    filter_upwards [aeO] with x hx
    have nonneg : 0 ≤ weighted k x := mul_nonneg (sq_nonneg _) (nonnegativeEnergy x)
    simpa only [Real.norm_eq_abs, abs_of_nonneg nonneg] using weightBound x hx k
  have weightedTotal :
      (∑ k : Fin 3, ∫ x, weighted k x ∂m) = ∫ x, energy x ∂m := by
    rw [← integral_finsetSum Finset.univ (fun k _ => weightedIntegrable k)]
    apply integral_congr_ae
    filter_upwards [aeO] with x hx
    change (∑ k : Fin 3, weighted k x) = energy x
    simp only [weighted, ← Finset.sum_mul, partition x hx, one_mul]
  have bodyBound : (∫ x, weighted 0 x ∂m) ≤ ∫ x in K, energy x ∂m := by
    rw [← integral_indicator hKmeas]
    refine integral_mono_ae (weightedIntegrable 0) indicatorIntegrable ?_
    filter_upwards [aeO] with x hx
    by_cases hxK : x ∈ K
    · simpa only [Set.indicator_of_mem hxK] using weightBound x hx 0
    · simp [weighted, (support x hx hxK).1, Set.indicator_of_notMem hxK]

  intro gap positiveGap endBound
  have bodyGap := mul_le_mul_of_nonneg_left bodyBound positiveGap.le
  have last1 := endBound (1 : Fin 3) (by decide)
  have last2 := endBound (2 : Fin 3) (by decide)
  have bodyQ : 0 ≤ (∫ x, q (cut 0) x ∂m) := integral_nonneg (nonnegativeQ (cut 0))
  calc
    gap * (∫ x, energy x ∂m) = gap * (∑ k : Fin 3, ∫ x, weighted k x ∂m) := by rw [weightedTotal]
    _ ≤ gap * (∫ x in K, energy x ∂m) + (∑ k : Fin 3, ∫ x, q (cut k) x ∂m) := by
      simp only [Fin.sum_univ_three]
      change gap * ((∫ x, weighted 0 x ∂m) + (∫ x, weighted 1 x ∂m) +
        (∫ x, weighted 2 x ∂m)) ≤ _
      change gap * (∫ x, weighted 1 x ∂m) ≤ ∫ x, q (cut 1) x ∂m at last1
      change gap * (∫ x, weighted 2 x ∂m) ≤ ∫ x, q (cut 2) x ∂m at last2
      linarith
    _ = gap * (∫ x in K, energy x ∂m) + ((∫ x, q F x ∂m) + (∫ x, error x ∂m)) := by
      rw [integralIMS]
    _ ≤ (∫ x, q F x ∂m) + (gap + C / 2) * (∫ x in K, energy x ∂m) := by
      rw [add_mul]
      linarith

end KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualRowsHaveTheirActualIMSEnergy
