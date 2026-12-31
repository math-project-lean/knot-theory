import KnotHolonomy.ProofExecution20261113.OriginalChernSimonsGaugeTransitionTransgression
import KnotHolonomy.Dots.Development.SphereIntegration.NativeMeasure

noncomputable section
open Set Filter Function MeasureTheory Matrix
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration (E4 sphereSurfaceMeasure)
open scoped ContDiff ENNReal NNReal BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeSphereRealizesItsActualGaugeCSBoundaryDifference

def ExpectedWholeB2731 : Prop :=
  let K := Matrix (Fin 2) (Fin 2) ℂ
  let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4)
  let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i)
  let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (b i)
  ∀ (center : E4) (r : ℝ) (O : Set E4) (A : Fin 4 → E4 → K) (g h : E4 → K),
    let pAt := fun p : S3 => center + r • (p : E4)
    let theta := fun (i : Fin 4) (x : E4) => h x * d i g x
    let B := fun (i : Fin 4) (x : E4) => g x * A i x * h x - d i g x * h x
    let da := fun (D : Fin 4 → E4 → K) (i j : Fin 4) (x : E4) => d i (D j) x - d j (D i) x
    let curvature := fun (D : Fin 4 → E4 → K) (i j : Fin 4) (x : E4) =>
      da D i j x + D i x * D j x - D j x * D i x
    let cube := fun (D : Fin 4 → E4 → K) (i j k : Fin 4) (x : E4) =>
      D i x * D j x * D k x + D j x * D k x * D i x + D k x * D i x * D j x -
        D i x * D k x * D j x - D k x * D j x * D i x - D j x * D i x * D k x
    let cs := fun (D : Fin 4 → E4 → K) (i j k : Fin 4) (x : E4) =>
      Matrix.trace (D i x * da D j k x + D j x * da D k i x + D k x * da D i j x +
        (2 / 3 : ℂ) • cube D i j k x)
    let cubic := fun (i j k : Fin 4) (x : E4) =>
      (1 / 3 : ℂ) * Matrix.trace (cube theta i j k x)
    let trans := fun (i j : Fin 4) (x : E4) => Matrix.trace (theta i x * A j x - theta j x * A i x)
    let dTrans := fun (i j k : Fin 4) (x : E4) =>
      dc i (trans j k) x - dc j (trans i k) x + dc k (trans i j) x
    let flux := fun (f : Fin 4 → Fin 4 → Fin 4 → E4 → ℂ) (i : Fin 4) (x : E4) =>
      (![f 1 2 3 x, -f 0 2 3 x, f 0 1 3 x, -f 0 1 2 x] : Fin 4 → ℂ) i
    let density := fun (f : Fin 4 → Fin 4 → Fin 4 → E4 → ℂ) (p : S3) =>
      r ^ 3 * (∑ i, (p : E4) i * (flux f i (pAt p)).re) / (8 * Real.pi ^ 2)
    let read := fun f => ∫ p : S3, density f p ∂sphereSurfaceMeasure
    IsOpen O → 0 < r → (∀ p : S3, pAt p ∈ O) →
    (∀ i, ContDiffOn ℝ ∞ (A i) O) → ContDiffOn ℝ ∞ g O → ContDiffOn ℝ ∞ h O →
    (∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1) →
    (∀ i, ContDiffOn ℝ ∞ (B i) O) ∧
    (∀ i j, ContDiffOn ℝ ∞ (trans i j) O) ∧
    (∀ p : S3, ∀ i j : Fin 4,
      curvature B i j (pAt p) = g (pAt p) * curvature A i j (pAt p) * h (pAt p)) ∧
    (∀ p : S3, density (cs B) p - density (cs A) p = density cubic p + density dTrans p) ∧
    (Integrable (density (cs B)) sphereSurfaceMeasure ∧
      Integrable (density (cs A)) sphereSurfaceMeasure ∧
      Integrable (density cubic) sphereSurfaceMeasure ∧
      Integrable (density dTrans) sphereSurfaceMeasure) ∧
    read (cs B) - read (cs A) = read cubic + read dTrans


private theorem directional_continuousOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set E4} (hO : IsOpen O) {f : E4 → F}
    (hf : ContDiffOn ℝ ∞ f O) (v : E4) :
    ContinuousOn (fun x => fderiv ℝ f x v) O :=
  (hf.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const

private theorem matrix_mul_continuousOn {O : Set E4}
    {f g : E4 → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ContinuousOn f O) (hg : ContinuousOn g O) :
    ContinuousOn (fun x => f x * g x) O :=
  (continuous_fst.matrix_mul continuous_snd).comp_continuousOn' (hf.prodMk hg)

open KnotHolonomy.ProofExecution20261113.OriginalChernSimonsGaugeTransitionTransgression in
set_option maxHeartbeats 1500000 in
theorem the_same_native_sphere_realizes_its_actual_gauge_cs_boundary_difference :
    ExpectedWholeB2731 := by
  unfold ExpectedWholeB2731
  intro K b d dc center r O A g h pAt theta B da curvature cube cs cubic trans dTrans
    flux density read hO _hr hpAt hA hg hh hInverse
  obtain ⟨hB, hTrans, hCurvature, hCS⟩ :=
    the_original_chern_simons_transition_is_maurer_cartan_cubic_plus_exact
      O A g h hO hA hg hh hInverse
  have hGaugeCoefficient (p : S3) (i j k : Fin 4) :
      cs B i j k (pAt p) - cs A i j k (pAt p) =
        cubic i j k (pAt p) + dTrans i j k (pAt p) :=
    hCS (pAt p) (hpAt p) i j k
  have hFlux (p : S3) (i : Fin 4) :
      (flux (cs B) i (pAt p)).re - (flux (cs A) i (pAt p)).re =
        (flux cubic i (pAt p)).re + (flux dTrans i (pAt p)).re := by
    have hReal (i j k : Fin 4) :
        (cs B i j k (pAt p)).re - (cs A i j k (pAt p)).re =
          (cubic i j k (pAt p)).re + (dTrans i j k (pAt p)).re := by
      simpa only [Complex.sub_re, Complex.add_re] using
        congrArg Complex.re (hGaugeCoefficient p i j k)
    fin_cases i
    · simpa [flux] using hReal 1 2 3
    · simp [flux, Complex.neg_re]
      linarith only [hReal 0 2 3]
    · simpa [flux] using hReal 0 1 3
    · simp [flux, Complex.neg_re]
      linarith only [hReal 0 1 2]
  have hDensity (p : S3) :
      density (cs B) p - density (cs A) p = density cubic p + density dTrans p := by
    have hSum :
        (∑ i, (p : E4) i * (flux (cs B) i (pAt p)).re) -
          (∑ i, (p : E4) i * (flux (cs A) i (pAt p)).re) =
        (∑ i, (p : E4) i * (flux cubic i (pAt p)).re) +
          (∑ i, (p : E4) i * (flux dTrans i (pAt p)).re) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by rw [← mul_sub, hFlux p i, mul_add])
    dsimp only [density]
    rw [← sub_div, ← add_div, ← mul_sub, ← mul_add, hSum]
  have hTheta (i : Fin 4) : ContinuousOn (theta i) O :=
    matrix_mul_continuousOn hh.continuousOn (directional_continuousOn hO hg (b i))
  have hCube (D : Fin 4 → E4 → K) (hD : ∀ i, ContinuousOn (D i) O)
      (i j k : Fin 4) : ContinuousOn (cube D i j k) O := by
    have hTriple (i j k : Fin 4) :
        ContinuousOn (fun x => D i x * D j x * D k x) O :=
      matrix_mul_continuousOn (matrix_mul_continuousOn (hD i) (hD j)) (hD k)
    exact (((((hTriple i j k).add (hTriple j k i)).add (hTriple k i j)).sub
      (hTriple i k j)).sub (hTriple k j i)).sub (hTriple j i k)
  have hTrace : Continuous (Matrix.trace : K → ℂ) := continuous_id.matrix_trace
  have hCSContinuous (D : Fin 4 → E4 → K) (hD : ∀ i, ContDiffOn ℝ ∞ (D i) O)
      (i j k : Fin 4) : ContinuousOn (cs D i j k) O := by
    have hDA (i j : Fin 4) : ContinuousOn (da D i j) O :=
      (directional_continuousOn hO (hD j) (b i)).sub
        (directional_continuousOn hO (hD i) (b j))
    have hProduct (i j k : Fin 4) :
        ContinuousOn (fun x => D i x * da D j k x) O :=
      matrix_mul_continuousOn (hD i).continuousOn (hDA j k)
    have hCubic : ContinuousOn (fun x => (2 / 3 : ℂ) • cube D i j k x) O :=
      (hCube D (fun i => (hD i).continuousOn) i j k).const_smul (2 / 3 : ℂ)
    exact hTrace.comp_continuousOn'
      ((((hProduct i j k).add (hProduct j k i)).add (hProduct k i j)).add hCubic)
  have hCubicContinuous (i j k : Fin 4) : ContinuousOn (cubic i j k) O :=
    continuousOn_const.mul (hTrace.comp_continuousOn' (hCube theta hTheta i j k))
  have hExactContinuous (i j k : Fin 4) : ContinuousOn (dTrans i j k) O :=
    ((directional_continuousOn hO (hTrans j k) (b i)).sub
      (directional_continuousOn hO (hTrans i k) (b j))).add
      (directional_continuousOn hO (hTrans i j) (b k))
  have hP : Continuous pAt :=
    continuous_const.add (continuous_subtype_val.const_smul r)
  have hDensityContinuous (f : Fin 4 → Fin 4 → Fin 4 → E4 → ℂ)
      (hf : ∀ i j k, ContinuousOn (f i j k) O) : Continuous (density f) := by
    have hF (i j k : Fin 4) : Continuous (fun p => f i j k (pAt p)) :=
      (hf i j k).comp_continuous hP hpAt
    have hFluxContinuous (i : Fin 4) : Continuous (fun p => flux f i (pAt p)) := by
      fin_cases i
      · simpa [flux] using hF 1 2 3
      · change Continuous (fun p : S3 => -f 0 2 3 (pAt p))
        exact (hF 0 2 3).neg
      · simpa [flux] using hF 0 1 3
      · change Continuous (fun p : S3 => -f 0 1 2 (pAt p))
        exact (hF 0 1 2).neg
    have hCoord (i : Fin 4) : Continuous (fun p : S3 => (p : E4) i) :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    have hSum : Continuous (fun p : S3 => ∑ i, (p : E4) i * (flux f i (pAt p)).re) :=
      continuous_finsetSum Finset.univ (fun i _ =>
        (hCoord i).mul (Complex.continuous_re.comp (hFluxContinuous i)))
    exact (continuous_const.mul hSum).div_const _
  let _ : CompactSpace S3 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E4) 1)
  have hIntegrable (f : Fin 4 → Fin 4 → Fin 4 → E4 → ℂ)
      (hf : ∀ i j k, ContinuousOn (f i j k) O) :
      Integrable (density f) sphereSurfaceMeasure :=
    (hDensityContinuous f hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hIntB := hIntegrable (cs B) (hCSContinuous B hB)
  have hIntA := hIntegrable (cs A) (hCSContinuous A hA)
  have hIntCubic := hIntegrable cubic hCubicContinuous
  have hIntExact := hIntegrable dTrans hExactContinuous
  refine ⟨hB, hTrans, (fun p i j => (hCurvature (pAt p) (hpAt p) i j).2),
    hDensity, ⟨hIntB, hIntA, hIntCubic, hIntExact⟩, ?_⟩
  calc
    read (cs B) - read (cs A) =
        ∫ p : S3, (density (cs B) - density (cs A)) p ∂sphereSurfaceMeasure :=
      (integral_sub hIntB hIntA).symm
    _ = ∫ p : S3, (density cubic + density dTrans) p ∂sphereSurfaceMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall hDensity)
    _ = read cubic + read dTrans := integral_add hIntCubic hIntExact

end KnotHolonomy.ProofExecution20261113.OriginalNativeSphereRealizesItsActualGaugeCSBoundaryDifference
