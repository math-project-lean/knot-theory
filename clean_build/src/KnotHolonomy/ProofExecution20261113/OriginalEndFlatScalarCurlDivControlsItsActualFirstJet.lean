import KnotHolonomy.ProofExecution20261113.OriginalScalarFlatSelfDualCoreHasItsActualGreenAndEnergy
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndFlatScalarCurlDivControlsItsActualFirstJet

def ExpectedWholeB2351 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
  let W := WithLp 2 (E × ℝ)
  let μ := (volume : Measure E)
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  ∀ a : Fin 3 → E → ℝ,
    (∀ i, ContDiff ℝ ∞ (a i) ∧ HasCompactSupport (a i)) →
    let u := fun x : E => (WithLp.toLp 2 (fun i => a i x) : E)
    let J := fun x : E => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
      fderiv ℝ (a ij.2) x (b ij.1)) : V)
    let curl := fun x : E =>
      (WithLp.toLp 2 (![J x (1,2) - J x (2,1), J x (2,0) - J x (0,2),
        J x (0,1) - J x (1,0)] : Fin 3 → ℝ) : E)
    let div := fun x : E => -(∑ i : Fin 3, J x (i,i))
    let Q := fun x => (WithLp.toLp 2 (curl x, div x) : W)
    ∃ (hu : MemLp u 2 μ) (hJ : MemLp J 2 μ) (hQ : MemLp Q 2 μ),
      ‖hQ.toLp Q‖ ^ 2 = ‖hJ.toLp J‖ ^ 2 ∧
      ∀ (F : E → W) (hF : MemLp F 2 μ) (M : ℝ), 0 ≤ M →
        (∀ᵐ x ∂μ, ‖F x - Q x‖ ≤ (1/2 : ℝ) * ‖J x‖ + M * ‖u x‖) →
          ‖hJ.toLp J‖ ≤ 2 * (‖hF.toLp F‖ + M * ‖hu.toLp u‖)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def SpatialTest (f : E3 → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f

private def spatialPartial (f : E3 → ℝ) (i : Fin 3) (x : E3) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ i)

private theorem SpatialTest.add {f g : E3 → ℝ} (hf : SpatialTest f) (hg : SpatialTest g) :
    SpatialTest (fun x => f x + g x) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

private theorem SpatialTest.sub {f g : E3 → ℝ} (hf : SpatialTest f) (hg : SpatialTest g) :
    SpatialTest (fun x => f x - g x) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

private theorem SpatialTest.mul {f g : E3 → ℝ} (hf : SpatialTest f) (hg : SpatialTest g) :
    SpatialTest (fun x => f x * g x) :=
  ⟨hf.1.mul hg.1, hf.2.mul_right⟩

private theorem SpatialTest.sq {f : E3 → ℝ} (hf : SpatialTest f) : SpatialTest (fun x => f x ^ 2) := by
  simpa only [pow_two] using hf.mul hf

private theorem SpatialTest.sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℝ}
    (hf : ∀ i ∈ s, SpatialTest (f i)) : SpatialTest (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : (fun _ : E3 => (0 : ℝ)) = (0 : E3 → ℝ) := rfl
    simp only [Finset.sum_empty, hzero]
    exact ⟨contDiff_const, HasCompactSupport.zero⟩
  | @insert i s hi ih =>
    rw [show (fun x => ∑ j ∈ insert i s, f j x) =
        (fun x => f i x + ∑ j ∈ s, f j x) from funext fun x => Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem SpatialTest.derivative {f : E3 → ℝ} (hf : SpatialTest f) (j : Fin 3) :
    SpatialTest (spatialPartial f j) := by
  refine ⟨?_, hf.2.fderiv_apply ℝ (EuclideanSpace.basisFun (Fin 3) ℝ j)⟩
  exact (hf.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem SpatialTest.integrable {f : E3 → ℝ} (hf : SpatialTest f) : Integrable f :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.2

private theorem integral_spatial_partial {f g : E3 → ℝ} (hf : SpatialTest f) (hg : SpatialTest g)
    (j : Fin 3) :
    (∫ x, f x * spatialPartial g j x) = -(∫ x, spatialPartial f j x * g x) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := EuclideanSpace.basisFun (Fin 3) ℝ j)
  · exact ((hf.derivative j).mul hg).integrable
  · exact (hf.mul (hg.derivative j)).integrable
  · exact (hf.mul hg).integrable
  · exact fun x _ => (hf.1.differentiable (by simp)) x
  · exact fun x _ => (hg.1.differentiable (by simp)) x

private theorem spatial_partial_twice {f : E3 → ℝ} (hf : SpatialTest f) (i j : Fin 3) (x : E3) :
    spatialPartial (spatialPartial f j) i x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
  let ev : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ j)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h := (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  exact congrArg (fun D : E3 →L[ℝ] ℝ => D (EuclideanSpace.basisFun (Fin 3) ℝ i)) h

private theorem spatial_partial_comm {f : E3 → ℝ} (hf : SpatialTest f) (i j : Fin 3) (x : E3) :
    spatialPartial (spatialPartial f j) i x = spatialPartial (spatialPartial f i) j x := by
  rw [spatial_partial_twice hf, spatial_partial_twice hf]
  exact (hf.1.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private theorem integral_spatial_exchange {f g : E3 → ℝ} (hf : SpatialTest f) (hg : SpatialTest g)
    (i j : Fin 3) :
    (∫ x, spatialPartial f i x * spatialPartial g j x) =
      ∫ x, spatialPartial f j x * spatialPartial g i x := by
  calc
    (∫ x, spatialPartial f i x * spatialPartial g j x) =
        -(∫ x, spatialPartial (spatialPartial f i) j x * g x) :=
      integral_spatial_partial (hf.derivative i) hg j
    _ = -(∫ x, spatialPartial (spatialPartial f j) i x * g x) := by
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
        congrArg (fun z : ℝ => z * g x) (spatial_partial_comm hf j i x))
    _ = ∫ x, spatialPartial f j x * spatialPartial g i x :=
      (integral_spatial_partial (hf.derivative j) hg i).symm

private def crossDifference (f g : E3 → ℝ) (i j : Fin 3) (x : E3) : ℝ :=
  spatialPartial f i x * spatialPartial g j x - spatialPartial f j x * spatialPartial g i x

private theorem crossDifference_test {f g : E3 → ℝ} (hf : SpatialTest f) (hg : SpatialTest g)
    (i j : Fin 3) : SpatialTest (crossDifference f g i j) :=
  ((hf.derivative i).mul (hg.derivative j)).sub ((hf.derivative j).mul (hg.derivative i))

private theorem integral_crossDifference {f g : E3 → ℝ} (hf : SpatialTest f) (hg : SpatialTest g)
    (i j : Fin 3) : (∫ x, crossDifference f g i j x) = 0 := by
  unfold crossDifference
  rw [integral_sub ((hf.derivative i).mul (hg.derivative j)).integrable
    ((hf.derivative j).mul (hg.derivative i)).integrable, integral_spatial_exchange hf hg i j, sub_self]

private def curlCoeffs (a : Fin 3 → E3 → ℝ) (x : E3) : Fin 3 → ℝ :=
  ![spatialPartial (a 2) 1 x - spatialPartial (a 1) 2 x,
    spatialPartial (a 0) 2 x - spatialPartial (a 2) 0 x,
    spatialPartial (a 1) 0 x - spatialPartial (a 0) 1 x]

private def divCoeff (a : Fin 3 → E3 → ℝ) (x : E3) : ℝ :=
  -(∑ i : Fin 3, spatialPartial (a i) i x)

private theorem curlCoeff_test {a : Fin 3 → E3 → ℝ} (ha : ∀ i, SpatialTest (a i))
    (i : Fin 3) : SpatialTest (fun x => curlCoeffs a x i) := by
  fin_cases i
  · exact ((ha 2).derivative 1).sub ((ha 1).derivative 2)
  · exact ((ha 0).derivative 2).sub ((ha 2).derivative 0)
  · exact ((ha 1).derivative 0).sub ((ha 0).derivative 1)

private theorem divCoeff_test {a : Fin 3 → E3 → ℝ} (ha : ∀ i, SpatialTest (a i)) :
    SpatialTest (divCoeff a) := by
  have h := SpatialTest.sum Finset.univ (fun i _ => (ha i).derivative i)
  exact ⟨h.1.neg, h.2.neg⟩

/-- The three cross terms in the Euclidean row energy are integrated derivative exchanges. -/
private theorem integrated_spatial_curl_div {a : Fin 3 → E3 → ℝ} (ha : ∀ i, SpatialTest (a i)) :
    (∫ x, (∑ i : Fin 3, (curlCoeffs a x i) ^ 2) + (divCoeff a x) ^ 2) =
      ∫ x, ∑ j : Fin 3, ∑ i : Fin 3, (spatialPartial (a i) j x) ^ 2 := by
  let p := crossDifference (a 0) (a 1) 0 1
  let q := crossDifference (a 0) (a 2) 0 2
  let r := crossDifference (a 1) (a 2) 1 2
  let gradientEnergy := fun x => ∑ j : Fin 3, ∑ i : Fin 3, (spatialPartial (a i) j x) ^ 2
  have hp : SpatialTest p := crossDifference_test (ha 0) (ha 1) 0 1
  have hq : SpatialTest q := crossDifference_test (ha 0) (ha 2) 0 2
  have hr : SpatialTest r := crossDifference_test (ha 1) (ha 2) 1 2
  have hGradient : SpatialTest gradientEnergy :=
    SpatialTest.sum Finset.univ (fun j _ =>
      SpatialTest.sum Finset.univ (fun i _ => ((ha i).derivative j).sq))
  have hRows (x : E3) :
      (∑ i : Fin 3, (curlCoeffs a x i) ^ 2) + (divCoeff a x) ^ 2 =
        gradientEnergy x + 2 * (p x + q x + r x) := by
    simp only [divCoeff, gradientEnergy, Fin.sum_univ_three]
    change (spatialPartial (a 2) 1 x - spatialPartial (a 1) 2 x) ^ 2 +
      (spatialPartial (a 0) 2 x - spatialPartial (a 2) 0 x) ^ 2 +
      (spatialPartial (a 1) 0 x - spatialPartial (a 0) 1 x) ^ 2 +
      (-(spatialPartial (a 0) 0 x + spatialPartial (a 1) 1 x + spatialPartial (a 2) 2 x)) ^ 2 = _
    dsimp only [p, q, r, crossDifference]
    ring
  simp_rw [hRows]
  rw [integral_add hGradient.integrable (((hp.add hq).add hr).integrable.const_mul 2),
    integral_const_mul, integral_add (hp.add hq).integrable hr.integrable,
    integral_add hp.integrable hq.integrable]
  have hp0 : (∫ x, p x) = 0 := integral_crossDifference (ha 0) (ha 1) 0 1
  have hq0 : (∫ x, q x) = 0 := integral_crossDifference (ha 0) (ha 2) 0 2
  have hr0 : (∫ x, r x) = 0 := integral_crossDifference (ha 1) (ha 2) 1 2
  simp only [hp0, hq0, hr0, add_zero, mul_zero, gradientEnergy]

private theorem tuple_memLp {ι : Type*} [Fintype ι] (f : ι → E3 → ℝ)
    (hf : ∀ i, SpatialTest (f i)) :
    MemLp (fun x : E3 => (WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ ι)) 2 volume := by
  have hc : Continuous (fun x : E3 => (WithLp.toLp 2 (fun i => f i x) : EuclideanSpace ℝ ι)) :=
    (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp (continuous_pi fun i => (hf i).1.continuous)
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact integrable_finsetSum Finset.univ (fun i _ => (hf i).sq.integrable)

private theorem toLp_sq_norm_integral
    {X Z : Type*} [MeasurableSpace X] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {μ : Measure X} {f : X → Z} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  calc
    ‖hf.toLp f‖ ^ 2 = ⟪hf.toLp f, hf.toLp f⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ∫ x, ⟪hf.toLp f x, hf.toLp f x⟫_ℝ ∂μ := L2.inner_def _ _
    _ = ∫ x, ‖f x‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq]

private theorem norm_toLp_norm
    {X Z : Type*} [MeasurableSpace X] [NormedAddCommGroup Z]
    {μ : Measure X} {f : X → Z} (hf : MemLp f 2 μ) :
    ‖hf.norm.toLp (fun x => ‖f x‖)‖ = ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm f hf.aestronglyMeasurable]

/-- Dominate the original measured row and absorb half of the original jet norm. -/
private theorem absorb_spatial_row
    {X U D W : Type*} [MeasurableSpace X] [NormedAddCommGroup U] [NormedAddCommGroup D]
    [NormedAddCommGroup W] {μ : Measure X}
    {u : X → U} {J : X → D} {Q : X → W}
    (hu : MemLp u 2 μ) (hJ : MemLp J 2 μ) (hQ : MemLp Q 2 μ)
    (hEq : ‖hQ.toLp Q‖ ^ 2 = ‖hJ.toLp J‖ ^ 2) :
    ∀ (F : X → W) (hF : MemLp F 2 μ) (M : ℝ), 0 ≤ M →
      (∀ᵐ x ∂μ, ‖F x - Q x‖ ≤ (1/2 : ℝ) * ‖J x‖ + M * ‖u x‖) →
        ‖hJ.toLp J‖ ≤ 2 * (‖hF.toLp F‖ + M * ‖hu.toLp u‖) := by
  intro F hF M hM hError
  let fMag := fun x : X => ‖F x‖
  let jMag := fun x : X => ‖J x‖
  let uMag := fun x : X => ‖u x‖
  let hFMag : MemLp fMag 2 μ := hF.norm
  let hJMag : MemLp jMag 2 μ := hJ.norm
  let huMag : MemLp uMag 2 μ := hu.norm
  let hHalf : MemLp ((1/2 : ℝ) • jMag) 2 μ := hJMag.const_smul _
  let hWeight : MemLp (M • uMag) 2 μ := huMag.const_smul _
  let hSum := hFMag.add hHalf
  let hMajor := hSum.add hWeight
  have hDom : ∀ᵐ x ∂μ, ‖Q x‖ ≤ ((fMag + (1/2 : ℝ) • jMag) + M • uMag) x := by
    filter_upwards [hError] with x hx
    have ht : ‖Q x‖ ≤ ‖F x‖ + ‖F x - Q x‖ := by
      calc
        ‖Q x‖ = ‖F x - (F x - Q x)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    change ‖Q x‖ ≤ ‖F x‖ + (1/2 : ℝ) * ‖J x‖ + M * ‖u x‖
    linarith only [ht, hx]
  have hEstimate : ‖hQ.toLp Q‖ ≤ ‖hF.toLp F‖ + (1/2 : ℝ) * ‖hJ.toLp J‖ + M * ‖hu.toLp u‖ := by
    calc
      _ ≤ ‖hMajor.toLp ((fMag + (1/2 : ℝ) • jMag) + M • uMag)‖ := by
        rw [Lp.norm_toLp, Lp.norm_toLp]
        exact ENNReal.toReal_mono hMajor.eLpNorm_ne_top (eLpNorm_mono_ae_real hQ.aestronglyMeasurable hDom)
      _ = ‖hFMag.toLp fMag + (1/2 : ℝ) • hJMag.toLp jMag + M • huMag.toLp uMag‖ := by
        rw [show hMajor.toLp _ = hSum.toLp _ + hWeight.toLp _ from MemLp.toLp_add hSum hWeight,
          show hSum.toLp _ = hFMag.toLp _ + hHalf.toLp _ from MemLp.toLp_add hFMag hHalf,
          show hHalf.toLp _ = (1/2 : ℝ) • hJMag.toLp _ from MemLp.toLp_const_smul _ hJMag,
          show hWeight.toLp _ = M • huMag.toLp _ from MemLp.toLp_const_smul _ huMag]
      _ ≤ (‖hFMag.toLp fMag‖ + ‖(1/2 : ℝ) • hJMag.toLp jMag‖) + ‖M • huMag.toLp uMag‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = _ := by
        rw [norm_smul, norm_smul, norm_toLp_norm hF, norm_toLp_norm hJ, norm_toLp_norm hu,
          Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ)), Real.norm_of_nonneg hM]
  have hNorm : ‖hQ.toLp Q‖ = ‖hJ.toLp J‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hEq
  rw [hNorm] at hEstimate
  linarith only [hEstimate]

set_option maxHeartbeats 2000000 in
theorem the_same_original_end_flat_scalar_curl_div_controls_its_actual_first_jet :
    ExpectedWholeB2351 := by
  intro a ha u J curl div Q
  let μ := (volume : Measure E3)
  have hu : MemLp u 2 μ := tuple_memLp a ha
  have hJ : MemLp J 2 μ :=
    tuple_memLp (fun ij : Fin 3 × Fin 3 => spatialPartial (a ij.2) ij.1)
      (fun ij => SpatialTest.derivative (ha ij.2) ij.1)
  have hCurl : MemLp curl 2 μ :=
    tuple_memLp (fun i : Fin 3 => fun x : E3 => curlCoeffs a x i) (curlCoeff_test ha)
  have hDiv : SpatialTest div := divCoeff_test ha
  have hQMeas : AEStronglyMeasurable Q μ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp_aestronglyMeasurable
      (hCurl.aestronglyMeasurable.prodMk hDiv.1.continuous.aestronglyMeasurable)
  have hQPoint (x : E3) : ‖Q x‖ ^ 2 = ‖curl x‖ ^ 2 + (div x) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖curl x‖ ^ 2 + ‖div x‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]
  have hQ : MemLp Q 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hQMeas).2
    simp_rw [hQPoint]
    exact ((memLp_two_iff_integrable_sq_norm hCurl.aestronglyMeasurable).1 hCurl).add hDiv.sq.integrable
  have hQEnergy (x : E3) : ‖Q x‖ ^ 2 =
      (∑ i : Fin 3, (curlCoeffs a x i) ^ 2) + (divCoeff a x) ^ 2 :=
    (hQPoint x).trans (congrArg (fun s : ℝ => s + (div x) ^ 2) (EuclideanSpace.real_norm_sq_eq (curl x)))
  have hJE (x : E3) : ‖J x‖ ^ 2 = ∑ j : Fin 3, ∑ i : Fin 3, (spatialPartial (a i) j x) ^ 2 := by
    calc
      ‖J x‖ ^ 2 = ∑ ij : Fin 3 × Fin 3, (J x ij) ^ 2 := EuclideanSpace.real_norm_sq_eq _
      _ = ∑ j : Fin 3, ∑ i : Fin 3, (J x (j,i)) ^ 2 := Fintype.sum_prod_type _
      _ = _ := rfl
  have hEnergy : ‖hQ.toLp Q‖ ^ 2 = ‖hJ.toLp J‖ ^ 2 := by
    rw [toLp_sq_norm_integral hQ, toLp_sq_norm_integral hJ]
    simp_rw [hQEnergy, hJE]
    exact integrated_spatial_curl_div ha
  exact ⟨hu, hJ, hQ, hEnergy, absorb_spatial_row hu hJ hQ hEnergy⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndFlatScalarCurlDivControlsItsActualFirstJet
