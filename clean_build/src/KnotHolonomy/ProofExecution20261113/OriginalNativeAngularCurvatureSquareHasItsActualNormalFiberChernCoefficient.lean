import KnotHolonomy.ProofExecution20261113.OriginalAngularCutoffHasItsActualUnitNormalDiskPeriod
import KnotHolonomy.ProofExecution20261113.OriginalRawAngularFormReadsItsActualUnitFiberDisk
import KnotHolonomy.ProofExecution20261113.OriginalNativeAngularReferenceHasItsActualRelativeCurvatureCorrection

noncomputable section
open Set MeasureTheory Matrix
open KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
namespace KnotHolonomy.ProofExecution20261113.OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient

def orderedScalarSquare (B : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 6, B (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i) *
    B (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i))
      (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i))

-- Native ordering 01,02,03,23,31,12. The two mixed minors cancel, not each mixed entry.
theorem the_actual_signed_six_shuffle_cancels_the_mixed_rank_one_minor
    (F : Fin 4 → Fin 4 → ℝ) (h c s₀ s₁ a₀ a₁ : ℝ)
    (h₀₁ : F 0 1 = h) (h₂₃ : F 2 3 = c)
    (h₀₂ : F 0 2 = -s₀ * a₀) (h₀₃ : F 0 3 = -s₁ * a₀)
    (h₃₁ : F 3 1 = s₁ * a₁) (h₁₂ : F 1 2 = -s₀ * a₁) :
    orderedScalarSquare F = 2 * h * c := by
  simp [orderedScalarSquare, Fin.sum_univ_succ, ASDGeometry.pairFirst, ASDGeometry.pairSecond,
    ASDGeometry.complementaryPair, h₀₁, h₂₃, h₀₂, h₀₃, h₃₁, h₁₂] <;> ring

def orderedComplexTraceSquare (B : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (∑ i : Fin 6, Matrix.trace (B (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i) *
    B (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i))
      (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)))).re

def pureChernCoordinate (B : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  orderedComplexTraceSquare B / (8 * Real.pi ^ 2)

theorem the_actual_trace_square_keeps_the_normalized_pure_coefficient
    (F : Fin 4 → Fin 4 → ℝ) (H : Matrix (Fin 2) (Fin 2) ℂ) (omega : ℝ)
    (hH : (Matrix.trace (H * H)).re = -2) :
    orderedComplexTraceSquare (fun i j => (-(omega * F i j)) • H) =
      -2 * omega ^ 2 * orderedScalarSquare F := by
  unfold orderedComplexTraceSquare orderedScalarSquare
  have hRe (f : Fin 6 → ℂ) : (∑ i, f i).re = ∑ i, (f i).re := by
    simp [Fin.sum_univ_succ, Complex.add_re]
  rw [hRe, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, hH]
  ring

def actualSquaredCutoffDensity (χ : ℝ → ℝ) (R : ℝ) (z : ℂ) : ℝ :=
  R ^ 2 * (deriv (fun t : ℝ => χ t ^ 2) (R * ‖z‖) / (R * ‖z‖))

theorem scaled_normal_disk_integral_of_radial_curl
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (R : ℝ) (hR : 0 < R) :
    (∫ z in Metric.closedBall (0 : ℂ) 1,
      R ^ 2 * (deriv ψ (R * ‖z‖) / (R * ‖z‖))) =
      (2 * Real.pi) * (ψ R - ψ 0) := by
  let disk : Set ℂ := Metric.closedBall 0 1
  let angles : Set ℝ := Ioo (-Real.pi) Real.pi
  let rectangle : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ angles
  let density : ℂ → ℝ := fun z => R ^ 2 * (deriv ψ (R * ‖z‖) / (R * ‖z‖))
  let radial : ℝ → ℝ := fun s => R * deriv ψ (R * s)
  have hTarget : Complex.polarCoord.target = Ioi (0 : ℝ) ×ˢ angles :=
    Complex.polarCoord_target
  have hSubset : rectangle ⊆ Complex.polarCoord.target := by
    rw [hTarget]
    exact Set.prod_mono (fun _ h => h.1) Subset.rfl
  have hMeasurable : MeasurableSet rectangle := measurableSet_Ioc.prod measurableSet_Ioo
  have hIntegrand (p : ℝ × ℝ) (hp : p ∈ Complex.polarCoord.target) :
      p.1 • disk.indicator density (Complex.polarCoord.symm p) =
        rectangle.indicator (fun q => radial q.1) p := by
    rw [hTarget] at hp
    have ht : 0 < p.1 := hp.1
    have hNorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos ht]
    have hDisk : Complex.polarCoord.symm p ∈ disk ↔ p.1 ≤ 1 := by
      change dist (Complex.polarCoord.symm p) 0 ≤ 1 ↔ p.1 ≤ 1
      rw [dist_zero_right, hNorm]
    by_cases hle : p.1 ≤ 1
    · rw [Set.indicator_of_mem (hDisk.mpr hle),
        Set.indicator_of_mem (show p ∈ rectangle from ⟨⟨ht, hle⟩, hp.2⟩), smul_eq_mul]
      dsimp only [density, radial]
      rw [hNorm]
      field_simp [hR.ne', ht.ne']
    · have hRect : p ∉ rectangle := fun h => hle h.1.2
      rw [Set.indicator_of_notMem (fun h => hle (hDisk.mp h)),
        Set.indicator_of_notMem hRect, smul_zero]
  have hLinear (t : ℝ) : HasDerivAt (fun x : ℝ => R * x) R t := by
    simpa using (hasDerivAt_id t).const_mul R
  have hDeriv (t : ℝ) : HasDerivAt (fun x : ℝ => ψ (R * x)) (radial t) t := by
    dsimp [radial]
    rw [mul_comm R]
    exact ((hψ.differentiable (by simp) (R * t)).hasDerivAt).comp t (hLinear t)
  have hCont : Continuous radial :=
    continuous_const.mul ((hψ.continuous_deriv (by simp)).comp (continuous_const.mul continuous_id))
  have hRadial : (∫ t in Ioc (0 : ℝ) 1, radial t) = ψ R - ψ 0 := by
    rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t)
        (hCont.intervalIntegrable 0 1)]
    simp
  have hAngles : (∫ _ in angles, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    change (volume (Ioo (-Real.pi) Real.pi)).toReal = 2 * Real.pi
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hRectangle : (∫ p in rectangle, radial p.1) =
      (2 * Real.pi) * (ψ R - ψ 0) := by
    rw [Measure.volume_eq_prod]
    have hProd := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      radial (fun _ : ℝ => (1 : ℝ)) (Ioc (0 : ℝ) 1) angles
    simp only [mul_one] at hProd
    rw [hProd, hRadial, hAngles, mul_comm]
  change (∫ z in disk, density z) = _
  calc
    _ = ∫ z, disk.indicator density z := (integral_indicator measurableSet_closedBall).symm
    _ = ∫ p in Complex.polarCoord.target, p.1 • disk.indicator density (Complex.polarCoord.symm p) :=
      (Complex.integral_comp_polarCoord_symm (disk.indicator density)).symm
    _ = ∫ p in Complex.polarCoord.target, rectangle.indicator (fun q => radial q.1) p :=
      setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet hIntegrand
    _ = ∫ p in rectangle, radial p.1 := by
      rw [integral_indicator hMeasurable, Measure.restrict_restrict_of_subset hSubset]
    _ = _ := hRectangle

theorem the_same_squared_cutoff_signed_normal_integral
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (R : ℝ) (hR : 0 < R)
    (zero : χ 0 = 1) (outer : χ R = 0) :
    (∫ z in Metric.closedBall (0 : ℂ) 1, actualSquaredCutoffDensity χ R z) =
      -(2 * Real.pi) := by
  exact (scaled_normal_disk_integral_of_radial_curl (fun t => χ t ^ 2) (hχ.pow 2) R hR).trans
    (by rw [zero, outer]; ring)

theorem the_squared_cutoff_has_its_literal_ordered_native_curl
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (z : ℂ) (hz : z ≠ 0) :
    fderiv ℝ (fun w : ℂ => χ ‖w‖ ^ 2 * (w.re / ‖w‖ ^ 2)) z (1 : ℂ) -
      fderiv ℝ (fun w : ℂ => χ ‖w‖ ^ 2 * (-w.im / ‖w‖ ^ 2)) z Complex.I =
        deriv (fun t : ℝ => χ t ^ 2) ‖z‖ / ‖z‖ :=
  OriginalAngularCutoffHasItsActualUnitNormalDiskPeriod.the_normal_angular_cutoff_has_its_literal_curl
    (fun t => χ t ^ 2) (hχ.pow 2) z hz


section ResidueRead

open KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Bundle Manifold

private def residueCLM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (P : V →L[ℂ] V) : V →L[ℂ] V :=
  Complex.I • ((2 : ℂ) • P - ContinuousLinearMap.id ℂ V)

private theorem residueCLM_involution_negative
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (P : V →L[ℂ] V)
    (hp : ∀ x, P (P x) = P x) (x : V) :
    residueCLM P (residueCLM P x) = -x := by
  let J : V →L[ℂ] V := (2 : ℂ) • P - ContinuousLinearMap.id ℂ V
  have hJ (y : V) : J y = (2 : ℂ) • P y - y := rfl
  have hJP : J (P x) = P x := by
    rw [hJ, hp, two_smul, add_sub_cancel_right]
  have hJJ : J (J x) = x := by
    nth_rw 2 [hJ]
    rw [map_sub, map_smul, hJP, hJ]
    abel
  change Complex.I • J (Complex.I • J x) = -x
  rw [map_smul, smul_smul, Complex.I_mul_I, hJJ, neg_one_smul]

private theorem complement_projection_coefficient_reverses_residue
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (P : V →L[ℂ] V) :
    residueCLM (ContinuousLinearMap.id ℂ V - P) = -residueCLM P := by
  ext x
  change Complex.I • ((2 : ℂ) • (x - P x) - x) =
    -(Complex.I • ((2 : ℂ) • P x - x))
  rw [← smul_neg, two_smul, two_smul]
  congr 1
  abel

private abbrev orderedModelBasis : OrthonormalBasis (Fin 2) ℂ SU2Model :=
  EuclideanSpace.basisFun (Fin 2) ℂ

private def modelMatrixRead (L : SU2Model →L[ℂ] SU2Model) : Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toMatrix orderedModelBasis.toBasis orderedModelBasis.toBasis L.toLinearMap

private theorem modelMatrixRead_value (L : SU2Model →L[ℂ] SU2Model) (i j : Fin 2) :
    modelMatrixRead L i j = L (orderedModelBasis j) i := by
  rw [modelMatrixRead, LinearMap.toMatrix_apply]
  change orderedModelBasis.repr (L (orderedModelBasis j)) i = _
  rw [EuclideanSpace.basisFun_repr]

universe uNative
theorem the_original_canonical_residue_square_is_minus_identity_and_trace_minus_two
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{uNative} disk ν omega) (q : Completion.Ambient disk)
    (hq : q ∈ S.normalReduction.neighborhood) :
    let T := ASDCharacteristicNumbers.ambientFiberCoordinates S.bundle q
    let H₀ : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
      T (ASDReference.residueAction S.bundle S.normalReduction ⟨q,hq⟩
        (T.symm (EuclideanSpace.basisFun (Fin 2) ℂ j))) i
    H₀ * H₀ = -1 ∧ (Matrix.trace (H₀ * H₀)).re = -2 := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.bundle.bundle.normedFiber
  letI := S.bundle.bundle.hermitianFiber
  intro T H₀
  let P := S.normalReduction.projection ⟨q,hq⟩
  let L : SU2Model →L[ℂ] SU2Model :=
    T.toContinuousLinearMap.comp ((residueCLM P).comp T.symm.toContinuousLinearMap)
  have hread : H₀ = modelMatrixRead L := by
    ext i j
    rw [modelMatrixRead_value]
    rfl
  have hComposition : L.toLinearMap.comp L.toLinearMap =
      (-1 : ℂ) • (LinearMap.id : SU2Model →ₗ[ℂ] SU2Model) := by
    ext y : 1
    simp only [LinearMap.smul_apply, LinearMap.id_apply, neg_one_smul]
    change T (residueCLM P (T.symm (T (residueCLM P (T.symm y))))) = -y
    rw [T.symm_apply_apply, residueCLM_involution_negative P (S.normalReduction.idempotent ⟨q,hq⟩),
      map_neg, T.apply_symm_apply]
  let b := orderedModelBasis.toBasis
  have hmul : LinearMap.toMatrix b b (L.toLinearMap.comp L.toLinearMap) =
      modelMatrixRead L * modelMatrixRead L :=
    LinearMap.toMatrix_mul b L.toLinearMap L.toLinearMap
  have hI : LinearMap.toMatrix b b (LinearMap.id : SU2Model →ₗ[ℂ] SU2Model) = 1 :=
    LinearMap.toMatrix_one b
  have hsq : H₀ * H₀ = -1 := by
    rw [hread, ← hmul, hComposition, map_smul, hI, neg_one_smul]
  refine ⟨hsq, ?_⟩
  rw [hsq, Matrix.trace_neg]
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

def actualWeylCoefficient (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) ℂ) * A * !![0,-1;1,0]

theorem the_same_pure_trace_square_is_unchanged_by_the_native_Weyl_exchange
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (actualWeylCoefficient A * actualWeylCoefficient B) = Matrix.trace (A * B) := by
  have hLeft : (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0,1;-1,0] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  let W : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;-1,0]
  let V : Matrix (Fin 2) (Fin 2) ℂ := !![0,-1;1,0]
  have h : V * W = 1 := hLeft
  change Matrix.trace ((W*A*V)*(W*B*V)) = _
  calc
    _ = Matrix.trace (W*(A*B)*V) := by
      congr 1
      calc
        (W * A * V) * (W * B * V) = W * A * (V * W) * B * V := by simp only [mul_assoc]
        _ = _ := by rw [h, mul_one, mul_assoc W A B]
    _ = Matrix.trace (A*B) := by
      rw [Matrix.trace_mul_comm, ← mul_assoc, h, one_mul]

end ResidueRead

section AngularCoefficientRows
open Filter Bundle Manifold ContinuousLinearMap
open scoped _root_.Topology Manifold
open KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open private b2898_baseCLM b2898_baseCLM_apply from
  KnotHolonomy.ProofExecution20261113.OriginalNativeAngularReferenceHasItsActualRelativeCurvatureCorrection

private abbrev e4 := EuclideanSpace.basisFun (Fin 4) ℝ
private abbrev e2 := EuclideanSpace.basisFun (Fin 2) ℝ

private theorem basisCoordinate {n : ℕ} (i j : Fin n) :
    (EuclideanSpace.basisFun (Fin n) ℝ i) j = if j = i then 1 else 0 := by
  rw [EuclideanSpace.basisFun_apply]
  exact PiLp.single_apply (p := 2) (ι := Fin n) (𝕜 := ℝ) i 1 j

private def normalComplexCLM : Model 4 →L[ℝ] ℂ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight Complex.I

private theorem normalComplexCLM_apply (z : Model 4) :
    normalComplexCLM z = (z 2 : ℂ) + (z 3 : ℂ) * Complex.I := by
  change (z 2 : ℝ) • (1 : ℂ) + (z 3 : ℝ) • Complex.I = _
  simp [Complex.real_smul]

private theorem baseAtBasis :
    b2898_baseCLM (e4 0) = e2 0 ∧ b2898_baseCLM (e4 1) = e2 1 ∧
    b2898_baseCLM (e4 2) = 0 ∧ b2898_baseCLM (e4 3) = 0 := by
  simp [b2898_baseCLM_apply, ASDGeometry.baseCoordinates, basisCoordinate, e4]

private theorem complexAtBasis :
    normalComplexCLM (e4 0) = 0 ∧ normalComplexCLM (e4 1) = 0 ∧
    normalComplexCLM (e4 2) = 1 ∧ normalComplexCLM (e4 3) = Complex.I := by
  simp [normalComplexCLM_apply, basisCoordinate, e4]

private theorem radiusAtComplex (z : Model 4) :
    ASDGeometry.normalRadius z = ‖normalComplexCLM z‖ := by
  rw [normalComplexCLM_apply]
  exact (Complex.norm_add_mul_I (z 2) (z 3)).symm

private theorem polarNorm_smoothAt {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := by
  have hsq : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖ ^ 2) z := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.contDiffAt.mul Complex.reCLM.contDiff.contDiffAt).add
      (Complex.imCLM.contDiff.contDiffAt.mul Complex.imCLM.contDiff.contDiffAt)
  have q := (Real.contDiffAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).comp z hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using q

private def radial (χ : ℝ → ℝ) (z : ℂ) : ℝ := χ ‖z‖
private def circleRow0 (χ : ℝ → ℝ) (z : ℂ) : ℝ := χ ‖z‖ * (-z.im / ‖z‖ ^ 2)
private def circleRow1 (χ : ℝ → ℝ) (z : ℂ) : ℝ := χ ‖z‖ * (z.re / ‖z‖ ^ 2)

private theorem radial_smoothAt (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (radial χ) w :=
  hχ.contDiffAt.comp w (polarNorm_smoothAt hw)

private theorem circleRows_smoothAt (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (circleRow0 χ) w ∧ ContDiffAt ℝ ∞ (circleRow1 χ) w := by
  have hden : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y‖ ^ 2) w := (polarNorm_smoothAt hw).pow 2
  have hne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  exact ⟨(radial_smoothAt χ hχ hw).mul
      ((Complex.imCLM.contDiff.contDiffAt.neg).div hden hne),
    (radial_smoothAt χ hχ hw).mul (Complex.reCLM.contDiff.contDiffAt.div hden hne)⟩

private theorem evaluatedDerivative
    {η : Model 4 → Model 4 →L[ℝ] ℝ} {z : Model 4}
    (hη : DifferentiableAt ℝ η z) (v w : Model 4) :
    fderiv ℝ (fun y => η y w) z v = (fderiv ℝ η z v) w := by
  have h := congrArg (fun f : Model 4 →L[ℝ] ℝ => f v)
    ((hη.hasFDerivAt.clm_apply (hasFDerivAt_const w z)).fderiv)
  simpa only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply] using h

private theorem composedCLMDeriv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    (f : F → ℝ) (x u : E) (h : DifferentiableAt ℝ f (L x)) :
    fderiv ℝ (fun y => f (L y)) x u = fderiv ℝ f (L x) (L u) := by
  have e := congrArg (fun T : E →L[ℝ] ℝ => T u) ((h.hasFDerivAt.comp x L.hasFDerivAt).fderiv)
  exact e

private theorem horizontalRowDerivative
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) (z u : Model 4) (w : Model 2) (hz : normalComplexCLM z ≠ 0) :
    fderiv ℝ (fun y => radial χ (normalComplexCLM y) * a (b2898_baseCLM y) w) z u =
      fderiv ℝ (radial χ) (normalComplexCLM z) (normalComplexCLM u) * a (b2898_baseCLM z) w +
      radial χ (normalComplexCLM z) * (fderiv ℝ a (b2898_baseCLM z) (b2898_baseCLM u)) w := by
  have hχ0 := ((radial_smoothAt χ hχ hz).differentiableAt (by simp)).hasFDerivAt.comp z
    normalComplexCLM.hasFDerivAt
  have ha0 : DifferentiableAt ℝ a (b2898_baseCLM z) := ha.differentiable (by simp) _
  have ha1 := (ha0.hasFDerivAt.comp z b2898_baseCLM.hasFDerivAt).clm_apply (hasFDerivAt_const w z)
  have h := congrArg (fun L : Model 4 →L[ℝ] ℝ => L u) ((hχ0.mul ha1).fderiv)
  have hp : ((fun y : Model 4 => radial χ (normalComplexCLM y)) *
      (fun y : Model 4 => a (b2898_baseCLM y) w)) =
      (fun y : Model 4 => radial χ (normalComplexCLM y) * a (b2898_baseCLM y) w) := by
    funext y
    rfl
  simp only [Function.comp_def] at h
  rw [hp] at h
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.zero_apply,
    map_zero, zero_add, ContinuousLinearMap.flip_apply, _root_.smul_apply, smul_eq_mul, Pi.mul_apply,
    add_comm, mul_comm] using h

private def orderedDerivative
    (η : Model 4 → Model 4 →L[ℝ] ℝ) (z : Model 4) (i j : Fin 4) : ℝ :=
  (fderiv ℝ η z (e4 i)) (e4 j) - (fderiv ℝ η z (e4 j)) (e4 i)

def normalCurvatureRead
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (x : Model 2) : ℝ :=
  (fderiv ℝ a x (e2 0)) (e2 1) - (fderiv ℝ a x (e2 1)) (e2 0)

theorem the_actual_local_angular_derivative_has_its_ordered_square_coefficient
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) (η : Model 4 → Model 4 →L[ℝ] ℝ) (z : Model 4)
    (hη : DifferentiableAt ℝ η z) (hw : normalComplexCLM z ≠ 0)
    (g₀ : (fun y => η y (e4 0)) =ᶠ[𝓝 z]
      fun y => radial χ (normalComplexCLM y) * a (b2898_baseCLM y) (e2 0))
    (g₁ : (fun y => η y (e4 1)) =ᶠ[𝓝 z]
      fun y => radial χ (normalComplexCLM y) * a (b2898_baseCLM y) (e2 1))
    (g₂ : (fun y => η y (e4 2)) =ᶠ[𝓝 z] fun y => circleRow0 χ (normalComplexCLM y))
    (g₃ : (fun y => η y (e4 3)) =ᶠ[𝓝 z] fun y => circleRow1 χ (normalComplexCLM y)) :
    orderedScalarSquare (orderedDerivative η z) =
      normalCurvatureRead a (b2898_baseCLM z) *
        (deriv (fun t : ℝ => χ t ^ 2) ‖normalComplexCLM z‖ / ‖normalComplexCLM z‖) := by
  obtain ⟨B₀, B₁, B₂, B₃⟩ := baseAtBasis
  obtain ⟨N₀, N₁, N₂, N₃⟩ := complexAtBasis
  obtain ⟨hr₀, hr₁⟩ := circleRows_smoothAt χ hχ hw
  have F₀ (i : Fin 4) : (fderiv ℝ η z (e4 i)) (e4 0) = (
fderiv ℝ (radial χ) (normalComplexCLM z) (normalComplexCLM (e4 i)) * a (b2898_baseCLM z) (e2 0) +
      radial χ (normalComplexCLM z) * (fderiv ℝ a (b2898_baseCLM z) (b2898_baseCLM (e4 i))) (e2 0)) := by
    rw [← evaluatedDerivative hη, g₀.fderiv_eq (𝕜 := ℝ), horizontalRowDerivative χ hχ a ha z (e4 i) (e2 0) hw]
  have F₁ (i : Fin 4) : (fderiv ℝ η z (e4 i)) (e4 1) = (
fderiv ℝ (radial χ) (normalComplexCLM z) (normalComplexCLM (e4 i)) * a (b2898_baseCLM z) (e2 1) +
      radial χ (normalComplexCLM z) * (fderiv ℝ a (b2898_baseCLM z) (b2898_baseCLM (e4 i))) (e2 1)) := by
    rw [← evaluatedDerivative hη, g₁.fderiv_eq (𝕜 := ℝ), horizontalRowDerivative χ hχ a ha z (e4 i) (e2 1) hw]
  have F₂ (i : Fin 4) : (fderiv ℝ η z (e4 i)) (e4 2) =
      fderiv ℝ (circleRow0 χ) (normalComplexCLM z) (normalComplexCLM (e4 i)) := by
    rw [← evaluatedDerivative hη, g₂.fderiv_eq (𝕜 := ℝ),
      composedCLMDeriv _ _ _ _ (hr₀.differentiableAt (by simp))]
  have F₃ (i : Fin 4) : (fderiv ℝ η z (e4 i)) (e4 3) =
      fderiv ℝ (circleRow1 χ) (normalComplexCLM z) (normalComplexCLM (e4 i)) := by
    rw [← evaluatedDerivative hη, g₃.fderiv_eq (𝕜 := ℝ),
      composedCLMDeriv _ _ _ _ (hr₁.differentiableAt (by simp))]
  let j₀ := fderiv ℝ (radial χ) (normalComplexCLM z) (1 : ℂ)
  let j₁ := fderiv ℝ (radial χ) (normalComplexCLM z) Complex.I
  let c := deriv χ ‖normalComplexCLM z‖ / ‖normalComplexCLM z‖
  have hCurl := OriginalAngularCutoffHasItsActualUnitNormalDiskPeriod.the_normal_angular_cutoff_has_its_literal_curl
    χ hχ (normalComplexCLM z) hw
  have hsq (r : ℝ) : deriv (fun t : ℝ => χ t ^ 2) r = 2 * χ r * deriv χ r := by
    have H := ((hχ.differentiable (by simp) r).hasDerivAt).fun_pow 2
    simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using H.deriv
  rw [the_actual_signed_six_shuffle_cancels_the_mixed_rank_one_minor
    (orderedDerivative η z) (radial χ (normalComplexCLM z) * normalCurvatureRead a (b2898_baseCLM z))
    c j₀ j₁ (a (b2898_baseCLM z) (e2 0)) (a (b2898_baseCLM z) (e2 1))]
  · unfold radial c
    rw [hsq]
    ring
  · rw [orderedDerivative, F₁, F₀, B₀, B₁, N₀, N₁]
    simp [normalCurvatureRead]
    ring
  · rw [orderedDerivative, F₃ 2, F₂ 3, N₂, N₃]
    unfold circleRow0 circleRow1 c
    exact hCurl
  · rw [orderedDerivative, F₂ 0, F₀ 2, B₂, N₀, N₂]
    simp [j₀] <;> ring
  · rw [orderedDerivative, F₃ 0, F₀ 3, B₃, N₀, N₃]
    simp [j₁] <;> ring
  · rw [orderedDerivative, F₁ 3, F₃ 1, B₃, N₁, N₃]
    simp [j₁] <;> ring
  · rw [orderedDerivative, F₂ 1, F₁ 2, B₂, N₁, N₂]
    simp [j₀] <;> ring

end AngularCoefficientRows

section ActualNormalReversal

-- This is exactly the real differential of complex conjugation, in the two
-- original normal directions 1, then I.  No fiber matrix is changed here.
def actualNormalReflection : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (1 : ℂ) - Complex.imCLM.smulRight Complex.I

theorem actualNormalReflection_apply (z : ℂ) : actualNormalReflection z = star z := by
  apply Complex.ext
  · change ((z.re : ℝ) • (1 : ℂ) - (z.im : ℝ) • Complex.I).re = _
    simp [Complex.real_smul, Complex.mul_re]
  · change ((z.re : ℝ) • (1 : ℂ) - (z.im : ℝ) • Complex.I).im = _
    simp [Complex.real_smul, Complex.mul_im]

def actualNormalReflectionDerivativeMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j =>
    let w : ℂ := if j = 0 then 1 else Complex.I
    let u := (fderiv ℝ actualNormalReflection 0) w
    if i = 0 then u.re else u.im

theorem actualNormalReflection_has_its_literal_negative_determinant :
    Matrix.det actualNormalReflectionDerivativeMatrix = -1 := by
  have hh : actualNormalReflectionDerivativeMatrix =
      (!![1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [actualNormalReflectionDerivativeMatrix, actualNormalReflection.fderiv,
        actualNormalReflection_apply]
  rw [hh]
  norm_num [Matrix.det_fin_two]

end ActualNormalReversal


section HorizontalRead
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

def localNormalCurvaturePair (a : Model 2 → Model 2 →L[ℝ] ℝ) (x v w : Model 2) : ℝ :=
  (fderiv ℝ a x v) w - (fderiv ℝ a x w) v

private theorem base_vector_expansion (v : Model 2) :
    v = v 0 • (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
      v 1 • (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  let e : OrthonormalBasis (Fin 2) ℝ (Model 2) := EuclideanSpace.basisFun (Fin 2) ℝ
  simpa only [Fin.sum_univ_two, EuclideanSpace.basisFun_repr, e] using (e.sum_repr v).symm

theorem the_same_native_normal_curvature_coefficient_reads_the_ordered_horizontal_pair
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (x v w : Model 2) :
    localNormalCurvaturePair a x v w = (v 0 * w 1 - v 1 * w 0) * normalCurvatureRead a x := by
  unfold localNormalCurvaturePair
  conv_lhs => rw [base_vector_expansion v, base_vector_expansion w]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, normalCurvatureRead, e2]
  ring

end HorizontalRead

section OriginalGeometry

open Set Filter Bundle Manifold ContinuousLinearMap
open KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold Bundle
open private b2898_baseCLM b2898_baseCLM_apply from
  KnotHolonomy.ProofExecution20261113.OriginalNativeAngularReferenceHasItsActualRelativeCurvatureCorrection

universe uGeom
def nativeDiskCoordinates (x : Model 2) (w : ℂ) : Model 4 :=
  x 0 • e4 0 + x 1 • e4 1 + (w.re • e4 2 + w.im • e4 3)

private theorem nativeDisk_normal (x : Model 2) (w : ℂ) :
    normalComplexCLM (nativeDiskCoordinates x w) = w := by
  rw [normalComplexCLM_apply]
  have h₂ : (nativeDiskCoordinates x w) 2 = w.re := by norm_num [nativeDiskCoordinates,e4,basisCoordinate]
  have h₃ : (nativeDiskCoordinates x w) 3 = w.im := by norm_num [nativeDiskCoordinates,e4,basisCoordinate]
  rw [h₂,h₃]
  exact Complex.re_add_im w

private theorem nativeDisk_base (x : Model 2) (w : ℂ) :
    b2898_baseCLM (nativeDiskCoordinates x w) = x := by
  obtain ⟨B₀,B₁,B₂,B₃⟩ := baseAtBasis
  unfold nativeDiskCoordinates
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    B₀, B₁, B₂, B₃]
  simp only [smul_zero, add_zero]
  exact (base_vector_expansion x).symm

private theorem nativeDisk_base_read (x : Model 2) (w : ℂ) :
    ASDGeometry.baseCoordinates (nativeDiskCoordinates x w) = x := by
  rw [← b2898_baseCLM_apply, nativeDisk_base]

private theorem nativeNonaxis_of_norm {z : Model 4} (hz : normalComplexCLM z ≠ 0) :
    ¬ (z 2 = 0 ∧ z 3 = 0) := by
  rintro ⟨h₂,h₃⟩
  exact hz (by simp [normalComplexCLM_apply,h₂,h₃])

private theorem nativeNorm_of_nonaxis {z : Model 4} (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    normalComplexCLM z ≠ 0 := by
  intro h
  apply hz
  rw [normalComplexCLM_apply] at h
  constructor
  · simpa [Complex.mul_re] using congrArg Complex.re h
  · simpa [Complex.mul_im] using congrArg Complex.im h

private theorem squaredCutoff_deriv (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (r : ℝ) :
    deriv (fun t : ℝ => χ t ^ 2) r = 2 * χ r * deriv χ r := by
  have H := ((hχ.differentiable (by simp) r).hasDerivAt).fun_pow 2
  simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using H.deriv

private theorem actual_offReduction_cutoff_zero
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{uGeom} d ν omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (z : Model 4) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let C := S.metricData.normalCharts s
    ∀ (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      (ASDGeometry.normalChartPoint G C z hz hn).val ∉ S.normalReduction.neighborhood →
      S.cutoff ‖normalComplexCLM z‖ = 0 := by
  intro G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro C hz hn hr
  let b := normalComplexCLM z
  let w : ℂ := b * Complex.I
  have hb : b ≠ 0 := nativeNorm_of_nonaxis hn
  have hV₀ := OriginalRawAngularFormReadsItsActualUnitFiberDisk.the_same_raw_angular_form_has_its_actual_vertical_read
    S hS s z hz hn w
  have hV : S.angularForm (ASDGeometry.normalChartPoint G C z hz hn)
      (ASDGeometry.normalChartVector G C z hz hn (w.re • e4 2 + w.im • e4 3)) =
    S.cutoff ‖b‖ * ((b.re * w.im - b.im * w.re) / ‖b‖ ^ 2) := by
    dsimp only [b]
    rw [normalComplexCLM_apply]
    with_unfolding_all exact hV₀
  have hRat : (b.re * w.im - b.im * w.re) / ‖b‖ ^ 2 = 1 := by
    apply (div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb))).2
    simp only [w, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_sub, Complex.sq_norm, Complex.normSq_apply, one_mul]
    ring
  rw [hS.angular.2.2.2.2.1 _ hr, _root_.zero_apply, hRat, mul_one] at hV
  exact hV.symm

private theorem actualAngularRowsOnChart
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{uGeom} d ν omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d)
    (η : Model 4 → Model 4 →L[ℝ] ℝ) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let C := S.metricData.normalCharts s
    (∀ y (hy : y ∈ C.chart.source) (hn : ¬ (y 2 = 0 ∧ y 3 = 0)),
      ContDiffAt ℝ ∞ η y ∧ ∀ u : Model 4,
      η y u = S.angularForm (ASDGeometry.normalChartPoint G C y hy hn)
        (ASDGeometry.normalChartVector G C y hy hn u)) →
    ∀ z ∈ C.chart.source, normalComplexCLM z ≠ 0 →
      orderedScalarSquare (orderedDerivative η z) =
        normalCurvatureRead (S.metricData.normalConnections s) (ASDGeometry.baseCoordinates z) *
          (deriv (fun t : ℝ => S.cutoff t ^ 2) ‖normalComplexCLM z‖ / ‖normalComplexCLM z‖) := by
  intro G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro C hη z hz hw
  let a := S.metricData.normalConnections s
  have hOpen : IsOpen {y : Model 4 | normalComplexCLM y ≠ 0} :=
    (isOpen_ne : IsOpen {w : ℂ | w ≠ 0}).preimage normalComplexCLM.continuous
  have ho := C.chart.open_source.mem_nhds hz
  have hn := hOpen.mem_nhds hw
  obtain ⟨B₀, B₁, _, _⟩ := baseAtBasis
  have first (y : Model 4) (hy : y ∈ C.chart.source) (hn : normalComplexCLM y ≠ 0) :
      η y (e4 0) = radial S.cutoff (normalComplexCLM y) * a (b2898_baseCLM y) (e2 0) := by
    have hoff := nativeNonaxis_of_norm hn
    have hA : ASDGeometry.angularCoefficient y (e4 0) = 0 := by
      simp [ASDGeometry.angularCoefficient, e4, basisCoordinate]
    rw [(hη y hy hoff).2, hS.angular.2.2.2.2.2, radiusAtComplex, hA, zero_add]
    rw [← b2898_baseCLM_apply, ← b2898_baseCLM_apply, B₀] <;> rfl
  have second (y : Model 4) (hy : y ∈ C.chart.source) (hn : normalComplexCLM y ≠ 0) :
      η y (e4 1) = radial S.cutoff (normalComplexCLM y) * a (b2898_baseCLM y) (e2 1) := by
    have hoff := nativeNonaxis_of_norm hn
    have hA : ASDGeometry.angularCoefficient y (e4 1) = 0 := by
      simp [ASDGeometry.angularCoefficient, e4, basisCoordinate]
    rw [(hη y hy hoff).2, hS.angular.2.2.2.2.2, radiusAtComplex, hA, zero_add]
    rw [← b2898_baseCLM_apply, ← b2898_baseCLM_apply, B₁] <;> rfl
  have third (y : Model 4) (hy : y ∈ C.chart.source) (hn : normalComplexCLM y ≠ 0) :
      η y (e4 2) = circleRow0 S.cutoff (normalComplexCLM y) := by
    have hoff := nativeNonaxis_of_norm hn
    rw [(hη y hy hoff).2]
    have f := OriginalRawAngularFormReadsItsActualUnitFiberDisk.the_same_raw_angular_form_has_its_actual_vertical_read
      S hS s y hy hoff (1 : ℂ)
    simpa [normalComplexCLM_apply, circleRow0, e4] using f
  have fourth (y : Model 4) (hy : y ∈ C.chart.source) (hn : normalComplexCLM y ≠ 0) :
      η y (e4 3) = circleRow1 S.cutoff (normalComplexCLM y) := by
    have hoff := nativeNonaxis_of_norm hn
    rw [(hη y hy hoff).2]
    have f := OriginalRawAngularFormReadsItsActualUnitFiberDisk.the_same_raw_angular_form_has_its_actual_vertical_read
      S hS s y hy hoff Complex.I
    simpa [normalComplexCLM_apply, circleRow1, e4] using f
  rw [← b2898_baseCLM_apply]
  apply the_actual_local_angular_derivative_has_its_ordered_square_coefficient S.cutoff
    hS.angular.2.1 a (hS.metric.2.1.2.1 s) η z
    ((hη z hz (nativeNonaxis_of_norm hw)).1.differentiableAt (by simp)) hw
  · filter_upwards [ho,hn] with y hy hn using first y hy hn
  · filter_upwards [ho,hn] with y hy hn using second y hy hn
  · filter_upwards [ho,hn] with y hy hn using third y hy hn
  · filter_upwards [ho,hn] with y hy hn using fourth y hy hn

end OriginalGeometry

section Whole
open Set Filter Bundle Manifold ContinuousLinearMap
open KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold Bundle

universe uWhole

def originalAngularPureMatrix
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{uWhole} d ν omega) (s : Completion.Surface d)
    (eta : Model 4 → Model 4 →L[ℝ] ℝ) (z : Model 4) (i j : Fin 4) :
    Matrix (Fin 2) (Fin 2) ℂ := by
  classical
  let G := S.completion
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  let C := S.metricData.normalCharts s
  exact if hz : z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0) then
    let q := ASDGeometry.normalChartPoint G C z hz.1 hz.2
    if hR : q.val ∈ S.normalReduction.neighborhood then
      let T := ASDCharacteristicNumbers.ambientFiberCoordinates E q.val
      let H₀ : Matrix (Fin 2) (Fin 2) ℂ := fun k l =>
        T (ASDReference.residueAction E S.normalReduction ⟨q.val,hR⟩
          (T.symm (EuclideanSpace.basisFun (Fin 2) ℂ l))) k
      (-(omega * orderedDerivative eta z i j)) • H₀
    else 0
  else 0

private theorem pureChernCoordinate_zero :
    pureChernCoordinate (fun _ _ => (0 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  simp [pureChernCoordinate, orderedComplexTraceSquare]

private theorem originalPurePointwise
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{uWhole} d ν omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (eta : Model 4 → Model 4 →L[ℝ] ℝ) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let C := S.metricData.normalCharts s
    (∀ y (hy : y ∈ C.chart.source) (hn : ¬ (y 2 = 0 ∧ y 3 = 0)),
      ContDiffAt ℝ ∞ eta y ∧ ∀ v : Model 4,
      eta y v = S.angularForm (ASDGeometry.normalChartPoint G C y hy hn)
        (ASDGeometry.normalChartVector G C y hy hn v)) →
    ∀ z ∈ C.chart.source,
      pureChernCoordinate (originalAngularPureMatrix S s eta z) =
        (-2 * omega ^ 2 / (8 * Real.pi ^ 2)) *
          normalCurvatureRead (S.metricData.normalConnections s) (ASDGeometry.baseCoordinates z) *
          (deriv (fun t : ℝ => S.cutoff t ^ 2) ‖normalComplexCLM z‖ / ‖normalComplexCLM z‖) := by
  classical
  intro G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  intro C hη z hZ
  by_cases n : ¬ (z 2 = 0 ∧ z 3 = 0)
  · let q := ASDGeometry.normalChartPoint G C z hZ n
    by_cases hr : q.val ∈ S.normalReduction.neighborhood
    · let T := ASDCharacteristicNumbers.ambientFiberCoordinates E q.val
      let H₀ : Matrix (Fin 2) (Fin 2) ℂ := fun k l =>
        T (ASDReference.residueAction E S.normalReduction ⟨q.val,hr⟩
          (T.symm (EuclideanSpace.basisFun (Fin 2) ℂ l))) k
      have H : (Matrix.trace (H₀ * H₀)).re = -2 :=
        (the_original_canonical_residue_square_is_minus_identity_and_trace_minus_two S q.val hr).2
      have hrows : originalAngularPureMatrix S s eta z =
          fun i j => (-(omega * orderedDerivative eta z i j)) • H₀ := by
        funext i j
        unfold originalAngularPureMatrix
        rw [dif_pos (show z ∈ (S.metricData.normalCharts s).chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0) from ⟨hZ,n⟩)]
        rw [dif_pos hr]
      rw [hrows, pureChernCoordinate, the_actual_trace_square_keeps_the_normalized_pure_coefficient _ _ _ H,
        actualAngularRowsOnChart S hS s eta hη z hZ (nativeNorm_of_nonaxis n)]
      ring
    · have hrows : originalAngularPureMatrix S s eta z = fun _ _ => 0 := by
        funext i j
        unfold originalAngularPureMatrix
        rw [dif_pos (show z ∈ (S.metricData.normalCharts s).chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0) from ⟨hZ,n⟩)]
        rw [dif_neg hr]
      have cut := actual_offReduction_cutoff_zero S hS s z hZ n hr
      rw [hrows, pureChernCoordinate_zero, squaredCutoff_deriv _ hS.angular.2.1, cut]
      simp
  · have hz : z 2 = 0 ∧ z 3 = 0 := not_not.mp n
    have hrows : originalAngularPureMatrix S s eta z = fun _ _ => 0 := by
      funext i j
      unfold originalAngularPureMatrix
      rw [dif_neg (fun h => n h.2)]
    rw [hrows, pureChernCoordinate_zero, normalComplexCLM_apply, hz.1, hz.2]
    simp

private theorem scaledMemClosedDisk
    {z : ℂ} (hZ : z ∈ Metric.closedBall (0 : ℂ) 1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (ρ : ℂ) * z ∈ Metric.closedBall (0 : ℂ) ρ := by
  have hz : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hZ
  rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hz hρ.le

private theorem actualPureFiberIntegral
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{uWhole} d ν omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) (eta : Model 4 → Model 4 →L[ℝ] ℝ) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let C := S.metricData.normalCharts s
    (∀ y (hy : y ∈ C.chart.source) (hn : ¬ (y 2 = 0 ∧ y 3 = 0)),
      ContDiffAt ℝ ∞ eta y ∧ ∀ v : Model 4,
      eta y v = S.angularForm (ASDGeometry.normalChartPoint G C y hy hn)
        (ASDGeometry.normalChartVector G C y hy hn v)) →
    ∀ (x : Model 2) (ρ : ℝ), 0 < ρ → S.cutoff ρ = 0 →
      (∀ w ∈ Metric.closedBall (0 : ℂ) ρ, nativeDiskCoordinates x w ∈ C.chart.source) →
      (∫ w in Metric.closedBall (0 : ℂ) 1, ρ ^ 2 *
        pureChernCoordinate (originalAngularPureMatrix S s eta
          (nativeDiskCoordinates x ((ρ : ℂ) * w)))) =
        ((omega ^ 2) / (2 * Real.pi)) * normalCurvatureRead (S.metricData.normalConnections s) x := by
  intro G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro C hη x ρ hρ hcut hchart
  obtain ⟨ε,hε,hplat⟩ := hS.angular.2.2.1
  have cutoff₀ := hplat 0 le_rfl hε.le
  let k := (-2 * omega ^ 2 / (8 * Real.pi ^ 2)) *
    normalCurvatureRead (S.metricData.normalConnections s) x
  calc
    _ = ∫ w in Metric.closedBall (0 : ℂ) 1, k * actualSquaredCutoffDensity S.cutoff ρ w := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro w hw
      let v := (ρ : ℂ) * w
      have hZ := hchart v (scaledMemClosedDisk hw hρ)
      change ρ ^ 2 * pureChernCoordinate (originalAngularPureMatrix S s eta
        (nativeDiskCoordinates x v)) = k * actualSquaredCutoffDensity S.cutoff ρ w
      rw [originalPurePointwise S hS s eta hη (nativeDiskCoordinates x v) hZ,
        nativeDisk_base_read, nativeDisk_normal]
      dsimp only [k, actualSquaredCutoffDensity, v]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      ring
    _ = _ := by
      rw [integral_const_mul, the_same_squared_cutoff_signed_normal_integral
        S.cutoff hS.angular.2.1 ρ hρ cutoff₀ hcut]
      dsimp [k]
      field_simp [Real.pi_ne_zero]
      <;> ring

end Whole

section SignedNormalScaling

/-- Matrix array in the ordered chart frame (base, base, normal, normal)
after pointwise scaling of the two actual vertical input tangent vectors. -/
def scaleOrderedNormalRows (B : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (a b : ℝ) (i j : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  let scalars : Fin 4 → ℝ := ![1,1,a,b]
  (scalars i * scalars j) • B i j

private theorem trace_scaled_pair (a b : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.trace ((a • A) * (b • B))).re = (a*b) * (Matrix.trace (A*B)).re := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem native_ordered_normal_rescaling_gives_its_actual_signed_area_factor
    (B : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (a b : ℝ) :
    pureChernCoordinate (scaleOrderedNormalRows B a b) = a*b * pureChernCoordinate B := by
  have E (f : Fin 6 → ℂ) : (∑ i, f i).re = ∑ i, (f i).re := by
    simp [Fin.sum_univ_succ, Complex.add_re]
  unfold pureChernCoordinate orderedComplexTraceSquare
  rw [E, E]
  have h :
    (∑ i : Fin 6, (Matrix.trace
      (scaleOrderedNormalRows B a b (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i) *
        scaleOrderedNormalRows B a b (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i))
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)))).re) =
    a * b * (∑ i : Fin 6, (Matrix.trace
      (B (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i) *
        B (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i))
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)))).re) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    fin_cases i <;>
      simp [ASDGeometry.pairFirst, ASDGeometry.pairSecond, ASDGeometry.complementaryPair,
        scaleOrderedNormalRows, trace_scaled_pair, mul_assoc, mul_left_comm, mul_comm]
  rw [h]
  ring

end SignedNormalScaling

section WeylPureInvariant

theorem same_ordered_pure_Chern_coordinate_is_Weyl_invariant
    (B : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    pureChernCoordinate (fun i j => actualWeylCoefficient (B i j)) =
      pureChernCoordinate B := by
  unfold pureChernCoordinate orderedComplexTraceSquare
  simp only [the_same_pure_trace_square_is_unchanged_by_the_native_Weyl_exchange]

end WeylPureInvariant

section OriginalAssembly

open Set Filter Bundle Manifold
open KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold Bundle

universe uAssembly

/-- Dividing by the signed volume after the local 4-form coefficient is exactly
the original denominator, not a different invariant or a different normalization. -/
theorem pureChernCoordinate_div_signed_volume
    (F : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (vol : ℝ) :
    pureChernCoordinate F / vol =
      (∑ i : Fin 6, Matrix.trace
        (F (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i) *
          F (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i))
            (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)))).re /
        (8 * Real.pi ^ 2 * vol) := by
  unfold pureChernCoordinate orderedComplexTraceSquare
  rw [div_div]

private theorem starDisk_mem {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    star w ∈ Metric.closedBall (0 : ℂ) 1 := by
  simpa only [Metric.mem_closedBall, dist_zero_right, norm_star] using hw

theorem the_same_original_ordered_angular_square_pushes_its_pure_chern_coefficient_through_the_native_normal_disk :
    ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{uAssembly} d ν omega),
      let G := S.completion; let E := S.bundle; let R := S.normalReduction
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
      letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
      letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
      letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
      letI := E.bundle.smoothVectorBundle
      S.GeometryConditions →
      ∃ (F : ASDClosedGraph.TwoForm E),
        ASDClosedGraph.CurvatureRepresents E S.reference.val.val F ∧
        (∀ F' : ASDClosedGraph.TwoForm E,
          ASDClosedGraph.CurvatureRepresents E S.reference.val.val F' → F' = F) ∧
        ∀ (s : Completion.Surface d),
          let C := S.metricData.normalCharts s
          let b := EuclideanSpace.basisFun (Fin 4) ℝ
          ∃ eta : Model 4 → Model 4 →L[ℝ] ℝ,
            (∀ z (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
              ContDiffAt ℝ ∞ eta z ∧ ∀ v : Model 4,
              eta z v = S.angularForm (ASDGeometry.normalChartPoint G C z hz hn)
                (ASDGeometry.normalChartVector G C z hz hn v)) ∧
            (∀ z (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
              let q := ASDGeometry.normalChartPoint G C z hz hn
              ∀ (hR : q.val ∈ R.neighborhood) (i j : Fin 4),
                let du := ASDGeometry.normalChartVector G C z hz hn (b i)
                let dv := ASDGeometry.normalChartVector G C z hz hn (b j)
                let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (b i))
                let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (b j))
                let T := ASDCharacteristicNumbers.ambientFiberCoordinates E q.val
                let F₀ : Matrix (Fin 2) (Fin 2) ℂ := fun k l =>
                  T (ASDAdjoint.AdjointFiber.toEnd _ (F q ![du,dv])
                    (T.symm (EuclideanSpace.basisFun (Fin 2) ℂ l))) k
                F₀ - ASDCharacteristicNumbers.ambientCurvatureMatrix E S.ambientReference q.val uA vA =
                  originalAngularPureMatrix S s eta z i j) ∧
            (∀ (x : Model 2) (ρ : ℝ), 0 < ρ → S.cutoff ρ = 0 →
              (∀ w ∈ Metric.closedBall (0 : ℂ) ρ, nativeDiskCoordinates x w ∈ C.chart.source) →
              let p := ((omega ^ 2) / (2 * Real.pi)) *
                normalCurvatureRead (S.metricData.normalConnections s) x
              (∫ w in Metric.closedBall (0 : ℂ) 1, ρ ^ 2 * pureChernCoordinate
                (originalAngularPureMatrix S s eta (nativeDiskCoordinates x ((ρ : ℂ) * w)))) = p ∧
              (∫ w in Metric.closedBall (0 : ℂ) 1,
                (Matrix.det actualNormalReflectionDerivativeMatrix * ρ ^ 2) * pureChernCoordinate
                (originalAngularPureMatrix S s eta (nativeDiskCoordinates x ((ρ : ℂ) * actualNormalReflection w)))) = -p) := by
  classical
  intro K d ν omega S G E R
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  intro hS
  obtain ⟨F,hF,hUniq,hNative⟩ :=
    OriginalNativeAngularReferenceHasItsActualRelativeCurvatureCorrection.the_original_native_angular_reference_has_its_actual_relative_curvature_matrix
      S hS
  refine ⟨F,hF,hUniq,?_⟩
  intro s C b
  obtain ⟨eta,hEta,_,hMat⟩ := hNative s
  refine ⟨eta,hEta,?_,?_⟩
  · intro z hz hn q hR i j du dv uA vA T F₀
    have hm := hMat z hz hn hR (b i) (b j)
    let H₀ : Matrix (Fin 2) (Fin 2) ℂ := fun k l =>
      T (ASDReference.residueAction E R ⟨q.val,hR⟩
        (T.symm (EuclideanSpace.basisFun (Fin 2) ℂ l))) k
    let bar := ASDCharacteristicNumbers.ambientCurvatureMatrix E S.ambientReference q.val uA vA
    let M : Matrix (Fin 2) (Fin 2) ℂ := (omega * orderedDerivative eta z i j) • H₀
    have hm' : F₀ = bar - M := by
      with_unfolding_all exact hm
    unfold originalAngularPureMatrix
    rw [dif_pos ⟨hz,hn⟩, dif_pos hR]
    change F₀ - bar = (-(omega * orderedDerivative eta z i j)) • H₀
    rw [neg_smul]
    exact (congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N - bar) hm').trans
      (show (bar - M) - bar = -M from by abel)
  · intro x ρ hρ hcut hChart p
    have hPos := actualPureFiberIntegral S hS s eta hEta x ρ hρ hcut hChart
    refine ⟨hPos,?_⟩
    have hScaleEq (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
        pureChernCoordinate (originalAngularPureMatrix S s eta
          (nativeDiskCoordinates x ((ρ : ℂ) * star w))) =
        pureChernCoordinate (originalAngularPureMatrix S s eta
          (nativeDiskCoordinates x ((ρ : ℂ) * w))) := by
      have hl := hChart _ (scaledMemClosedDisk (starDisk_mem hw) hρ)
      have hr := hChart _ (scaledMemClosedDisk hw hρ)
      rw [originalPurePointwise S hS s eta hEta _ hl, originalPurePointwise S hS s eta hEta _ hr,
        nativeDisk_base_read, nativeDisk_base_read, nativeDisk_normal, nativeDisk_normal]
      simp [norm_mul, norm_star]
    simp only [actualNormalReflection_has_its_literal_negative_determinant,
      neg_one_mul, actualNormalReflection_apply]
    calc
      _ = ∫ w in Metric.closedBall (0 : ℂ) 1, -(ρ ^ 2 *
          pureChernCoordinate (originalAngularPureMatrix S s eta
            (nativeDiskCoordinates x ((ρ : ℂ) * w)))) := by
        apply setIntegral_congr_fun measurableSet_closedBall
        intro w hw
        change -(ρ ^ 2) * pureChernCoordinate (originalAngularPureMatrix S s eta
          (nativeDiskCoordinates x ((ρ : ℂ) * star w))) =
          -(ρ ^ 2 * pureChernCoordinate (originalAngularPureMatrix S s eta
            (nativeDiskCoordinates x ((ρ : ℂ) * w))))
        rw [hScaleEq w hw, neg_mul]
      _ = -p := by rw [integral_neg, hPos]

end OriginalAssembly

section ChernConvention

open Bundle Manifold
open KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
universe uCompare

theorem the_original_characteristic_density_uses_our_same_ordered_coefficient_and_signed_divisor
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{uCompare} d G) (B : ASDReference.AmbientConnection E)
    (q : GlobalBlowup d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let v := fun i : Fin 4 => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) q
      (ASDCharacteristicNumbers.compactBasis q i)
    let F := fun i j =>
      ASDCharacteristicNumbers.ambientCurvatureMatrix E B (Completion.ambientCore d q) (v i) (v j)
    ASDCharacteristicNumbers.ambientC2Density E B q =
      pureChernCoordinate F / globalReferenceFourVolume d q (ASDCharacteristicNumbers.compactBasis q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v F
  rw [pureChernCoordinate_div_signed_volume]
  rfl

end ChernConvention

end KnotHolonomy.ProofExecution20261113.OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
