import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyFrozenPeriodicResolvent
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyPeriodicInversePreservesActualRealCoefficientJets

noncomputable section
open Filter MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalTorusJetsAbsorbTheActualPositiveShift

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1154:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2abdeb339130_B1154_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private local instance fixedUnitCircleMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

-- These exact names refer to the audited constants in the two pinned parents.
elab "fourier1141% " key:str : term => do
  let root := Lean.Name.num
    `_private.KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyFrozenPeriodicResolvent 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDScalarBodyFrozenPeriodicResolvent"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

elab "fourier1146% " key:str : term => do
  let root := Lean.Name.num
    `_private.KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyPeriodicInversePreservesActualRealCoefficientJets 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDScalarBodyPeriodicInversePreservesActualRealCoefficientJets"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

private abbrev Torus := UnitAddTorus (Fin 4)
private abbrev Mode := Fin 4 → ℤ
private abbrev ScalarLp := Lp ℂ 2 (volume : Measure Torus)
private abbrev VectorLp (r : ℕ) := Lp (EuclideanSpace ℝ (Fin r)) 2 (volume : Measure Torus)
private abbrev FB : HilbertBasis Mode ℂ ScalarLp := UnitAddTorus.mFourierBasis

private abbrev coeff {r : ℕ} (s : Fin r) : VectorLp r →L[ℝ] ScalarLp :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) s)).compLpL 2 (volume : Measure Torus)

private abbrev modalRead {r : ℕ} (s : Fin r) (k : Mode) : VectorLp r →L[ℝ] ℂ :=
  ((lp.evalCLM ℂ (fun _ : Mode => ℂ) 2 k).restrictScalars ℝ).comp
    ((FB.repr.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp (coeff s))

private def shiftWeight (lambda : ℝ) (k : Mode) : ℝ :=
  lambda + ∑ i : Fin 4, (k i : ℝ)^2

private abbrev frequency (i : Fin 4) (k : Mode) : ℂ := Complex.I * (k i : ℂ)

private theorem weight_ge_shift (lambda : ℝ) (k : Mode) : lambda ≤ shiftWeight lambda k :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem weight_pos {lambda : ℝ} (h : 0 < lambda) (k : Mode) :
    0 < shiftWeight lambda k :=
  h.trans_le (weight_ge_shift lambda k)

private theorem weight_ne_zero {lambda : ℝ} (h : 0 < lambda) (k : Mode) :
    (shiftWeight lambda k : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (weight_pos h k).ne'

private theorem weight_neg (lambda : ℝ) (k : Mode) : shiftWeight lambda (-k) = shiftWeight lambda k := by
  simp [shiftWeight, Pi.neg_apply]

private theorem inverse_weight_norm {lambda : ℝ} (h : 0 < lambda) (k : Mode) :
    ‖((shiftWeight lambda k : ℂ)⁻¹)‖ = (shiftWeight lambda k)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (weight_pos h k).le]

private theorem shifted_multiplier_bounds {lambda : ℝ} (h : 0 < lambda) :
    (∀ k, ‖((shiftWeight lambda k : ℂ)⁻¹)‖ ≤ lambda⁻¹) ∧
    (∀ i k, ‖frequency i k * (shiftWeight lambda k : ℂ)⁻¹‖ ≤ (Real.sqrt lambda)⁻¹) ∧
    (∀ i j k, ‖(frequency i k * frequency j k) * (shiftWeight lambda k : ℂ)⁻¹‖ ≤ 1) := by
  have frequencyNorm (i : Fin 4) (k : Mode) : ‖frequency i k‖ = |(k i : ℝ)| :=
    (fourier1141% "physicalFrequency_norm") i k
  have frequencySq (k : Mode) (i : Fin 4) :
      |(k i : ℝ)|^2 ≤ ∑ j : Fin 4, (k j : ℝ)^2 :=
    (fourier1141% "mode_coordinate_sq_le") k i
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [inverse_weight_norm h]
    exact inv_anti₀ h (weight_ge_shift lambda k)
  · intro i k
    rw [norm_mul, frequencyNorm, inverse_weight_norm h, ← div_eq_mul_inv,
      div_le_iff₀ (weight_pos h k), inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.2 h)]
    unfold shiftWeight
    nlinarith only [frequencySq k i, Real.sq_sqrt h.le,
      sq_nonneg (|(k i : ℝ)| - Real.sqrt lambda)]
  · intro i j k
    rw [norm_mul, norm_mul, frequencyNorm, frequencyNorm, inverse_weight_norm h,
      ← div_eq_mul_inv, div_le_iff₀ (weight_pos h k), one_mul]
    unfold shiftWeight
    nlinarith only [h, frequencySq k i, frequencySq k j,
      sq_nonneg (|(k i : ℝ)| - |(k j : ℝ)|)]

run_cmd recordBoundary "SCALAR_MULTIPLIER_BOUNDS_CHECKED"

private theorem modal_ext {r : ℕ} {f g : VectorLp r}
    (h : ∀ s k, modalRead s k f = modalRead s k g) : f = g := by
  apply (fourier1146% "physicalCoeff_ext")
  intro s
  apply (fourier1141% "torus_ext")
  exact h s

private theorem norm_of_modal_bound {r : ℕ} (L : VectorLp r →L[ℝ] VectorLp r)
    (m : Mode → ℂ) {C : ℝ} (hC : 0 ≤ C) (hM : ∀ k, ‖m k‖ ≤ C)
    (hL : ∀ (f : VectorLp r) s k, modalRead s k (L f) = m k * modalRead s k f) :
    ‖L‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro f
  have hCoeff (s : Fin r) : ‖coeff s (L f)‖ ≤ C * ‖coeff s f‖ := by
    rw [← FB.repr.norm_map (coeff s (L f)), ← FB.repr.norm_map (coeff s f)]
    have hNorm : ‖FB.repr (coeff s (L f))‖ ≤ ‖(C : ℂ) • FB.repr (coeff s f)‖ := by
      apply lp.norm_mono (by norm_num)
      intro k
      change ‖modalRead s k (L f)‖ ≤ ‖((C : ℂ) • FB.repr (coeff s f)) k‖
      rw [hL, lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hC, norm_mul]
      exact mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _)
    simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC] using hNorm
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).1
  rw [(fourier1146% "vector_norm_square") (L f), mul_pow, (fourier1146% "vector_norm_square") f,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).2 (hCoeff s)

private theorem positiveShift_on_same_real_coordinates (r : ℕ) {lambda : ℝ} (h : 1 ≤ lambda) :
    ∃ U : VectorLp r →L[ℝ] VectorLp r, ‖U‖ ≤ 1 ∧
      ∀ (f : VectorLp r) s k, modalRead s k (U f) =
        ((shiftWeight 1 k : ℂ) / (shiftWeight lambda k : ℂ)) * modalRead s k f := by
  have hPos := zero_lt_one.trans_le h
  let m (k : Mode) := (shiftWeight 1 k : ℂ) / (shiftWeight lambda k : ℂ)
  have hm (k : Mode) : ‖m k‖ ≤ 1 := by
    dsimp only [m]
    rw [norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (weight_pos zero_lt_one k).le,
      Real.norm_of_nonneg (weight_pos hPos k).le, div_le_iff₀ (weight_pos hPos k), one_mul]
    exact add_le_add_left h _
  have hEven (k : Mode) : m (-k) = (starRingEnd ℂ) (m k) := by
    simp only [m, weight_neg, map_div₀, Complex.conj_ofReal]
  obtain ⟨L, hL, hMult⟩ := (fourier1141% "diagonal_on_modes") m zero_le_one hm
  have hReal (f : ScalarLp) (hf : ∀ᵐ p ∂(volume : Measure Torus), (f p).im = 0) :
      ∀ᵐ p ∂(volume : Measure Torus), (L f p).im = 0 :=
    (fourier1141% "diagonal_preserves_real") L m hEven hMult f hf
  let U := (fourier1146% "onRealCoefficients") r L
  refine ⟨U, (fourier1146% "onRealCoefficients_norm") L hL hReal, ?_⟩
  intro f s k
  change FB.repr (coeff s (U f)) k = _
  rw [show coeff s (U f) = L (coeff s f) from
    (fourier1146% "onRealCoefficients_read") L hReal f s]
  exact hMult (coeff s f) k

run_cmd recordBoundary "EXACT_REAL_SHIFT_MAP_AND_NORM_CHECKED"

/-- The positive shift factors through the given real periodic value, first
derivative and Hessian maps, with their exact physical Fourier reads. -/
theorem the_same_real_scalar_H2_graph_has_the_exact_shift_and_uniform_lower_estimates :
∀ r : ℕ,
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
  let A := UnitAddTorus (Fin 4);
  let μ := (volume : Measure A);
  let H := Lp (EuclideanSpace ℝ (Fin r)) 2 μ;
  let LC := Lp ℂ 2 μ;
  let F : HilbertBasis (Fin 4 → ℤ) ℂ LC := UnitAddTorus.mFourierBasis;
  let coeff := fun i : Fin r =>
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)).compLpL 2 μ;
  let q := fun k : Fin 4 → ℤ => 1 + ∑ i : Fin 4, (k i : ℝ)^2;
  ∀ (J : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
    (∀ (f : H) s k, F.repr (coeff s (J f)) k = ((q k : ℂ)⁻¹) * F.repr (coeff s f) k) →
    (∀ (f : H) s i k,
      F.repr (coeff s (D i f)) k = (Complex.I * (k i : ℂ)) * F.repr (coeff s (J f)) k) →
    (∀ (f : H) s i j k, F.repr (coeff s (T i j f)) k =
      (Complex.I * (k i : ℂ)) * (Complex.I * (k j : ℂ)) * F.repr (coeff s (J f)) k) →
    ∀ lambda : ℝ, 1 ≤ lambda →
      let ql := fun k : Fin 4 → ℤ => lambda + ∑ i : Fin 4, (k i : ℝ)^2;
      ∃ U : H →L[ℝ] H,
        (∀ (f : H) s k, F.repr (coeff s (U f)) k =
          ((q k : ℂ) / (ql k : ℂ)) * F.repr (coeff s f) k) ∧
        ‖U‖ ≤ 1 ∧
        let Jl := J.comp U;
        let Dl := fun (i : Fin 4) => (D i).comp U;
        let Tl := fun (i j : Fin 4) => (T i j).comp U;
        ‖Jl‖ ≤ lambda⁻¹ ∧
        (∀ i, ‖Dl i‖ ≤ (Real.sqrt lambda)⁻¹) ∧
        (∀ i j, ‖Tl i j‖ ≤ 1) ∧
        (∀ (f : H) s k,
          F.repr (coeff s (Jl f)) k = ((ql k : ℂ)⁻¹) * F.repr (coeff s f) k) ∧
        (∀ (f : H) s i k,
          F.repr (coeff s (Dl i f)) k = (Complex.I * (k i : ℂ)) * F.repr (coeff s (Jl f)) k) ∧
        (∀ (f : H) s i j k, F.repr (coeff s (Tl i j f)) k =
          (Complex.I * (k i : ℂ)) * (Complex.I * (k j : ℂ)) * F.repr (coeff s (Jl f)) k) ∧
        lambda • Jl - (∑ i : Fin 4, Tl i i) = ContinuousLinearMap.id ℝ H ∧
        (∀ (u f : H), (∀ s k, F.repr (coeff s f) k = (ql k : ℂ) * F.repr (coeff s u) k) ↔
          Jl f = u) := by
  intro r
  dsimp only
  intro J D T hJ hD hT lambda hLambda
  let q := shiftWeight 1
  let ql := shiftWeight lambda
  have hPos := zero_lt_one.trans_le hLambda
  change (∀ f s k, modalRead s k (J f) = ((q k : ℂ)⁻¹) * modalRead s k f) at hJ
  change (∀ f s i k, modalRead s k (D i f) = frequency i k * modalRead s k (J f)) at hD
  change (∀ f s i j k, modalRead s k (T i j f) =
    (frequency i k * frequency j k) * modalRead s k (J f)) at hT
  obtain ⟨U, hUNorm, hReadU⟩ := positiveShift_on_same_real_coordinates r hLambda
  let Jl := J.comp U
  let Dl (i : Fin 4) := (D i).comp U
  let Tl (i j : Fin 4) := (T i j).comp U
  have hReadJ (f : VectorLp r) (s : Fin r) (k : Mode) :
      modalRead s k (Jl f) = ((ql k : ℂ)⁻¹) * modalRead s k f := by
    change modalRead s k (J (U f)) = _
    rw [hJ, hReadU]
    change (q k : ℂ)⁻¹ * (((q k : ℂ) / (ql k : ℂ)) * modalRead s k f) = _
    rw [div_eq_mul_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (weight_ne_zero zero_lt_one k), one_mul]
  have hReadD (f : VectorLp r) (s : Fin r) (i : Fin 4) (k : Mode) :
      modalRead s k (Dl i f) = frequency i k * modalRead s k (Jl f) :=
    hD (U f) s i k
  have hReadT (f : VectorLp r) (s : Fin r) (i j : Fin 4) (k : Mode) :
      modalRead s k (Tl i j f) = (frequency i k * frequency j k) * modalRead s k (Jl f) :=
    hT (U f) s i j k
  obtain ⟨hJBound, hDBound, hTBound⟩ := shifted_multiplier_bounds hPos
  have hJNorm : ‖Jl‖ ≤ lambda⁻¹ :=
    norm_of_modal_bound Jl _ (inv_nonneg.mpr hPos.le) hJBound hReadJ
  have hDNorm (i : Fin 4) : ‖Dl i‖ ≤ (Real.sqrt lambda)⁻¹ := by
    refine norm_of_modal_bound (Dl i) (fun k => frequency i k * (ql k : ℂ)⁻¹)
      (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hDBound i) ?_
    intro f s k
    simp only [hReadD, hReadJ, mul_assoc]
  have hTNorm (i j : Fin 4) : ‖Tl i j‖ ≤ 1 := by
    refine norm_of_modal_bound (Tl i j)
      (fun k => (frequency i k * frequency j k) * (ql k : ℂ)⁻¹) zero_le_one (hTBound i j) ?_
    intro f s k
    simp only [hReadT, hReadJ, mul_assoc]
  refine ⟨U, hReadU, hUNorm, hJNorm, hDNorm, hTNorm, hReadJ, hReadD, hReadT, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro f
    apply modal_ext
    intro s k
    have hFrequencySquare (i : Fin 4) :
        frequency i k * frequency i k = -(((k i : ℝ)^2 : ℝ) : ℂ) :=
      (fourier1141% "physicalFrequency_square") i k
    have hSum :
        (∑ i : Fin 4, modalRead s k (Tl i i f)) =
          -(∑ i : Fin 4, (((k i : ℝ)^2 : ℝ) : ℂ)) * modalRead s k (Jl f) := by
      simp_rw [hReadT, hFrequencySquare, neg_mul]
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
    change modalRead s k ((lambda • Jl - (∑ i : Fin 4, Tl i i)) f) = _
    simp only [_root_.sub_apply, _root_.smul_apply, _root_.sum_apply,
      ContinuousLinearMap.id_apply, map_sub, map_smul, map_sum, RCLike.real_smul_eq_coe_mul]
    rw [hSum]
    calc
      _ = (ql k : ℂ) * modalRead s k (Jl f) := by
        rw [neg_mul, sub_neg_eq_add, ← add_mul]
        apply congrArg (fun z : ℂ => z * modalRead s k (Jl f))
        change (lambda : ℂ) + (∑ i : Fin 4, (((k i : ℝ)^2 : ℝ) : ℂ)) =
          ((lambda + ∑ i : Fin 4, (k i : ℝ)^2 : ℝ) : ℂ)
        rw [Complex.ofReal_add, Complex.ofReal_sum] <;> rfl
      _ = _ := by rw [hReadJ, ← mul_assoc, mul_inv_cancel₀ (weight_ne_zero hPos k), one_mul]
  · intro u f
    constructor
    · intro hMode
      apply modal_ext
      intro s k
      change modalRead s k (Jl f) = modalRead s k u
      change (∀ s k, modalRead s k f = (ql k : ℂ) * modalRead s k u) at hMode
      rw [hReadJ, hMode, ← mul_assoc, inv_mul_cancel₀ (weight_ne_zero hPos k), one_mul]
    · intro hEq s k
      change modalRead s k f = (ql k : ℂ) * modalRead s k u
      change Jl f = u at hEq
      rw [← hEq, hReadJ, ← mul_assoc, mul_inv_cancel₀ (weight_ne_zero hPos k), one_mul]

run_cmd recordBoundary "SAME_SHIFTED_VALUE_AND_DERIVATIVE_OPERATORS_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalTorusJetsAbsorbTheActualPositiveShift
