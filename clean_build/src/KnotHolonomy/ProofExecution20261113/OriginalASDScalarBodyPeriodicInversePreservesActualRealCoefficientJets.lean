import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyFrozenPeriodicResolvent

noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 11000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyPeriodicInversePreservesActualRealCoefficientJets

open KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyFrozenPeriodicResolvent

local instance fixedUnitCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev Torus := UnitAddTorus (Fin 4)
private abbrev torusVolume := (volume : Measure Torus)
private abbrev ScalarLp := Lp ℂ 2 torusVolume
private abbrev VectorLp (r : ℕ) := Lp (EuclideanSpace ℝ (Fin r)) 2 torusVolume

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1146:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2c2708e9ba3c_B1146_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev physicalCoeff {r : ℕ} (i : Fin r) : VectorLp r →L[ℝ] ScalarLp :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)).compLpL 2 torusVolume

private def insertFiber {r : ℕ} (i : Fin r) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i 1)).comp Complex.reCLM

private def insertCoeff {r : ℕ} (i : Fin r) : ScalarLp →L[ℝ] VectorLp r :=
  (insertFiber i).compLpL 2 torusVolume

private theorem physicalCoeff_value {r : ℕ} (i : Fin r) (f : VectorLp r) :
    physicalCoeff i f =ᵐ[torusVolume] fun p => ((f p i : ℝ) : ℂ) :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)).coeFn_compLpL f

private theorem physicalCoeff_real {r : ℕ} (i : Fin r) (f : VectorLp r) :
    ∀ᵐ p ∂torusVolume, (physicalCoeff i f p).im = 0 := by
  filter_upwards [physicalCoeff_value i f] with p hp
  rw [hp,Complex.ofReal_im]

private theorem physicalCoeff_ext {r : ℕ} {f g : VectorLp r}
    (h : ∀ i : Fin r, physicalCoeff i f = physicalCoeff i g) : f = g := by
  have hAE (i : Fin r) : ∀ᵐ p ∂torusVolume, f p i = g p i := by
    filter_upwards [physicalCoeff_value i f,physicalCoeff_value i g] with p hf hg
    rw [h i] at hf
    exact Complex.ofReal_injective (hf.symm.trans hg)
  apply Lp.ext
  filter_upwards [ae_all_iff.2 hAE] with p hp
  exact PiLp.ext hp

private theorem insertFiber_coord {r : ℕ} (i s : Fin r) (z : ℂ) :
    insertFiber i z s = if s = i then z.re else 0 := by
  change (z.re • EuclideanSpace.single i (1 : ℝ)) s = _
  simp only [PiLp.smul_apply,PiLp.single_apply]
  split <;> simp

private theorem read_insert {r : ℕ} (i s : Fin r) (g : ScalarLp)
    (hg : ∀ᵐ p ∂torusVolume, (g p).im = 0) :
    physicalCoeff s (insertCoeff i g) = if s = i then g else 0 := by
  have hAE := (insertFiber i).coeFn_compLpL g
  by_cases h : s = i
  · rw [ite_eq_left h]
    apply Lp.ext
    filter_upwards [physicalCoeff_value s (insertCoeff i g),hAE,hg] with p hRead hInsert hReal
    rw [hRead,show insertCoeff i g p = insertFiber i (g p) from hInsert,insertFiber_coord,ite_eq_left h]
    simpa only [hReal,Complex.ofReal_zero,zero_mul,add_zero] using Complex.re_add_im (g p)
  · rw [ite_eq_right h]
    apply Lp.ext
    filter_upwards [physicalCoeff_value s (insertCoeff i g),hAE,Lp.coeFn_zero ℂ 2 torusVolume]
        with p hRead hInsert hZero
    rw [hRead,show insertCoeff i g p = insertFiber i (g p) from hInsert,insertFiber_coord,ite_eq_right h,
      Complex.ofReal_zero]
    exact hZero.symm

run_cmd recordBoundary "ACTUAL_REAL_COORDINATE_EXTRACTION_AND_INSERTION_CHECKED"

private theorem lp2_norm_square {E : Type} [NormedAddCommGroup E] (f : Lp E 2 torusVolume) :
    ‖f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂torusVolume := by
  have h : 0 ≤ ∫ p, ‖f p‖ ^ 2 ∂torusVolume := integral_nonneg fun _ => sq_nonneg _
  rw [Lp.norm_def,(Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt h

private theorem vector_norm_square {r : ℕ} (f : VectorLp r) :
    ‖f‖ ^ 2 = ∑ i : Fin r, ‖physicalCoeff i f‖ ^ 2 := by
  simp_rw [lp2_norm_square]
  rw [← integral_finsetSum _ fun i _ => (Lp.memLp (physicalCoeff i f)).integrable_norm_pow (by decide)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.2 (fun i : Fin r => physicalCoeff_value i f)] with p hp
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [hp i,Complex.norm_real]

run_cmd recordBoundary "L2_NORM_IS_THE_SUM_OF_ACTUAL_COORDINATE_NORMS"

private def onRealCoefficients (r : ℕ) (S : ScalarLp →L[ℂ] ScalarLp) :
    VectorLp r →L[ℝ] VectorLp r :=
  ∑ i : Fin r, (insertCoeff i).comp ((S.restrictScalars ℝ).comp (physicalCoeff i))

private theorem onRealCoefficients_read {r : ℕ} (S : ScalarLp →L[ℂ] ScalarLp)
    (hS : ∀ g : ScalarLp, (∀ᵐ p ∂torusVolume, (g p).im = 0) →
      ∀ᵐ p ∂torusVolume, (S g p).im = 0)
    (f : VectorLp r) (s : Fin r) :
    physicalCoeff s (onRealCoefficients r S f) = S (physicalCoeff s f) := by
  rw [onRealCoefficients,_root_.sum_apply,map_sum]
  change (∑ i : Fin r, physicalCoeff s (insertCoeff i (S (physicalCoeff i f)))) = _
  simp_rw [read_insert _ _ _ (hS _ (physicalCoeff_real _ _))]
  rw [Finset.sum_eq_single s]
  · exact ite_eq_left rfl
  · intro i _ h
    exact ite_eq_right (Ne.symm h)
  · simp

private theorem onRealCoefficients_norm {r : ℕ} (S : ScalarLp →L[ℂ] ScalarLp)
    (hN : ‖S‖ ≤ 1)
    (hS : ∀ g : ScalarLp, (∀ᵐ p ∂torusVolume, (g p).im = 0) →
      ∀ᵐ p ∂torusVolume, (S g p).im = 0) :
    ‖onRealCoefficients r S‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [vector_norm_square (onRealCoefficients r S f),vector_norm_square f]
  apply Finset.sum_le_sum
  intro i _
  rw [onRealCoefficients_read S hS f i]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
  simpa only [one_mul] using S.le_of_opNorm_le hN (physicalCoeff i f)

private theorem onRealCoefficients_compact {r : ℕ} (S : ScalarLp →L[ℂ] ScalarLp)
    (hS : IsCompactOperator S) : IsCompactOperator (onRealCoefficients r S) := by
  change onRealCoefficients r S ∈ compactOperator (RingHom.id ℝ) (VectorLp r) (VectorLp r)
  unfold onRealCoefficients
  apply Submodule.sum_mem
  intro i _
  change IsCompactOperator ((insertCoeff i).comp ((S.restrictScalars ℝ).comp (physicalCoeff i)))
  exact (hS.comp_clm (physicalCoeff i)).clm_comp (insertCoeff i)

run_cmd recordBoundary "ACTUAL_FINITE_COORDINATE_OPERATOR_ASSEMBLY_CHECKED"

theorem periodic_scalar_H2_inverse_and_jets_act_on_the_same_real_coefficient_L2 :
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
  ∃ (J : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
    ‖J‖ ≤ 1 ∧ (∀ i, ‖D i‖ ≤ 1) ∧ (∀ i j, ‖T i j‖ ≤ 1) ∧
    (∀ (f : H) s k, F.repr (coeff s (J f)) k = ((q k : ℂ)⁻¹) * F.repr (coeff s f) k) ∧
    (∀ (f : H) s i k,
      F.repr (coeff s (D i f)) k = (Complex.I * (k i : ℂ)) * F.repr (coeff s (J f)) k) ∧
    (∀ (f : H) s i j k, F.repr (coeff s (T i j f)) k =
      (Complex.I * (k i : ℂ)) * (Complex.I * (k j : ℂ)) * F.repr (coeff s (J f)) k) ∧
    (∀ (u f : H),
      (∀ s k, F.repr (coeff s f) k = (q k : ℂ) * F.repr (coeff s u) k) ↔ J f = u) ∧
    J - (∑ i : Fin 4, T i i) = ContinuousLinearMap.id ℝ H ∧
    IsCompactOperator J ∧ ∀ i, IsCompactOperator (D i)
:= by
  intro r
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  obtain ⟨Jc,Dc,Tc,hJN,hDN,hTN,hJ,hD,hT,hInv,hLap,hJC,hDC,hRe⟩ :=
    the_frozen_scalar_body_laplacian_has_the_literal_periodic_H2_inverse
  let J := onRealCoefficients r Jc
  let D (i : Fin 4) := onRealCoefficients r (Dc i)
  let T (i j : Fin 4) := onRealCoefficients r (Tc i j)
  have hReadJ (f : VectorLp r) (s : Fin r) : physicalCoeff s (J f) = Jc (physicalCoeff s f) :=
    onRealCoefficients_read Jc (fun g hg => (hRe g hg).1) f s
  have hReadD (f : VectorLp r) (s : Fin r) (i : Fin 4) :
      physicalCoeff s (D i f) = Dc i (physicalCoeff s f) :=
    onRealCoefficients_read (Dc i) (fun g hg => (hRe g hg).2.1 i) f s
  have hReadT (f : VectorLp r) (s : Fin r) (i j : Fin 4) :
      physicalCoeff s (T i j f) = Tc i j (physicalCoeff s f) :=
    onRealCoefficients_read (Tc i j) (fun g hg => (hRe g hg).2.2 i j) f s
  refine ⟨J,D,T,onRealCoefficients_norm Jc hJN (fun g hg => (hRe g hg).1),
    fun i => onRealCoefficients_norm (Dc i) (hDN i) (fun g hg => (hRe g hg).2.1 i),
    fun i j => onRealCoefficients_norm (Tc i j) (hTN i j) (fun g hg => (hRe g hg).2.2 i j),
    ?_,?_,?_,?_,?_,onRealCoefficients_compact Jc hJC,
    fun i => onRealCoefficients_compact (Dc i) (hDC i)⟩
  · intro f s k
    change UnitAddTorus.mFourierBasis.repr (physicalCoeff s (J f)) k = _
    rw [hReadJ]
    exact hJ (physicalCoeff s f) k
  · intro f s i k
    change UnitAddTorus.mFourierBasis.repr (physicalCoeff s (D i f)) k =
      _ * UnitAddTorus.mFourierBasis.repr (physicalCoeff s (J f)) k
    rw [hReadD,hReadJ]
    exact hD (physicalCoeff s f) i k
  · intro f s i j k
    change UnitAddTorus.mFourierBasis.repr (physicalCoeff s (T i j f)) k =
      _ * UnitAddTorus.mFourierBasis.repr (physicalCoeff s (J f)) k
    rw [hReadT,hReadJ]
    exact hT (physicalCoeff s f) i j k
  · intro u f
    constructor
    · intro h
      apply physicalCoeff_ext
      intro s
      rw [hReadJ]
      exact (hInv (physicalCoeff s u) (physicalCoeff s f)).1 (h s)
    · intro h s
      apply (hInv (physicalCoeff s u) (physicalCoeff s f)).2
      rw [← hReadJ,h]
  · apply ContinuousLinearMap.ext
    intro f
    change J f - (∑ i : Fin 4, T i i) f = f
    rw [_root_.sum_apply]
    apply physicalCoeff_ext
    intro s
    rw [map_sub,map_sum,hReadJ]
    simp_rw [hReadT]
    exact hLap (physicalCoeff s f)

run_cmd recordBoundary "ACTUAL_REAL_COEFFICIENT_RESOLVENT_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyPeriodicInversePreservesActualRealCoefficientJets
