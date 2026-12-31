import KnotHolonomy.ProofExecution20261113.SameSpectralPolynomialCountHeatSeriesSummable
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SameCoordinateSpectralHeatKernel

open Filter MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BigOperators InnerProductSpace Topology

universe v u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B575:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_77ff5ff89293_B575_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B575" then
    IO.FS.withFile "B575_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem rankOne_continuous {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {x y : X → V}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun p => (innerSL ℂ (y p)).smulRight (x p)) :=
  ((ContinuousLinearMap.smulRightL ℂ V V).continuous.comp
    ((innerSL ℂ).continuous.comp hy)).clm_apply hx

private theorem weighted_rankOne_norm_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (x y : V) (t τ ev A : ℝ) (m : ℕ)
    (hA : 0 ≤ A) (ht : τ ≤ t)
    (hx : ‖x‖ ≤ A * (1 + |ev|) ^ m) (hy : ‖y‖ ≤ A * (1 + |ev|) ^ m) :
    ‖((Real.exp (-t * ev ^ 2) : ℂ)) • (innerSL ℂ y).smulRight x‖ ≤
      A ^ 2 * (1 + |ev|) ^ (2 * m) * Real.exp (-τ * ev ^ 2) := by
  have hbase : 0 ≤ 1 + |ev| := by positivity
  have ha : 0 ≤ A * (1 + |ev|) ^ m := mul_nonneg hA (pow_nonneg hbase m)
  have hw : Real.exp (-t * ev ^ 2) ≤ Real.exp (-τ * ev ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) (sq_nonneg ev))
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
    ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  calc
    _ ≤ Real.exp (-τ * ev ^ 2) * ((A * (1 + |ev|) ^ m) * (A * (1 + |ev|) ^ m)) :=
      mul_le_mul hw (mul_le_mul hy hx (norm_nonneg _) ha)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
    _ = _ := by
      rw [show 2 * m = m + m by omega, pow_add]
      ring

private theorem summable_heat_weight {I : Type*} (ev : I → ℝ) (C t : ℝ)
    (hC : 0 ≤ C)
    (hcount : ∀ N : ℕ, Set.Finite {i : I | |ev i| ≤ (N : ℝ)} ∧
      ((Set.ncard {i : I | |ev i| ≤ (N : ℝ)} : ℕ) : ℝ) ≤ C * ((N : ℝ) + 1) ^ 4)
    (ht : 0 < t) (m : ℕ) :
    Summable (fun i : I => (1 + |ev i|) ^ m * Real.exp (-t * (ev i) ^ 2)) :=
  SameSpectralPolynomialCountHeatSeriesSummable.original_polynomial_spectral_count_gives_all_heat_weights_summable
    I ev C hC hcount t ht m

private theorem integrate_dominated_series {X V I : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [Countable I]
    (μ : Measure X) (f : I → X → V) (a : I → ℝ) (g : X → ℝ)
    (ha : Summable a) (hg : Integrable g μ)
    (hm : ∀ i, AEStronglyMeasurable (f i) μ)
    (hb : ∀ i x, ‖f i x‖ ≤ a i * g x) :
    (∫ x, ∑' i, f i x ∂μ) = ∑' i, ∫ x, f i x ∂μ := by
  have hSum : HasSum (fun i => ∫ x, f i x ∂μ) (∫ x, ∑' i, f i x ∂μ) := by
    simp only [integral_eq_setToFun]
    refine hasSum_setToFun_of_dominated_convergence _ (fun i x => a i * g x)
      hm (fun i => Eventually.of_forall (hb i)) ?_ ?_ ?_
    · exact Eventually.of_forall fun x => ha.mul_right (g x)
    · simp only [tsum_mul_right]
      exact hg.const_mul _
    · exact Eventually.of_forall fun x => ((ha.mul_right (g x)).of_norm_bounded
        (fun i => hb i x)).hasSum
  exact hSum.tsum_eq.symm

theorem original_coordinate_spectral_kernel_has_locally_uniform_majorant :
  let S4 := S4StereographicMetric.S4;
∀ (n : ℕ),
  let V := EuclideanSpace ℂ (Fin n);
  ∀ (ι : Type v) [Countable ι] (ev : ι → ℝ) (C : ℝ), 0 ≤ C →
    (∀ N : ℕ, Set.Finite {i : ι | |ev i| ≤ (N : ℝ)} ∧
      ((Set.ncard {i : ι | |ev i| ≤ (N : ℝ)} : ℕ) : ℝ) ≤ C * ((N : ℝ) + 1) ^ 4) →
    ∀ (e : ι → S4 → V) (A : ℝ) (m : ℕ), 0 ≤ A →
      (∀ i, Continuous (e i)) →
      (∀ i x, ‖e i x‖ ≤ A * (1 + |ev i|) ^ m) →
      let w := fun (t : ℝ) (i : ι) => Real.exp (-t * (ev i) ^ 2);
      let k := fun (t : ℝ) (x y : S4) (i : ι) =>
        ((w t i : ℂ)) • (innerSL ℂ (e i y)).smulRight (e i x);
      let K := fun (t : ℝ) (x y : S4) => ∑' i, k t x y i;
      (∀ (τ : ℝ), 0 < τ →
        Summable (fun i : ι => A ^ 2 * (1 + |ev i|) ^ (2 * m) * w τ i) ∧
        ∀ (t : ℝ) (x y : S4), τ ≤ t →
          (∀ i, ‖k t x y i‖ ≤ A ^ 2 * (1 + |ev i|) ^ (2 * m) * w τ i) ∧
          Summable (k t x y) ∧
          ‖K t x y‖ ≤ ∑' i, A ^ 2 * (1 + |ev i|) ^ (2 * m) * w τ i) ∧
      ContinuousOn (fun z : ℝ × (S4 × S4) => K z.1 z.2.1 z.2.2)
        {z : ℝ × (S4 × S4) | 0 < z.1} := by
  intro S4 n V ι _ ev C hC hcount e A m hA he hsize w k K
  let majorant (τ : ℝ) (i : ι) := A ^ 2 * (1 + |ev i|) ^ (2 * m) * w τ i
  have hSummable (τ : ℝ) (hτ : 0 < τ) : Summable (majorant τ) := by
    simpa only [majorant, w, mul_assoc] using
      (summable_heat_weight ev C τ hC hcount hτ (2 * m)).mul_left (A ^ 2)
  have hBound (τ t : ℝ) (x y : S4) (ht : τ ≤ t) (i : ι) :
      ‖k t x y i‖ ≤ majorant τ i :=
    weighted_rankOne_norm_le (e i x) (e i y) t τ (ev i) A m hA ht (hsize i x) (hsize i y)
  constructor
  · intro τ hτ
    refine ⟨hSummable τ hτ, ?_⟩
    intro t x y ht
    refine ⟨hBound τ t x y ht, (hSummable τ hτ).of_norm_bounded (hBound τ t x y ht), ?_⟩
    exact tsum_of_norm_bounded (hSummable τ hτ).hasSum (hBound τ t x y ht)
  · have hEach (i : ι) : Continuous (fun z : ℝ × (S4 × S4) => k z.1 z.2.1 z.2.2 i) := by
      have hw : Continuous (fun z : ℝ × (S4 × S4) => (w z.1 i : ℂ)) :=
        Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_fst.neg.mul continuous_const))
      exact hw.smul (rankOne_continuous
        ((he i).comp continuous_snd.fst) ((he i).comp continuous_snd.snd))
    intro z hz
    let τ := z.1 / 2
    have hτ : 0 < τ := half_pos hz
    have hzτ : τ < z.1 := half_lt_self hz
    have hLocal : ContinuousOn (fun q : ℝ × (S4 × S4) => K q.1 q.2.1 q.2.2)
        {q | τ ≤ q.1} :=
      continuousOn_tsum (fun i => (hEach i).continuousOn) (hSummable τ hτ)
        (fun i q hq => hBound τ q.1 q.2.1 q.2.2 hq i)
    have hNeighbor : {q : ℝ × (S4 × S4) | τ ≤ q.1} ∈ 𝓝 z :=
      Filter.mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds hzτ)
        (fun q hq => show τ ≤ q.1 from le_of_lt (show τ < q.1 from hq))
    exact ((hLocal z hzτ.le).continuousAt hNeighbor).continuousWithinAt

run_cmd recordBoundary "ACTUAL_LOCALLY_UNIFORM_RANK_ONE_SERIES"

theorem original_spectral_kernel_respects_same_pointwise_range :
  let S4 := S4StereographicMetric.S4;
∀ (n : ℕ),
  let V := EuclideanSpace ℂ (Fin n);
  ∀ (ι : Type v) [Countable ι] (ev : ι → ℝ) (C : ℝ), 0 ≤ C →
    (∀ N : ℕ, Set.Finite {i : ι | |ev i| ≤ (N : ℝ)} ∧
      ((Set.ncard {i : ι | |ev i| ≤ (N : ℝ)} : ℕ) : ℝ) ≤ C * ((N : ℝ) + 1) ^ 4) →
    ∀ (e : ι → S4 → V) (A : ℝ) (m : ℕ), 0 ≤ A →
      (∀ i, Continuous (e i)) →
      (∀ i x, ‖e i x‖ ≤ A * (1 + |ev i|) ^ m) →
      let w := fun (t : ℝ) (i : ι) => Real.exp (-t * (ev i) ^ 2);
      let k := fun (t : ℝ) (x y : S4) (i : ι) =>
        ((w t i : ℂ)) • (innerSL ℂ (e i y)).smulRight (e i x);
      let K := fun (t : ℝ) (x y : S4) => ∑' i, k t x y i;
      ∀ P : S4 → V →L[ℂ] V,
        (∀ (x : S4) (a b : V), inner ℂ (P x a) b = inner ℂ a (P x b)) →
        (∀ i x, P x (e i x) = e i x) →
        ∀ (t : ℝ), 0 < t → ∀ (x y : S4),
          (P x).comp ((K t x y).comp (P y)) = K t x y := by
  intro S4 n V ι _ ev C hC hcount e A m hA he hsize w k K P hAdj hFixed t ht x y
  have hMajor := original_coordinate_spectral_kernel_has_locally_uniform_majorant
    n ι ev C hC hcount e A m hA he hsize
  have hSum : Summable (k t x y) := ((hMajor.1 t ht).2 t x y le_rfl).2.1
  let sandwich : (V →L[ℂ] V) →L[ℂ] (V →L[ℂ] V) :=
    ((ContinuousLinearMap.compL ℂ V V V) (P x)).comp
      ((ContinuousLinearMap.compL ℂ V V V).flip (P y))
  have hTerm (i : ι) : sandwich (k t x y i) = k t x y i := by
    apply ContinuousLinearMap.ext
    intro z
    change P x (((w t i : ℂ)) • (inner ℂ (e i y) (P y z) • e i x)) =
      ((w t i : ℂ)) • (inner ℂ (e i y) z • e i x)
    rw [← hAdj y (e i y) z, hFixed i y, map_smul, map_smul, hFixed i x]
  change sandwich (∑' i, k t x y i) = ∑' i, k t x y i
  rw [sandwich.map_tsum hSum]
  exact tsum_congr hTerm

run_cmd recordBoundary "ACTUAL_ORIGINAL_POINTWISE_RANGE"

set_option maxHeartbeats 450000 in
theorem original_spectral_kernel_integrates_same_heat_operator :
  let S4 := S4StereographicMetric.S4;
∀ (n : ℕ),
  let V := EuclideanSpace ℂ (Fin n);
  ∀ (ι : Type v) [Countable ι] (ev : ι → ℝ) (C : ℝ), 0 ≤ C →
    (∀ N : ℕ, Set.Finite {i : ι | |ev i| ≤ (N : ℝ)} ∧
      ((Set.ncard {i : ι | |ev i| ≤ (N : ℝ)} : ℕ) : ℝ) ≤ C * ((N : ℝ) + 1) ^ 4) →
    ∀ (e : ι → S4 → V) (A : ℝ) (m : ℕ), 0 ≤ A →
      (∀ i, Continuous (e i)) →
      (∀ i x, ‖e i x‖ ≤ A * (1 + |ev i|) ^ m) →
      let w := fun (t : ℝ) (i : ι) => Real.exp (-t * (ev i) ^ 2);
      let k := fun (t : ℝ) (x y : S4) (i : ι) =>
        ((w t i : ℂ)) • (innerSL ℂ (e i y)).smulRight (e i x);
      let K := fun (t : ℝ) (x y : S4) => ∑' i, k t x y i;
      letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
      letI : BorelSpace S4 := S4RoundVolume.borelSpace;
      let μ := S4RoundVolume.roundVolume;
      letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1;
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (J : H →ₗᵢ[ℂ] Lp V 2 μ) (b : ι → H),
        (∀ i, ‖b i‖ = 1) →
        (∀ i, (fun p : S4 => J (b i) p) =ᵐ[μ] e i) →
        ∀ (HT : ℝ → H →L[ℂ] H),
          (∀ (t : ℝ), 0 < t → ∀ f : H,
            HT t f = ∑' i, (((w t i : ℂ)) * inner ℂ (b i) f) • b i) →
          ∀ (t : ℝ), 0 < t → ∀ f : H,
            ∃ F : ContinuousMap S4 V,
              (∀ x : S4,
                Integrable (fun y : S4 => K t x y (J f y)) μ ∧
                F x = (∫ y : S4, K t x y (J f y) ∂μ) ∧
                F x = ∑' i, (((w t i : ℂ)) * inner ℂ (b i) f) • e i x) ∧
              ContinuousMap.toLp 2 μ ℂ F = J (HT t f) := by
  intro S4 n V ι _ ev C hC hcount e A m hA he hsize w k K
  let _ : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  let _ : BorelSpace S4 := S4RoundVolume.borelSpace
  let μ : Measure S4 := S4RoundVolume.roundVolume
  let _ : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  dsimp only
  intro H _ _ _ J b hb hRead HT hHeat t ht f
  have hMajor := original_coordinate_spectral_kernel_has_locally_uniform_majorant
    n ι ev C hC hcount e A m hA he hsize
  let majorant (i : ι) := A ^ 2 * (1 + |ev i|) ^ (2 * m) * w t i
  have hMajorSum : Summable majorant := (hMajor.1 t ht).1
  have hKBound (x y : S4) := (hMajor.1 t ht).2 t x y le_rfl
  have hWeight (i : ι) : 0 ≤ w t i := (Real.exp_pos _).le
  have hWeightSum : Summable (w t) := by
    simpa only [w, pow_zero, one_mul] using summable_heat_weight ev C t hC hcount ht 0
  let coeff (i : ι) := (w t i : ℂ) * inner ℂ (b i) f
  have hCoeff (i : ι) : ‖coeff i‖ ≤ w t i * ‖f‖ := by
    change ‖(w t i : ℂ) * inner ℂ (b i) f‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hWeight i)]
    apply mul_le_mul_of_nonneg_left _ (hWeight i)
    simpa only [hb i, one_mul] using norm_inner_le_norm (𝕜 := ℂ) (b i) f
  have hBasisSeries : Summable (fun i => coeff i • b i) :=
    (hWeightSum.mul_right ‖f‖).of_norm_bounded (fun i => by
      simpa only [norm_smul, hb i, mul_one] using hCoeff i)
  let eC (i : ι) : C(S4, V) := ⟨e i, he i⟩
  let FTerm (i : ι) : C(S4, V) := coeff i • eC i
  have hFTerm : Summable FTerm := by
    apply ((summable_heat_weight ev C t hC hcount ht m).mul_left
      (A * ‖f‖)).of_norm_bounded
    intro i
    have ha : 0 ≤ A * (1 + |ev i|) ^ m := by positivity
    have hEi : ‖eC i‖ ≤ A * (1 + |ev i|) ^ m :=
      (ContinuousMap.norm_le _ ha).2 (hsize i)
    change ‖coeff i • eC i‖ ≤ (A * ‖f‖) * ((1 + |ev i|) ^ m * w t i)
    rw [norm_smul]
    calc
      _ ≤ (w t i * ‖f‖) * (A * (1 + |ev i|) ^ m) :=
        mul_le_mul (hCoeff i) hEi (norm_nonneg _) (mul_nonneg (hWeight i) (norm_nonneg _))
      _ = _ := by ring
  let F : C(S4, V) := ∑' i, FTerm i
  have hEval (x : S4) : F x = ∑' i, coeff i • e i x :=
    (ContinuousMap.evalCLM ℂ x).map_tsum hFTerm
  have hPair (i : ι) : (∫ y : S4, inner ℂ (e i y) (J f y) ∂μ) = inner ℂ (b i) f := by
    calc
      _ = ∫ y : S4, inner ℂ (J (b i) y) (J f y) ∂μ :=
        integral_congr_ae ((hRead i).mono (fun y hy =>
          congrArg (fun a : V => inner ℂ a (J f y)) hy.symm))
      _ = inner ℂ (J (b i)) (J f) := (L2.inner_def (𝕜 := ℂ) _ _).symm
      _ = _ := J.inner_map_map _ _
  have hIsL1 : Integrable (fun y : S4 => J f y) μ :=
    (Lp.memLp (J f)).integrable (by norm_num)
  have hEvalContinuous : Continuous (fun z : (V →L[ℂ] V) × V => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hReads (x : S4) :
      Integrable (fun y : S4 => K t x y (J f y)) μ ∧
      F x = (∫ y : S4, K t x y (J f y) ∂μ) ∧
      F x = ∑' i, coeff i • e i x := by
    have hTermCont (i : ι) : Continuous (fun y : S4 => k t x y i) := by
      have hw : Continuous (fun _ : S4 => (w t i : ℂ)) := continuous_const
      have hx : Continuous (fun _ : S4 => e i x) := continuous_const
      exact hw.smul (rankOne_continuous hx (he i))
    have hKx : Continuous (fun y : S4 => K t x y) :=
      continuous_tsum hTermCont hMajorSum (fun i y => (hKBound x y).1 i)
    have hMeas : AEStronglyMeasurable (fun y : S4 => K t x y (J f y)) μ :=
      hEvalContinuous.comp_aestronglyMeasurable
        (hKx.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable (J f)))
    have hInt : Integrable (fun y : S4 => K t x y (J f y)) μ :=
      (hIsL1.norm.const_mul (∑' i, majorant i)).mono' hMeas
        (Eventually.of_forall fun y => ((K t x y).le_opNorm (J f y)).trans
          (mul_le_mul_of_nonneg_right (hKBound x y).2.2 (norm_nonneg _)))
    refine ⟨hInt, ?_, hEval x⟩
    let term (i : ι) (y : S4) := k t x y i (J f y)
    have hTermMeas (i : ι) : AEStronglyMeasurable (term i) μ :=
      hEvalContinuous.comp_aestronglyMeasurable
        ((hTermCont i).aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable (J f)))
    have hTermBound (i : ι) (y : S4) : ‖term i y‖ ≤ majorant i * ‖J f y‖ :=
      ((k t x y i).le_opNorm (J f y)).trans
        (mul_le_mul_of_nonneg_right ((hKBound x y).1 i) (norm_nonneg _))
    have hTermIntegral (i : ι) : (∫ y, term i y ∂μ) = coeff i • e i x := by
      change (∫ y : S4, (w t i : ℂ) • (inner ℂ (e i y) (J f y) • e i x) ∂μ) = _
      simp only [smul_smul, integral_smul_const, integral_const_mul, hPair, coeff]
    calc
      F x = ∑' i, coeff i • e i x := hEval x
      _ = ∑' i, ∫ y, term i y ∂μ := tsum_congr (fun i => (hTermIntegral i).symm)
      _ = ∫ y, ∑' i, term i y ∂μ :=
        (integrate_dominated_series μ term majorant (fun y => ‖J f y‖) hMajorSum
          hIsL1.norm hTermMeas hTermBound).symm
      _ = ∫ y, K t x y (J f y) ∂μ := integral_congr_ae (Eventually.of_forall fun y =>
        ((ContinuousLinearMap.apply ℂ V (J f y)).map_tsum (hKBound x y).2.1).symm)
  have hToLpF : ContinuousMap.toLp 2 μ ℂ F = J (HT t f) := by
    let toLp := (ContinuousMap.toLp 2 μ ℂ : C(S4,V) →L[ℂ] Lp V 2 μ)
    have hToLp (i : ι) : toLp (eC i) = J (b i) := by
      apply Lp.ext
      exact (ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) (eC i)).trans (hRead i).symm
    calc
      toLp F = ∑' i, toLp (FTerm i) := toLp.map_tsum hFTerm
      _ = ∑' i, J (coeff i • b i) := tsum_congr fun i => by
        change toLp (coeff i • eC i) = J (coeff i • b i)
        rw [map_smul, map_smul, hToLp]
      _ = J (∑' i, coeff i • b i) := (J.toContinuousLinearMap.map_tsum hBasisSeries).symm
      _ = J (HT t f) := congrArg J (hHeat t ht f).symm
  exact ⟨F, hReads, hToLpF⟩

run_cmd recordBoundary "ACTUAL_NATIVE_L2_HEAT_FROM_SAME_SERIES"

set_option maxHeartbeats 450000 in
theorem original_twisted_diagonal_integral_is_same_weighted_trace :
  let S4 := S4StereographicMetric.S4;
∀ (n : ℕ),
  let V := EuclideanSpace ℂ (Fin n);
  ∀ (ι : Type v) [Countable ι] (ev : ι → ℝ) (C : ℝ), 0 ≤ C →
    (∀ N : ℕ, Set.Finite {i : ι | |ev i| ≤ (N : ℝ)} ∧
      ((Set.ncard {i : ι | |ev i| ≤ (N : ℝ)} : ℕ) : ℝ) ≤ C * ((N : ℝ) + 1) ^ 4) →
    ∀ (e : ι → S4 → V) (A : ℝ) (m : ℕ), 0 ≤ A →
      (∀ i, Continuous (e i)) →
      (∀ i x, ‖e i x‖ ≤ A * (1 + |ev i|) ^ m) →
      let w := fun (t : ℝ) (i : ι) => Real.exp (-t * (ev i) ^ 2);
      let k := fun (t : ℝ) (x y : S4) (i : ι) =>
        ((w t i : ℂ)) • (innerSL ℂ (e i y)).smulRight (e i x);
      let K := fun (t : ℝ) (x y : S4) => ∑' i, k t x y i;
      letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
      letI : BorelSpace S4 := S4RoundVolume.borelSpace;
      let μ := S4RoundVolume.roundVolume;
      letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1;
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (J : H →ₗᵢ[ℂ] Lp V 2 μ) (b : ι → H),
        (∀ i, ‖b i‖ = 1) →
        (∀ i, (fun p : S4 => J (b i) p) =ᵐ[μ] e i) →
        ∀ (g gInv : S4 → S4) (T : S4 → V →L[ℂ] V) (B : H →L[ℂ] H),
          Continuous g → Continuous gInv → Continuous T →
          (∀ p : S4, gInv (g p) = p) → MeasurePreserving g μ μ →
          (∀ i, (fun p : S4 => J (B (b i)) p) =ᵐ[μ]
            (fun p : S4 => T p (e i (gInv p)))) →
          ∀ (t : ℝ), 0 < t →
            let tr := fun L : V →L[ℂ] V => LinearMap.trace ℂ V L.toLinearMap;
            (Summable (fun i : ι => ((w t i : ℂ)) * inner ℂ (b i) (B (b i)))) ∧
            Integrable (fun p : S4 => tr ((T p).comp (K t (gInv p) p))) μ ∧
            (∫ p : S4, tr ((T p).comp (K t (gInv p) p)) ∂μ) =
              (∑' i, ((w t i : ℂ)) * inner ℂ (b i) (B (b i))) ∧
            (∫ p : S4, tr ((T p).comp (K t (gInv p) p)) ∂μ) =
              ∫ p : S4, tr ((K t p (g p)).comp (T (g p))) ∂μ := by
  intro S4 n V ι _ ev C hC hcount e A m hA he hsize w k K
  let _ : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  let _ : BorelSpace S4 := S4RoundVolume.borelSpace
  let μ : Measure S4 := S4RoundVolume.roundVolume
  let _ : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  dsimp only
  intro H _ _ _ J b hb hRead g gInv T B _ hgInv hT hInv hMeasure hB t ht
  let tr (L : V →L[ℂ] V) := LinearMap.trace ℂ V L.toLinearMap
  have hMajor := original_coordinate_spectral_kernel_has_locally_uniform_majorant
    n ι ev C hC hcount e A m hA he hsize
  let majorant (i : ι) := A ^ 2 * (1 + |ev i|) ^ (2 * m) * w t i
  have hMajorSum : Summable majorant := (hMajor.1 t ht).1
  have hKBound (x y : S4) := (hMajor.1 t ht).2 t x y le_rfl
  have hWeight (i : ι) : 0 ≤ w t i := (Real.exp_pos _).le
  have hWeightSum : Summable (w t) := by
    simpa only [w, pow_zero, one_mul] using summable_heat_weight ev C t hC hcount ht 0
  let traceC : (V →L[ℂ] V) →L[ℂ] ℂ :=
    ((LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap
  let TC : C(S4, V →L[ℂ] V) := ⟨T, hT⟩
  let diag (p : S4) := tr ((T p).comp (K t (gInv p) p))
  let term (i : ι) (p : S4) := tr ((T p).comp (k t (gInv p) p i))
  have hk (i : ι) : Continuous (fun p : S4 => k t (gInv p) p i) := by
    have hw : Continuous (fun _ : S4 => (w t i : ℂ)) := continuous_const
    have hx : Continuous (fun p : S4 => e i (gInv p)) := (he i).comp hgInv
    exact hw.smul (rankOne_continuous hx (he i))
  have hKDiagonal : Continuous (fun p : S4 => K t (gInv p) p) :=
    continuous_tsum hk hMajorSum (fun i p => (hKBound (gInv p) p).1 i)
  have hTraceContinuous : Continuous (fun L : V →L[ℂ] V => tr L) := traceC.continuous
  have hDiag : Continuous diag := hTraceContinuous.comp (hT.clm_comp hKDiagonal)
  have hDiagInt : Integrable diag μ :=
    hDiag.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hTermMeas (i : ι) : AEStronglyMeasurable (term i) μ :=
    (hTraceContinuous.comp (hT.clm_comp (hk i))).aestronglyMeasurable
  have hTermBound (i : ι) (p : S4) :
      ‖term i p‖ ≤ majorant i * (‖traceC‖ * ‖TC‖) := by
    let R := k t (gInv p) p i
    calc
      ‖term i p‖ ≤ ‖traceC‖ * ‖(T p).comp R‖ := by
        change ‖traceC ((T p).comp R)‖ ≤ ‖traceC‖ * ‖(T p).comp R‖
        exact traceC.le_opNorm ((T p).comp R)
      _ ≤ ‖traceC‖ * (‖T p‖ * ‖R‖) :=
        mul_le_mul_of_nonneg_left ((T p).opNorm_comp_le R) (norm_nonneg traceC)
      _ ≤ ‖traceC‖ * (‖TC‖ * majorant i) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (TC.norm_coe_le_norm p) ((hKBound (gInv p) p).1 i)
            (norm_nonneg R) (norm_nonneg TC)) (norm_nonneg traceC)
      _ = _ := by ring
  have hDiagSum (p : S4) : diag p = ∑' i, term i p := by
    let L := traceC.comp ((ContinuousLinearMap.compL ℂ V V V) (T p))
    exact L.map_tsum (hKBound (gInv p) p).2.1
  have hTraceTerm (i : ι) (p : S4) :
      term i p = (w t i : ℂ) * inner ℂ (e i p) (T p (e i (gInv p))) := by
    have hm : ((T p).comp (k t (gInv p) p i)).toLinearMap =
        (w t i : ℂ) • ((innerSL ℂ (e i p)).toLinearMap.smulRight (T p (e i (gInv p)))) := by
      apply LinearMap.ext
      intro z
      change T p ((w t i : ℂ) • (inner ℂ (e i p) z • e i (gInv p))) =
        (w t i : ℂ) • (inner ℂ (e i p) z • T p (e i (gInv p)))
      rw [map_smul, map_smul]
    change LinearMap.trace ℂ V ((T p).comp (k t (gInv p) p i)).toLinearMap = _
    rw [hm, map_smul, LinearMap.trace_smulRight]
    rfl
  have hPair (i : ι) : (∫ p : S4, inner ℂ (e i p) (T p (e i (gInv p))) ∂μ) =
      inner ℂ (b i) (B (b i)) := by
    calc
      _ = ∫ p : S4, inner ℂ (J (b i) p) (J (B (b i)) p) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hRead i, hB i] with p h₁ h₂
        exact congrArg₂ (fun a b : V => inner ℂ a b) h₁.symm h₂.symm
      _ = inner ℂ (J (b i)) (J (B (b i))) := (L2.inner_def (𝕜 := ℂ) _ _).symm
      _ = _ := J.inner_map_map _ _
  have hTermIntegral (i : ι) : (∫ p, term i p ∂μ) =
      (w t i : ℂ) * inner ℂ (b i) (B (b i)) := by
    simp_rw [hTraceTerm i, integral_const_mul, hPair i]
  have hSeries : Summable (fun i => (w t i : ℂ) * inner ℂ (b i) (B (b i))) := by
    apply (hWeightSum.mul_right ‖B‖).of_norm_bounded
    intro i
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hWeight i)]
    apply mul_le_mul_of_nonneg_left _ (hWeight i)
    calc
      _ ≤ ‖b i‖ * ‖B (b i)‖ := norm_inner_le_norm _ _
      _ ≤ ‖B‖ := by simpa only [hb i, one_mul, mul_one] using B.le_opNorm (b i)
  refine ⟨hSeries, hDiagInt, ?_, ?_⟩
  · calc
      (∫ p, diag p ∂μ) = ∫ p, ∑' i, term i p ∂μ :=
        integral_congr_ae (Eventually.of_forall hDiagSum)
      _ = ∑' i, ∫ p, term i p ∂μ :=
        integrate_dominated_series μ term majorant (fun _ => ‖traceC‖ * ‖TC‖) hMajorSum
          (integrable_const _) hTermMeas hTermBound
      _ = _ := tsum_congr hTermIntegral
  · have hmapped : AEStronglyMeasurable diag (Measure.map g μ) := by
      rw [hMeasure.map_eq]
      exact hDiagInt.aestronglyMeasurable
    have hChange := integral_map hMeasure.measurable.aemeasurable hmapped
    rw [hMeasure.map_eq] at hChange
    calc
      (∫ p, diag p ∂μ) = ∫ p, diag (g p) ∂μ := hChange
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with p
        change tr ((T (g p)).comp (K t (gInv (g p)) (g p))) =
          tr ((K t p (g p)).comp (T (g p)))
        rw [hInv p]
        exact LinearMap.trace_comp_comm' (K t p (g p)).toLinearMap (T (g p)).toLinearMap

run_cmd recordBoundary "ACTUAL_SAME_TWISTED_DIAGONAL_AND_MEASURE_CHANGE"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameCoordinateSpectralHeatKernel
