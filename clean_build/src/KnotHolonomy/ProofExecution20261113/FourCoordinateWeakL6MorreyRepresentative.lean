import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2Mollifier
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateMollifierWeakDerivative
import KnotHolonomy.ProofExecution20261113.FourCoordinateSmoothMorreyHolder
import KnotHolonomy.ProofExecution20261113.FourCoordinateRealL6MollifierApproximation
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeakL6MorreyRepresentative

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open Filter
open scoped MeasureTheory
open scoped Topology
open scoped ContDiff
open scoped ENNReal
open scoped NNReal
open scoped Pointwise
open scoped BigOperators
open scoped BoundedContinuousFunction
open scoped InnerProductSpace

open Function
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

private abbrev μ : Measure E4 := volume
private abbrev C4 := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev E6 (f : E4 → ℝ) := (eLpNorm f 6 μ).toReal
private abbrev scalarMollify (k : E4 → ℝ) (ε : ℝ) (f : E4 → ℝ) (x : E4) : ℝ :=
  ∫ z : E4, k z • f (x - ε • z) ∂μ
private abbrev complexMollify (k : E4 → ℝ) (ε : ℝ) (f : E4 → C4) (x : E4) : C4 :=
  ∫ z : E4, k z • f (x - ε • z) ∂μ

private def testVector : C4 := EuclideanSpace.single ((0, 0) : Fin 2 × Fin 2) (1 : ℂ)

private theorem testVector_norm : ‖testVector‖ = 1 := by simp [testVector]

private def embedReal : ℝ →ₗᵢ[ℝ] C4 where
  toLinearMap :=
    { toFun := fun t => t • testVector
      map_add' := fun x y => add_smul x y testVector
      map_smul' := fun r t => mul_smul r t testVector }
  norm_map' := fun t => by simp [norm_smul, testVector_norm]

private def complexProbe : C4 →L[ℝ] ℂ := (innerSL ℂ testVector).restrictScalars ℝ

private theorem inner_embedReal (r : ℝ) (v : C4) :
    inner ℂ (embedReal r) v = (r : ℂ) * complexProbe v := by
  change inner ℂ (r • testVector) v = (r : ℂ) * inner ℂ testVector v
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left]
  rfl

private theorem integrate_complex_of_parts (f : E4 → ℂ)
    (hr : Integrable (fun x => (f x).re) μ) (hi : Integrable (fun x => (f x).im) μ) :
    Integrable f μ := by
  have hReal : Integrable (fun x => ((f x).re : ℂ)) μ :=
    Complex.ofRealLI.toContinuousLinearMap.integrable_comp hr
  have hImag : Integrable (fun x => ((f x).im : ℂ)) μ :=
    Complex.ofRealLI.toContinuousLinearMap.integrable_comp hi
  apply (hReal.add (hImag.mul_const Complex.I)).congr
  exact Eventually.of_forall fun x => by
    apply Complex.ext <;> simp

private theorem compact_supported_l2 (K : Set E4) (hK : IsCompact K) (u : E4 → ℝ)
    (hu : MemLp u 6 μ) (hs : support u ⊆ K) : MemLp u 2 μ :=
  hu.mono_exponent_of_measure_support_ne_top (s := K)
    (fun x hx => notMem_support.mp (fun h => hx (hs h))) hK.measure_lt_top.ne (by norm_num)

private theorem real_directional_mollification (k : E4 → ℝ)
    (hk : ContDiff ℝ ∞ k) (hkCompact : HasCompactSupport k) (u g : E4 → ℝ) (i : Fin 4)
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ)
    (hWD : ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x => g x * φ x) μ ∧
      Integrable (fun x => u x * fderiv ℝ φ x (basis i)) μ ∧
      (∫ x, g x * φ x ∂μ) = -(∫ x, u x * fderiv ℝ φ x (basis i) ∂μ))
    (ε : ℝ) (hε : 0 < ε) (hs : ContDiff ℝ ∞ (scalarMollify k ε u)) :
    ∀ x, fderiv ℝ (scalarMollify k ε u) x (basis i) = scalarMollify k ε g x := by
  let U := embedReal ∘ u
  let G := embedReal ∘ g
  have hU : MemLp U 2 μ := embedReal.toContinuousLinearMap.comp_memLp' hu
  have hG : MemLp G 2 μ := embedReal.toContinuousLinearMap.comp_memLp' hg
  have hWeak : ∀ φ : E4 → C4, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x => inner ℂ (G x) (φ x)) μ ∧
      Integrable (fun x => inner ℂ (U x) (fderiv ℝ φ x (basis i))) μ ∧
      (∫ x, inner ℂ (G x) (φ x) ∂μ) = -(∫ x, inner ℂ (U x) (fderiv ℝ φ x (basis i)) ∂μ) := by
    intro φ hφ hφc
    let Lr := Complex.reCLM.comp complexProbe
    let Li := Complex.imCLM.comp complexProbe
    let φr := Lr ∘ φ
    let φi := Li ∘ φ
    obtain ⟨hgr, hur, hIdr⟩ := hWD φr (Lr.contDiff.comp hφ) (hφc.comp_left Lr.map_zero)
    obtain ⟨hgi, hui, hIdi⟩ := hWD φi (Li.contDiff.comp hφ) (hφc.comp_left Li.map_zero)
    have hD (L : C4 →L[ℝ] ℝ) (x : E4) :
        fderiv ℝ (L ∘ φ) x (basis i) = L (fderiv ℝ φ x (basis i)) := by
      have h := (L.hasFDerivAt.comp x ((hφ.differentiable (by simp)) x).hasFDerivAt).fderiv
      exact congrArg (fun T : E4 →L[ℝ] ℝ => T (basis i)) h
    let a := fun x => inner ℂ (G x) (φ x)
    let b := fun x => inner ℂ (U x) (fderiv ℝ φ x (basis i))
    have haR (x : E4) : (a x).re = g x * φr x := by
      change (inner ℂ (embedReal (g x)) (φ x)).re = _
      rw [inner_embedReal]
      simp [φr, Lr, Complex.mul_re]
    have haI (x : E4) : (a x).im = g x * φi x := by
      change (inner ℂ (embedReal (g x)) (φ x)).im = _
      rw [inner_embedReal]
      simp [φi, Li, Complex.mul_im]
    have hbR (x : E4) : (b x).re = u x * fderiv ℝ φr x (basis i) := by
      change (inner ℂ (embedReal (u x)) (fderiv ℝ φ x (basis i))).re = _
      rw [inner_embedReal, hD Lr x]
      simp [Lr, Complex.mul_re]
    have hbI (x : E4) : (b x).im = u x * fderiv ℝ φi x (basis i) := by
      change (inner ℂ (embedReal (u x)) (fderiv ℝ φ x (basis i))).im = _
      rw [inner_embedReal, hD Li x]
      simp [Li, Complex.mul_im]
    have ha := integrate_complex_of_parts a
      (hgr.congr (Eventually.of_forall (fun x => (haR x).symm)))
      (hgi.congr (Eventually.of_forall (fun x => (haI x).symm)))
    have hb := integrate_complex_of_parts b
      (hur.congr (Eventually.of_forall (fun x => (hbR x).symm)))
      (hui.congr (Eventually.of_forall (fun x => (hbI x).symm)))
    refine ⟨ha, hb, ?_⟩
    change (∫ x, a x ∂μ) = -(∫ x, b x ∂μ)
    apply Complex.ext
    · change RCLike.re (∫ x, a x ∂μ) = -RCLike.re (∫ x, b x ∂μ)
      rw [← integral_re ha, ← integral_re hb]
      change (∫ x, (a x).re ∂μ) = -(∫ x, (b x).re ∂μ)
      simpa only [haR, hbR] using hIdr
    · change RCLike.im (∫ x, a x ∂μ) = -RCLike.im (∫ x, b x ∂μ)
      rw [← integral_im ha, ← integral_im hb]
      change (∫ x, (a x).im ∂μ) = -(∫ x, (b x).im ∂μ)
      simpa only [haI, hbI] using hIdi
  have hM (v : E4 → ℝ) : complexMollify k ε (embedReal ∘ v) = embedReal ∘ scalarMollify k ε v := by
    funext x
    simpa only [complexMollify, scalarMollify, Function.comp_def, map_smul] using
      embedReal.integral_comp_comm (μ := μ) (fun z : E4 => k z • v (x - ε • z))
  intro x
  have hAct := S4FourCoordinateMollifierWeakDerivative.four_coordinate_mollification_commutes_with_weak_derivative
    k hk hkCompact U G i hU hG hWeak ε hε x
  change fderiv ℝ (complexMollify k ε (embedReal ∘ u)) x (basis i) =
    complexMollify k ε (embedReal ∘ g) x at hAct
  rw [hM u, hM g] at hAct
  have hD := (embedReal.toContinuousLinearMap.hasFDerivAt.comp x
    ((hs.differentiable (by simp)) x).hasFDerivAt).fderiv
  apply embedReal.injective
  calc
    _ = fderiv ℝ (embedReal ∘ scalarMollify k ε u) x (basis i) :=
      (congrArg (fun T : E4 →L[ℝ] C4 => T (basis i)) hD).symm
    _ = _ := hAct

run_cmd Lean.logInfo "B425_REAL_TESTS_AND_ACTUAL_WEAK_DERIVATIVE"

private theorem opNorm_le_four_directions (L : E4 →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i : Fin 4, ‖L (basis i)‖ := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hb (i : Fin 4) : b i = basis i := EuclideanSpace.basisFun_apply (Fin 4) ℝ i
  apply L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro v
  have hRep : ∑ i : Fin 4, (inner ℝ (basis i) v) • basis i = v := by
    simpa only [hb] using b.sum_repr' v
  have hMap : L v = ∑ i : Fin 4, (inner ℝ (basis i) v) • L (basis i) := by
    calc
      L v = L (∑ i : Fin 4, inner ℝ (basis i) v • basis i) := congrArg L hRep.symm
      _ = _ := by simp only [map_sum, map_smul]
  rw [hMap]
  calc
    _ ≤ ∑ i : Fin 4, ‖(inner ℝ (basis i) v) • L (basis i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, ‖L (basis i)‖ * ‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hBasis : ‖basis i‖ = 1 := by simp [basis]
      have hInner : ‖inner ℝ (basis i) v‖ ≤ ‖v‖ := by
        simpa only [Real.norm_eq_abs, hBasis, one_mul] using abs_real_inner_le_norm (basis i) v
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left hInner (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

private theorem gradient_l6 (f : E4 → ℝ) (hf : ContDiff ℝ 1 f)
    (h : ∀ i : Fin 4, MemLp (fun x => fderiv ℝ f x (basis i)) 6 μ) :
    MemLp (fderiv ℝ f) 6 μ ∧ (eLpNorm (fderiv ℝ f) 6 μ).toReal ≤
      ∑ i : Fin 4, E6 (fun x => fderiv ℝ f x (basis i)) := by
  let p := fun (i : Fin 4) (x : E4) => fderiv ℝ f x (basis i)
  let q := fun (i : Fin 4) (x : E4) => ‖p i x‖
  have hNorm (i : Fin 4) : eLpNorm (q i) 6 μ = eLpNorm (p i) 6 μ :=
    eLpNorm_norm _ (h i).aestronglyMeasurable
  have hOp : eLpNorm (fderiv ℝ f) 6 μ ≤ ∑ i : Fin 4, eLpNorm (p i) 6 μ := by
    calc
      _ ≤ eLpNorm (∑ i, q i) 6 μ := by
        apply eLpNorm_mono_ae_real (hf.continuous_fderiv one_ne_zero).aestronglyMeasurable
        exact Eventually.of_forall (fun x => by
          simpa only [Finset.sum_apply] using (opNorm_le_four_directions (fderiv ℝ f x)))
      _ ≤ ∑ i, eLpNorm (q i) 6 μ := eLpNorm_sum_le (by norm_num)
      _ = _ := Finset.sum_congr rfl fun i _ => hNorm i
  have hFin : (∑ i : Fin 4, eLpNorm (p i) 6 μ) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => (h i).eLpNorm_ne_top
  refine ⟨hOp.trans_lt (lt_top_iff_ne_top.mpr hFin), ?_⟩
  have hReal := ENNReal.toReal_mono hFin hOp
  rw [ENNReal.toReal_sum (fun i _ => (h i).eLpNorm_ne_top)] at hReal
  exact hReal

private theorem e6_triangle_to_same (a b v : E4 → ℝ)
    (ha : MemLp a 6 μ) (hb : MemLp b 6 μ) (hv : MemLp v 6 μ) :
    E6 (a - b) ≤ E6 (a - v) + E6 (b - v) := by
  have he : a - b = (a - v) - (b - v) := by ext x; simp only [Pi.sub_apply]; ring
  rw [he]
  have h1 := eLpNorm_sub_le (μ := μ) (f := a - v) (g := b - v) (by norm_num : (1 : ℝ≥0∞) ≤ 6)
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(ha.sub hv).eLpNorm_ne_top,
    (hb.sub hv).eLpNorm_ne_top⟩) h1
  rwa [ENNReal.toReal_add (ha.sub hv).eLpNorm_ne_top (hb.sub hv).eLpNorm_ne_top] at h2

run_cmd Lean.logInfo "B425_OPERATOR_NORM_FOUR_DIRECTIONS"

private theorem uniform_supported_l6 (J : Set E4) (hJ : IsCompact J) (F : ℕ → E4 →ᵇ ℝ)
    (w : E4 →ᵇ ℝ) (hF : Tendsto F atTop (𝓝 w))
    (hFJ : ∀ n, support (F n : E4 → ℝ) ⊆ J) (hwJ : support (w : E4 → ℝ) ⊆ J) :
    Tendsto (fun n => eLpNorm (fun x => w x - F n x) 6 μ) atTop (𝓝 0) := by
  let M := μ J ^ (1 / 6 : ℝ)
  have hM : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hJ.measure_lt_top.ne
  have hbound (n : ℕ) : eLpNorm (fun x => w x - F n x) 6 μ ≤ ENNReal.ofReal ‖w - F n‖ * M := by
    calc
      _ ≤ eLpNorm (J.indicator fun _ : E4 => ‖w - F n‖) 6 μ := by
        apply eLpNorm_mono_ae_real (w.continuous.sub (F n).continuous).aestronglyMeasurable
        refine Eventually.of_forall fun x => ?_
        by_cases hx : x ∈ J
        · rw [Set.indicator_of_mem hx]
          exact (BoundedContinuousFunction.norm_le (norm_nonneg (w - F n))).1 le_rfl x
        · have hWx : w x = 0 := notMem_support.mp (fun hs => hx (hwJ hs))
          have hFx : F n x = 0 := notMem_support.mp (fun hs => hx (hFJ n hs))
          simp [hWx, hFx, Set.indicator_of_notMem hx]
      _ = _ := by
        rw [eLpNorm_indicator_const hJ.isClosed.measurableSet.nullMeasurableSet
          (by norm_num) (by norm_num : (6 : ℝ≥0∞) ≠ ⊤), ← ofReal_norm]
        simp [M]
  have hN : Tendsto (fun n => ‖w - F n‖) atTop (𝓝 (0 : ℝ)) := by
    have hConst : Tendsto (fun _ : ℕ => w) atTop (𝓝 w) := tendsto_const_nhds
    simpa only [sub_self, norm_zero] using (hConst.sub hF).norm
  have hC : Tendsto (fun n => ENNReal.ofReal ‖w - F n‖ * M) atTop (𝓝 0) := by
    have hE := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hN
    simpa only [Function.comp_def, ENNReal.ofReal_zero, zero_mul] using ENNReal.Tendsto.mul_const hE (Or.inr hM)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC (fun _ => bot_le) hbound

run_cmd Lean.logInfo "B425_FIXED_COMPACT_SUP_TO_L6"

theorem original_compact_weak_w16_holder_one_third_representative :
    let μ : Measure E4 := volume;
      let WD := fun (i : Fin 4) (u v : E4 → ℝ) =>
        ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x : E4 => v x * φ x) μ ∧
          Integrable (fun x : E4 => u x * fderiv ℝ φ x (basis i)) μ ∧
          (∫ x : E4, v x * φ x ∂μ) = -(∫ x : E4, u x * fderiv ℝ φ x (basis i) ∂μ);
      ∃ C : ℝ, 0 < C ∧
      ∀ (K : Set E4) (u : E4 → ℝ) (g : Fin 4 → E4 → ℝ),
        IsCompact K → MemLp u 6 μ → Function.support u ⊆ K →
        (∀ i, MemLp (g i) 6 μ ∧ Function.support (g i) ⊆ K ∧ WD i u (g i)) →
        ∃ w : E4 → ℝ, Continuous w ∧ w =ᵐ[μ] u ∧ Function.support w ⊆ K ∧
          (∀ x : E4, ‖w x‖ ≤ C * ((eLpNorm u 6 μ).toReal +
            ∑ i : Fin 4, (eLpNorm (g i) 6 μ).toReal)) ∧
          (∀ x y : E4, ‖w x - w y‖ ≤ C *
            (∑ i : Fin 4, (eLpNorm (g i) 6 μ).toReal) * (dist x y) ^ (1 / 3 : ℝ)) := by
  dsimp only
  obtain ⟨C, hC, hMorrey⟩ :=
    FourCoordinateSmoothMorreyHolder.original_smooth_global_holder_one_third_from_w16
  obtain ⟨k, _, hk, hkSupp, hkCmp, hkNonnegEven, hMass, _⟩ :=
    S4FourCoordinateL2Mollifier.exists_actual_four_coordinate_l2_mollification
  have hkBall := hkSupp.le
  have hMol := FourCoordinateRealL6MollifierApproximation.original_compact_four_coordinate_l6_mollifier
    k hk hkBall (fun z => (hkNonnegEven z).1) hMass
  refine ⟨C, hC, ?_⟩
  intro K u g hK hu huK hg
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεle (n : ℕ) : ε n ≤ 1 := by
    dsimp only [ε]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
    simp
  have hScale : Tendsto ε atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.2
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hε⟩
  let U := fun n => scalarMollify k (ε n) u
  let G := fun n i => scalarMollify k (ε n) (g i)
  obtain ⟨huMol, huLimit⟩ := hMol K u hK huK hu
  have hgMol (i : Fin 4) := (hMol K (g i) hK (hg i).2.1 (hg i).1).1
  have hSmooth (n : ℕ) : ContDiff ℝ ∞ (U n) := (huMol (ε n) (hε n)).1
  have hUSix (n : ℕ) : MemLp (U n) 6 μ := (huMol (ε n) (hε n)).2.2.2.1
  have hGSix (n : ℕ) (i : Fin 4) : MemLp (G n i) 6 μ := (hgMol i (ε n) (hε n)).2.2.2.1
  have hUContract (n : ℕ) : E6 (U n) ≤ E6 u :=
    ENNReal.toReal_mono hu.eLpNorm_ne_top (huMol (ε n) (hε n)).2.2.2.2
  have hGContract (n : ℕ) (i : Fin 4) : E6 (G n i) ≤ E6 (g i) :=
    ENNReal.toReal_mono (hg i).1.eLpNorm_ne_top (hgMol i (ε n) (hε n)).2.2.2.2
  have hULim : Tendsto (fun n => eLpNorm (U n - u) 6 μ) atTop (𝓝 0) := huLimit.comp hScale
  have hGLim (i : Fin 4) : Tendsto (fun n => eLpNorm (G n i - g i) 6 μ) atTop (𝓝 0) :=
    (hMol K (g i) hK (hg i).2.1 (hg i).1).2.comp hScale
  have hUReal : Tendsto (fun n => E6 (U n - u)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hULim
  have hGReal (i : Fin 4) : Tendsto (fun n => E6 (G n i - g i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp (hGLim i)
  have hDir (n : ℕ) (i : Fin 4) : (fun x => fderiv ℝ (U n) x (basis i)) = G n i := by
    funext x
    exact real_directional_mollification k hk hkCmp u (g i) i
      (compact_supported_l2 K hK u hu huK)
      (compact_supported_l2 K hK (g i) (hg i).1 (hg i).2.1)
      (hg i).2.2 (ε n) (hε n) (hSmooth n) x
  have hC1 (n : ℕ) : ContDiff ℝ 1 (U n) := (hSmooth n).of_le (by simp)
  have hGradient (n : ℕ) : MemLp (fderiv ℝ (U n)) 6 μ ∧
      (eLpNorm (fderiv ℝ (U n)) 6 μ).toReal ≤ ∑ i : Fin 4, E6 (g i) := by
    obtain ⟨hLp, hNorm⟩ := gradient_l6 (U n) (hC1 n) (fun i => by rw [hDir n i]; exact hGSix n i)
    exact ⟨hLp, hNorm.trans (Finset.sum_le_sum fun i _ => by rw [hDir n i]; exact hGContract n i)⟩
  let Gbound := ∑ i : Fin 4, E6 (g i)
  let B := C * (E6 u + Gbound)
  have hSupN (n : ℕ) (x : E4) : ‖U n x‖ ≤ B := by
    have h := (hMorrey (U n) (hC1 n) (hUSix n) (hGradient n).1).1 x
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (hUContract n) (hGradient n).2) hC.le)
  have hHolderN (n : ℕ) (x y : E4) :
      ‖U n x - U n y‖ ≤ C * Gbound * (dist x y) ^ (1 / 3 : ℝ) := by
    have h := (hMorrey (U n) (hC1 n) (hUSix n) (hGradient n).1).2 x y
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hGradient n).2 hC.le) (Real.rpow_nonneg dist_nonneg _))
  let F := fun n => BoundedContinuousFunction.ofNormedAddCommGroup (U n) (hSmooth n).continuous B (hSupN n)
  let err := fun n => E6 (U n - u) + ∑ i : Fin 4, E6 (G n i - g i)
  have hErrNonneg (n : ℕ) : 0 ≤ err n :=
    add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hErr : Tendsto err atTop (𝓝 0) := by
    have hSum := tendsto_finsetSum Finset.univ (fun i _ => hGReal i)
    simpa only [err, Finset.sum_const_zero, add_zero] using hUReal.add hSum
  have hDist (n m : ℕ) : dist (F n) (F m) ≤ C * (err n + err m) := by
    have hNm : ContDiff ℝ 1 (U n - U m) := (hC1 n).sub (hC1 m)
    have hDiffDir (i : Fin 4) :
        (fun x => fderiv ℝ (U n - U m) x (basis i)) = G n i - G m i := by
      funext x
      have hD := ((((hC1 n).differentiable (by norm_num) x).hasFDerivAt).sub
        (((hC1 m).differentiable (by norm_num) x).hasFDerivAt)).fderiv
      change fderiv ℝ (U n - U m) x = fderiv ℝ (U n) x - fderiv ℝ (U m) x at hD
      rw [hD]
      change (fun x => fderiv ℝ (U n) x (basis i)) x -
        (fun x => fderiv ℝ (U m) x (basis i)) x = (G n i - G m i) x
      exact congrArg₂ (fun a b : ℝ => a - b) (congrFun (hDir n i) x) (congrFun (hDir m i) x)
    have hPart (i : Fin 4) : MemLp (fun x => fderiv ℝ (U n - U m) x (basis i)) 6 μ := by
      rw [hDiffDir i]
      exact (hGSix n i).sub (hGSix m i)
    obtain ⟨hDInt, hDSize⟩ := gradient_l6 (U n - U m) hNm hPart
    have hPartSize (i : Fin 4) : E6 (fun x => fderiv ℝ (U n - U m) x (basis i)) ≤
        E6 (G n i - g i) + E6 (G m i - g i) := by
      rw [hDiffDir i]
      exact e6_triangle_to_same _ _ _ (hGSix n i) (hGSix m i) (hg i).1
    have hGrad : (eLpNorm (fderiv ℝ (U n - U m)) 6 μ).toReal ≤
        (∑ i : Fin 4, E6 (G n i - g i)) + (∑ i : Fin 4, E6 (G m i - g i)) := by
      rw [← Finset.sum_add_distrib]
      exact hDSize.trans (Finset.sum_le_sum fun i _ => hPartSize i)
    have hUSub := e6_triangle_to_same _ _ _ (hUSix n) (hUSix m) hu
    apply (BoundedContinuousFunction.dist_le (mul_nonneg hC.le (add_nonneg (hErrNonneg n) (hErrNonneg m)))).2
    intro x
    change dist (U n x) (U m x) ≤ _
    rw [dist_eq_norm]
    have hBound := (hMorrey (U n - U m) hNm ((hUSix n).sub (hUSix m)) hDInt).1 x
    refine hBound.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    dsimp only [err]
    linarith
  have hCauchy : CauchySeq F := by
    apply Metric.cauchySeq_iff.2
    intro η hη
    let d := η / (2 * C)
    have hd : 0 < d := by dsimp only [d]; positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hErr.eventually (gt_mem_nhds hd))
    refine ⟨N, fun n hn m hm => (hDist n m).trans_lt ?_⟩
    have eqd : C * (d + d) = η := by dsimp only [d]; field_simp [hC.ne'] <;> ring
    rw [← eqd]
    exact mul_lt_mul_of_pos_left (add_lt_add (hN n hn) (hN m hm)) hC
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hPoint (x : E4) : Tendsto (fun n => U n x) atTop (𝓝 (w x)) :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hw).tendsto_at x
  let J := K + Metric.closedBall (0 : E4) 1
  have hJ : IsCompact J := hK.add (isCompact_closedBall _ _)
  have hFJ (n : ℕ) : support (F n : E4 → ℝ) ⊆ J := by
    refine subset_closure.trans ((huMol (ε n) (hε n)).2.2.1.trans ?_)
    exact Set.add_subset_add (Subset.rfl) (Metric.closedBall_subset_closedBall (hεle n))
  have hwJ : support (w : E4 → ℝ) ⊆ J := by
    intro x hx
    by_contra hnot
    have hZero (n : ℕ) : U n x = 0 := notMem_support.mp (fun h => hnot (hFJ n h))
    have hTarget : Tendsto (fun n => U n x) atTop (𝓝 (0 : ℝ)) := by
      have hz : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      simpa only [hZero] using hz
    exact hx (tendsto_nhds_unique (hPoint x) hTarget)
  have hUniformL6 := uniform_supported_l6 J hJ F w hw hFJ hwJ
  have hDifference (n : ℕ) : (fun x : E4 => w x - F n x) = (w : E4 → ℝ) - U n := by
    funext x
    simp only [F, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Pi.sub_apply]
  have hZero : eLpNorm ((w : E4 → ℝ) - u) 6 μ = 0 := by
    apply le_antisymm
    · have hSum : Tendsto (fun n => eLpNorm ((w : E4 → ℝ) - U n) 6 μ + eLpNorm (U n - u) 6 μ)
          atTop (𝓝 (0 : ℝ≥0∞)) := by
        simpa only [zero_add, hDifference] using hUniformL6.add hULim
      apply ge_of_tendsto' hSum
      intro n
      have hEq : (w : E4 → ℝ) - u = ((w : E4 → ℝ) - U n) + (U n - u) := by
        ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [hEq]
      exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 6)
    · exact bot_le
  have hwAE : (w : E4 → ℝ) =ᵐ[μ] u := by
    have hAE := (eLpNorm_eq_zero_iff (by norm_num : (6 : ℝ≥0∞) ≠ 0)).1 hZero
    filter_upwards [hAE] with x hx
    exact sub_eq_zero.mp hx
  have hwK : support (w : E4 → ℝ) ⊆ K := by
    have hNow : (w : E4 → ℝ) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ) := by
      filter_upwards [ae_restrict_of_ae hwAE, ae_restrict_mem hK.isClosed.isOpen_compl.measurableSet] with x hxu hx
      exact hxu.trans (notMem_support.mp (fun h => hx (huK h)))
    have hEq := Measure.eqOn_open_of_ae_eq hNow hK.isClosed.isOpen_compl
      w.continuous.continuousOn continuous_const.continuousOn
    intro x hx
    by_contra hnot
    exact hx (hEq hnot)
  refine ⟨w, w.continuous, hwAE, hwK, ?_, ?_⟩
  · intro x
    exact le_of_tendsto (hPoint x).norm (Eventually.of_forall fun n => hSupN n x)
  · intro x y
    exact le_of_tendsto ((hPoint x).sub (hPoint y)).norm (Eventually.of_forall fun n => hHolderN n x y)

end

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeakL6MorreyRepresentative

run_cmd Lean.logInfo "B425_SOURCE_EOF"
