import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2Mollifier
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateMollifierWeakDerivative
import KnotHolonomy.ProofExecution20261113.FourCoordinateRealL6MollifierApproximation
import KnotHolonomy.ProofExecution20261113.FourCoordinateFlatWeakCoulombGradientL6
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateFlatWeakEquationSecondL6Derivative

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter Function
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators Matrix

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B474:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_46b23686fa1d_B474_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B474" then
    IO.FS.withFile "B474_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev μ : Measure E4 := volume
private abbrev C4 := EuclideanSpace ℂ (Fin 2 × Fin 2)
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

run_cmd recordBoundary "REAL_WEAK_DERIVATIVES_COMMUTE_WITH_ACTUAL_MOLLIFICATION"

private abbrev Directional (w : E4 → ℝ) (l : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ w x (basis l)

private abbrev WeakDerivative (l : Fin 4) (u v : E4 → ℝ) : Prop :=
  ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x => v x * φ x) μ ∧
    Integrable (fun x => u x * Directional φ l x) μ ∧
    (∫ x, v x * φ x ∂μ) = -(∫ x, u x * Directional φ l x ∂μ)

private theorem supported_l1 (K : Set E4) (hK : IsCompact K) (w : E4 → ℝ)
    (hw : MemLp w 6 μ) (hs : support w ⊆ K) : Integrable w μ :=
  memLp_one_iff_integrable.1 (hw.mono_exponent_of_measure_support_ne_top
    (Function.support_subset_iff'.1 hs) hK.measure_lt_top.ne (by norm_num))

private theorem affine_quasiPreserves (x : E4) {ε : ℝ} (hε : 0 < ε) :
    Measure.QuasiMeasurePreserving (fun z : E4 => x - ε • z) μ μ := by
  have hs := Measure.quasiMeasurePreserving_smul μ (r := -ε) (neg_ne_zero.mpr hε.ne')
  simpa only [Function.comp_def, neg_smul, sub_eq_add_neg] using
    (measurePreserving_add_left μ x).quasiMeasurePreserving.comp hs

private theorem averaging_integrable (k : E4 → ℝ) (hk : MemLp k ⊤ μ)
    (w : E4 → ℝ) (hw : Integrable w μ) (ε : ℝ) (hε : 0 < ε) (x : E4) :
    Integrable (fun z : E4 => k z * w (x - ε • z)) μ := by
  have hNeg : μ.IsNegInvariant := ⟨by
    change Measure.map (fun x : E4 => -x) μ = μ
    simpa only [neg_one_smul, abs_inv, abs_neg_one_pow, inv_one, ENNReal.ofReal_one, one_smul]
      using Measure.map_addHaar_smul μ (r := (-1 : ℝ)) (by norm_num)⟩
  have hRef : Integrable (fun y : E4 => w (x - y)) μ :=
    (μ.measurePreserving_sub_left x).integrable_comp_of_integrable hw
  exact (hRef.comp_smul hε.ne').mul_of_top_right hk

private theorem averaging_flat_row (k : E4 → ℝ) (hk : MemLp k ⊤ μ) (ε : ℝ) (hε : 0 < ε)
    (B : Fin 4 → Fin 4 → ℝ) (J : Fin 4 → Fin 4 → E4 → ℝ) (f : E4 → ℝ)
    (hJ : ∀ j i, Integrable (J j i) μ)
    (hRow : (fun x => ∑ j : Fin 4, ∑ i : Fin 4, B j i * J j i x) =ᵐ[μ] f)
    (x : E4) :
    (∑ j : Fin 4, ∑ i : Fin 4, B j i * scalarMollify k ε (J j i) x) =
      scalarMollify k ε f x := by
  let q (j i : Fin 4) (z : E4) := B j i * (k z * J j i (x - ε • z))
  have hInt (j i : Fin 4) : Integrable (q j i) μ :=
    (averaging_integrable k hk (J j i) (hJ j i) ε hε x).const_mul (B j i)
  have hIntRows (j : Fin 4) : Integrable (fun z => ∑ i : Fin 4, q j i z) μ :=
    integrable_finsetSum _ (fun i _ => hInt j i)
  calc
    _ = ∑ j : Fin 4, ∑ i : Fin 4, ∫ z : E4, q j i z ∂μ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_const_mul (B j i) (fun z : E4 => k z * J j i (x - ε • z))).symm
    _ = ∫ z : E4, ∑ j : Fin 4, ∑ i : Fin 4, q j i z ∂μ := by
      rw [integral_finsetSum Finset.univ (fun j _ => hIntRows j)]
      apply Finset.sum_congr rfl
      intro j _
      exact (integral_finsetSum Finset.univ (fun i _ => hInt j i)).symm
    _ = scalarMollify k ε f x := by
      apply integral_congr_ae
      filter_upwards [(affine_quasiPreserves x hε).ae hRow] with z hz
      change (∑ j : Fin 4, ∑ i : Fin 4, q j i z) = k z * f (x - ε • z)
      rw [← hz]
      simp only [q, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring

private theorem directional_smooth {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 4) :
    ContDiff ℝ ∞ (Directional f j) :=
  (hf.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem mixed_directional {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (j k : Fin 4) (x : E4) :
    Directional (Directional f k) j x = Directional (Directional f j) k x := by
  have hdiff : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hRead (a b : Fin 4) :
      Directional (Directional f a) b x = fderiv ℝ (fderiv ℝ f) x (basis b) (basis a) := by
    let eval : (E4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basis a)
    have hChain := (eval.hasFDerivAt.comp x (hdiff x).hasFDerivAt).fderiv
    exact congrArg (fun L : E4 →L[ℝ] ℝ => L (basis b)) hChain
  rw [hRead k j, hRead j k]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (basis j) (basis k)

private theorem differentiate_flat_row (B : Fin 4 → Fin 4 → ℝ)
    (w : Fin 4 → Fin 4 → E4 → ℝ) (hW : ∀ j i, ContDiff ℝ ∞ (w j i))
    (f : E4 → ℝ) (hRow : ∀ x, (∑ j : Fin 4, ∑ i : Fin 4, B j i * w j i x) = f x)
    (l : Fin 4) (x : E4) :
    (∑ j : Fin 4, ∑ i : Fin 4, B j i * Directional (w j i) l x) = Directional f l x := by
  have hDeriv : HasFDerivAt
    (fun y => ∑ j : Fin 4, ∑ i : Fin 4, B j i * w j i y)
    (∑ j : Fin 4, ∑ i : Fin 4, B j i • fderiv ℝ (w j i) x) x :=
    HasFDerivAt.fun_sum fun j _ => HasFDerivAt.fun_sum fun i _ =>
      (((hW j i).differentiable (by simp)) x).hasFDerivAt.const_mul (B j i)
  rw [funext hRow] at hDeriv
  simpa only [sum_apply, smul_apply, smul_eq_mul] using
    (congrArg (fun L : E4 →L[ℝ] ℝ => L (basis l)) hDeriv.fderiv).symm

run_cmd recordBoundary "EXACT_AFFINE_HAAR_MOLLIFIED_ROWS_AND_MIXED_CLASSICAL_DERIVATIVES"

private abbrev DualExp : ENNReal := ENNReal.ofReal (6 / 5)

local instance b474OneLeSix : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩

local instance b474OneLeDual : Fact (1 ≤ DualExp) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩

local instance b474SixDual : ENNReal.HolderConjugate 6 DualExp := by
  apply ENNReal.holderConjugate_iff.2
  have h : Real.HolderConjugate 6 (6 / 5) := Real.holderConjugate_iff.2 (by norm_num)
  simpa only [DualExp, ENNReal.ofReal_ofNat] using h.inv_add_inv_ennreal

private abbrev L6 := Lp ℝ 6 μ

private def testedIntegral (φ : E4 → ℝ) (hφ : MemLp φ DualExp μ) : L6 →L[ℝ] ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 6 DualExp).flip (hφ.toLp φ)

private theorem testedIntegral_apply {φ : E4 → ℝ} (hφ : MemLp φ DualExp μ)
    {u : E4 → ℝ} (hu : MemLp u 6 μ) :
    testedIntegral φ hφ (hu.toLp u) = ∫ x : E4, u x * φ x ∂μ := by
  rw [testedIntegral, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hφ.coeFn_toLp] with x hx hy
  change hu.toLp u x = u x at hx
  change hφ.toLp φ x = φ x at hy
  rw [ContinuousLinearMap.mul_apply', hx, hy]

private theorem testedIntegrable {φ u : E4 → ℝ} (hφ : MemLp φ DualExp μ) (hu : MemLp u 6 μ) :
    Integrable (fun x : E4 => u x * φ x) μ :=
  memLp_one_iff_integrable.1 (hu.fun_mul hφ)

private theorem toLp_tendsto_of_norm_limit (F : ℕ → E4 → ℝ) (f : E4 → ℝ)
    (hF : ∀ n, MemLp (F n) 6 μ) (hf : MemLp f 6 μ)
    (hLimit : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 6 μ) atTop (𝓝 0)) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)) := by
  apply tendsto_iff_edist_tendsto_0.2
  have hDist (n : ℕ) :
      edist ((hF n).toLp (F n)) (hf.toLp f) = eLpNorm (fun x => F n x - f x) 6 μ := by
    calc
      _ = eLpNorm (F n - f) 6 μ := Lp.edist_toLp_toLp _ _ (hF n) hf
      _ = _ := by congr 1
  change Tendsto (fun n => edist ((hF n).toLp (F n)) (hf.toLp f)) atTop (𝓝 0)
  simpa only [hDist] using hLimit

private theorem smooth_weakDerivative {f : E4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (j : Fin 4) : WeakDerivative j f (Directional f j) := by
  intro φ hφ hφC
  have hLeft : Integrable (fun x => Directional f j x * φ x) μ :=
    ((directional_smooth hf j).continuous.mul hφ.continuous).integrable_of_hasCompactSupport
      hφC.mul_left
  have hRight : Integrable (fun x => f x * Directional φ j x) μ :=
    (hf.continuous.mul (directional_smooth hφ j).continuous).integrable_of_hasCompactSupport
      (hφC.fderiv_apply ℝ (basis j)).mul_left
  have hOther : Integrable (fun x => f x * φ x) μ :=
    (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφC.mul_left
  have hParts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
      (f := f) (g := φ) (v := basis j) hLeft hRight hOther
      (fun x _ => hf.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)
  refine ⟨hLeft, hRight, ?_⟩
  simpa only [neg_neg] using (congrArg (fun t : ℝ => -t) hParts.symm)

private theorem weakDerivative_of_strong_limits (j : Fin 4)
    (U V : ℕ → E4 → ℝ) (u v : E4 → ℝ)
    (hU : ∀ n, MemLp (U n) 6 μ) (hV : ∀ n, MemLp (V n) 6 μ)
    (hu : MemLp u 6 μ) (hv : MemLp v 6 μ)
    (hULim : Tendsto (fun n => (hU n).toLp (U n)) atTop (𝓝 (hu.toLp u)))
    (hVLim : Tendsto (fun n => (hV n).toLp (V n)) atTop (𝓝 (hv.toLp v)))
    (hWeak : ∀ n, WeakDerivative j (U n) (V n)) : WeakDerivative j u v := by
  intro φ hφ hφC
  let ψ := Directional φ j
  have hφLp : MemLp φ DualExp μ := hφ.continuous.memLp_of_hasCompactSupport hφC
  have hψLp : MemLp ψ DualExp μ :=
    (directional_smooth hφ j).continuous.memLp_of_hasCompactSupport (hφC.fderiv_apply ℝ (basis j))
  have hLeft : Tendsto (fun n => ∫ x, V n x * φ x ∂μ) atTop (𝓝 (∫ x, v x * φ x ∂μ)) := by
    simpa only [Function.comp_def, testedIntegral_apply] using
      ((testedIntegral φ hφLp).continuous.tendsto (hv.toLp v)).comp hVLim
  have hRight : Tendsto (fun n => ∫ x, U n x * ψ x ∂μ) atTop (𝓝 (∫ x, u x * ψ x ∂μ)) := by
    simpa only [Function.comp_def, testedIntegral_apply] using
      ((testedIntegral ψ hψLp).continuous.tendsto (hu.toLp u)).comp hULim
  have hEq : (fun n => ∫ x, V n x * φ x ∂μ) = fun n => -(∫ x, U n x * ψ x ∂μ) :=
    funext fun n => (hWeak n φ hφ hφC).2.2
  rw [hEq] at hLeft
  exact ⟨testedIntegrable hφLp hv, testedIntegrable hψLp hu, tendsto_nhds_unique hLeft hRight.neg⟩

private theorem weakDerivative_congr_output {j : Fin 4} {u v w : E4 → ℝ}
    (h : WeakDerivative j u v) (he : v =ᵐ[μ] w) : WeakDerivative j u w := by
  intro φ hφ hφC
  obtain ⟨hI, hJ, hEq⟩ := h φ hφ hφC
  have hProd : (fun x => v x * φ x) =ᵐ[μ] fun x => w x * φ x := by
    filter_upwards [he] with x hx
    rw [hx]
  exact ⟨hI.congr hProd, hJ, (integral_congr_ae hProd).symm.trans hEq⟩

private theorem compact_weakDerivative_indicator {K : Set E4} (hK : IsCompact K)
    {j : Fin 4} {u v : E4 → ℝ} (hSupp : support u ⊆ K)
    (hv : MemLp v 6 μ) (h : WeakDerivative j u v) :
    K.indicator v =ᵐ[μ] v := by
  have hZero : ∀ᵐ x ∂μ, x ∈ Kᶜ → v x = 0 := by
    apply hK.isClosed.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hv.locallyIntegrable (by norm_num)).locallyIntegrableOn Kᶜ)
    intro φ hφ hφC hφK
    have hDS : tsupport (Directional φ j) ⊆ Kᶜ :=
      (tsupport_fderiv_apply_subset ℝ (basis j)).trans hφK
    have hProd (x : E4) : u x * Directional φ j x = 0 := by
      by_cases hx : x ∈ K
      · have hD : Directional φ j x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hmem => hDS hmem hx)
        rw [hD, mul_zero]
      · rw [Function.support_subset_iff'.1 hSupp x hx, zero_mul]
    have hEq := (h φ hφ hφC).2.2
    simp only [hProd, integral_zero, neg_zero] at hEq
    simpa only [smul_eq_mul, mul_comm] using hEq
  filter_upwards [hZero] with x hzero
  by_cases hx : x ∈ K
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx, hzero hx]

run_cmd recordBoundary "LP_PAIRING_LIMITS_AND_LITERAL_COMPACT_REPRESENTATIVE_SUPPORT_READY"

theorem original_flat_coulomb_same_second_weak_l6_derivatives :
  let μ : Measure E4 := volume;
  let S := fun (ξ : Fin 4 → ℝ) =>
    (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
       -ξ 1,  ξ 0, -ξ 3,  ξ 2;
       -ξ 2,  ξ 3,  ξ 0, -ξ 1;
       -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
  let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
  let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
  let WD := fun (j : Fin 4) (u v : E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x : E4 => v x * φ x) μ ∧
      Integrable (fun x : E4 => u x * D φ j x) μ ∧
      (∫ x : E4, v x * φ x ∂μ) = -(∫ x : E4, u x * D φ j x ∂μ);
  ∀ (K : Set E4), IsCompact K →
    ∀ (k : Fin 4) (u : Fin 4 → E4 → ℝ) (J : Fin 4 → Fin 4 → E4 → ℝ)
      (f fD : Fin 4 → E4 → ℝ),
      (∀ i, MemLp (u i) 6 μ ∧ Function.support (u i) ⊆ K) →
      (∀ j i, MemLp (J j i) 6 μ ∧ Function.support (J j i) ⊆ K ∧ WD j (u i) (J j i)) →
      (∀ a, MemLp (f a) 6 μ ∧ MemLp (fD a) 6 μ ∧ Function.support (f a) ⊆ K ∧
        Function.support (fD a) ⊆ K ∧ WD k (f a) (fD a)) →
      (∀ a, (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * J j i x) =ᵐ[μ] f a) →
      ∃ T : Fin 4 → Fin 4 → E4 → ℝ,
        ∀ j i, MemLp (T j i) 6 μ ∧ Function.support (T j i) ⊆ K ∧
          WD j (J k i) (T j i) ∧ WD k (J j i) (T j i) := by
  intro μ S A D WD K hK k u J f fD hu hJ hF hEq
  obtain ⟨kernel, _, hkSmooth, hkBall, hkCompact, hkNonneg, hkMass, _⟩ :=
    S4FourCoordinateL2Mollifier.exists_actual_four_coordinate_l2_mollification
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hScale : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hε⟩
  let M (w : E4 → ℝ) (n : ℕ) : E4 → ℝ := scalarMollify kernel (ε n) w
  have hApprox (w : E4 → ℝ) (hw : MemLp w 6 μ) (hSupport : support w ⊆ K) :
      (∀ n, ContDiff ℝ ∞ (M w n) ∧ HasCompactSupport (M w n) ∧ MemLp (M w n) 6 μ) ∧
      Tendsto (fun n => eLpNorm (fun x => M w n x - w x) 6 μ) atTop (𝓝 0) := by
    obtain ⟨hNow, hNear⟩ :=
      FourCoordinateRealL6MollifierApproximation.original_compact_four_coordinate_l6_mollifier
        kernel hkSmooth hkBall.le (fun x => (hkNonneg x).1) hkMass K w hK hSupport hw
    refine ⟨fun n => ?_, ?_⟩
    · have hn := hNow (ε n) (hε n)
      exact ⟨hn.1, hn.2.1, hn.2.2.2.1⟩
    · simpa only [Function.comp_def] using hNear.comp hScale
  have hMu (i : Fin 4) := hApprox (u i) (hu i).1 (hu i).2
  have hMJ (j i : Fin 4) := hApprox (J j i) (hJ j i).1 (hJ j i).2.1
  have hMf (a : Fin 4) := hApprox (f a) (hF a).1 (hF a).2.2.1
  have hMfD (a : Fin 4) := hApprox (fD a) (hF a).2.1 (hF a).2.2.2.1
  have hDU (n : ℕ) (j i : Fin 4) (x : E4) :
      Directional (M (u i) n) j x = M (J j i) n x :=
    real_directional_mollification kernel hkSmooth hkCompact (u i) (J j i) j
      (compact_supported_l2 K hK (u i) (hu i).1 (hu i).2)
      (compact_supported_l2 K hK (J j i) (hJ j i).1 (hJ j i).2.1)
      (hJ j i).2.2 (ε n) (hε n) ((hMu i).1 n).1 x
  have hDf (n : ℕ) (a : Fin 4) (x : E4) :
      Directional (M (f a) n) k x = M (fD a) n x :=
    real_directional_mollification kernel hkSmooth hkCompact (f a) (fD a) k
      (compact_supported_l2 K hK (f a) (hF a).1 (hF a).2.2.1)
      (compact_supported_l2 K hK (fD a) (hF a).2.1 (hF a).2.2.2.1)
      (hF a).2.2.2.2 (ε n) (hε n) ((hMf a).1 n).1 x
  let TN (n : ℕ) (j i : Fin 4) : E4 → ℝ := Directional (M (J k i) n) j
  have hMixed (n : ℕ) (j i : Fin 4) (x : E4) :
      TN n j i x = Directional (M (J j i) n) k x := by
    change Directional (M (J k i) n) j x = Directional (M (J j i) n) k x
    rw [← funext (hDU n k i), ← funext (hDU n j i)]
    exact mixed_directional ((hMu i).1 n).1 j k x
  have hKernelTop : MemLp kernel ⊤ μ := hkSmooth.continuous.memLp_of_hasCompactSupport hkCompact
  have hJ1 (j i : Fin 4) : Integrable (J j i) μ :=
    supported_l1 K hK (J j i) (hJ j i).1 (hJ j i).2.1
  have hMollified (n : ℕ) (a : Fin 4) (x : E4) :
      (∑ j : Fin 4, ∑ i : Fin 4, A j a i * M (J j i) n x) = M (f a) n x :=
    averaging_flat_row kernel hKernelTop (ε n) (hε n) (fun j i => A j a i) J (f a) hJ1 (hEq a) x
  have hForce (n : ℕ) (a : Fin 4) (x : E4) :
      (∑ j : Fin 4, ∑ i : Fin 4, A j a i * TN n j i x) = M (fD a) n x := by
    calc
      _ = ∑ j : Fin 4, ∑ i : Fin 4, A j a i * Directional (M (J j i) n) k x := by
        simp only [hMixed]
      _ = Directional (M (f a) n) k x :=
        differentiate_flat_row (fun j i => A j a i) (fun j i => M (J j i) n)
          (fun j i => ((hMJ j i).1 n).1) (M (f a) n) (hMollified n a) k x
      _ = _ := hDf n a x
  have hSecondLp (p : ENNReal) (n : ℕ) (j i : Fin 4) : MemLp (TN n j i) p μ :=
    (directional_smooth ((hMJ k i).1 n).1 j).continuous.memLp_of_hasCompactSupport
      (((hMJ k i).1 n).2.1.fderiv_apply ℝ (basis j))
  obtain ⟨G6, _, _, _, hSolve⟩ :=
    FourCoordinateFlatWeakCoulombGradientL6.original_flat_coulomb_actual_weak_gradient_by_l6_inverse
  let f6N (n : ℕ) (a : Fin 4) : L6 := (((hMfD a).1 n).2.2).toLp (M (fD a) n)
  let f6 (a : Fin 4) : L6 := (hF a).2.1.toLp (fD a)
  have hSecondAE (n : ℕ) (j i : Fin 4) :
      (fun x : E4 => G6 (f6N n) j i x) =ᵐ[μ] TN n j i := by
    have hSolveN := hSolve (fun i => M (J k i) n) (TN n) (fun a => M (fD a) n)
      (fun i => ((hMJ k i).1 n).1.continuous.memLp_of_hasCompactSupport ((hMJ k i).1 n).2.1)
      (fun j i => ⟨hSecondLp 2 n j i, smooth_weakDerivative ((hMJ k i).1 n).1 j⟩)
      (fun a => ((hMfD a).1 n).1.continuous.memLp_of_hasCompactSupport ((hMfD a).1 n).2.1)
      (fun a => ((hMfD a).1 n).2.2)
      (fun a => Eventually.of_forall (hForce n a))
    exact hSolveN.1 j i
  have hForcingConv : Tendsto f6N atTop (𝓝 f6) := by
    apply tendsto_pi_nhds.2
    intro a
    exact toLp_tendsto_of_norm_limit (M (fD a)) (fD a) (fun n => ((hMfD a).1 n).2.2)
      (hF a).2.1 (hMfD a).2
  have hImageConv : Tendsto (fun n => G6 (f6N n)) atTop (𝓝 (G6 f6)) :=
    (G6.continuous.tendsto f6).comp hForcingConv
  let raw (j i : Fin 4) : E4 → ℝ := fun x => G6 f6 j i x
  have hRawLp (j i : Fin 4) : MemLp (raw j i) 6 μ := Lp.memLp (G6 f6 j i)
  have hSecondConv (j i : Fin 4) :
      Tendsto (fun n => (hSecondLp 6 n j i).toLp (TN n j i)) atTop
        (𝓝 ((hRawLp j i).toLp (raw j i))) := by
    have hFrom (n : ℕ) : (hSecondLp 6 n j i).toLp (TN n j i) = G6 (f6N n) j i :=
      Lp.ext ((hSecondLp 6 n j i).coeFn_toLp.trans (hSecondAE n j i).symm)
    have hTo : (hRawLp j i).toLp (raw j i) = G6 f6 j i := Lp.ext (hRawLp j i).coeFn_toLp
    rw [funext hFrom, hTo]
    exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hImageConv j)) i
  have hFirstConv (j i : Fin 4) :
      Tendsto (fun n => (((hMJ j i).1 n).2.2).toLp (M (J j i) n)) atTop
        (𝓝 ((hJ j i).1.toLp (J j i))) :=
    toLp_tendsto_of_norm_limit (M (J j i)) (J j i) (fun n => ((hMJ j i).1 n).2.2)
      (hJ j i).1 (hMJ j i).2
  refine ⟨fun j i => K.indicator (raw j i), ?_⟩
  intro j i
  have hLeft : WeakDerivative j (J k i) (raw j i) :=
    weakDerivative_of_strong_limits j (M (J k i)) (fun n => TN n j i) (J k i) (raw j i)
      (fun n => ((hMJ k i).1 n).2.2) (fun n => hSecondLp 6 n j i)
      (hJ k i).1 (hRawLp j i) (hFirstConv k i) (hSecondConv j i)
      (fun n => smooth_weakDerivative ((hMJ k i).1 n).1 j)
  have hRight : WeakDerivative k (J j i) (raw j i) := by
    apply weakDerivative_of_strong_limits k (M (J j i)) (fun n => TN n j i) (J j i) (raw j i)
      (fun n => ((hMJ j i).1 n).2.2) (fun n => hSecondLp 6 n j i)
      (hJ j i).1 (hRawLp j i) (hFirstConv j i) (hSecondConv j i)
    intro n
    rw [funext (hMixed n j i)]
    exact smooth_weakDerivative ((hMJ j i).1 n).1 k
  have hIndicator := compact_weakDerivative_indicator hK (hJ k i).2.1 (hRawLp j i) hLeft
  exact ⟨(memLp_congr_ae hIndicator).2 (hRawLp j i),
    Function.support_subset_iff'.2 (fun x hx => Set.indicator_of_notMem hx _),
    weakDerivative_congr_output hLeft hIndicator.symm, weakDerivative_congr_output hRight hIndicator.symm⟩

run_cmd recordBoundary "ACTUAL_SAME_MIXED_SECOND_WEAK_DERIVATIVE_IN_L6_WITH_LITERAL_SUPPORT_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateFlatWeakEquationSecondL6Derivative
