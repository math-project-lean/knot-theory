import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2Mollifier
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateMollifierWeakDerivative
import KnotHolonomy.ProofExecution20261113.FourCoordinateRealL6MollifierApproximation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeakL6ProductRule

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

set_option autoImplicit false
set_option maxHeartbeats 1400000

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

run_cmd Lean.logInfo "B457_SAME_SCALAR_MOLLIFIER_AND_WEAK_DERIVATIVE"

private abbrev q : ℝ≥0∞ := (3 : ℝ≥0∞) / 2
private abbrev normLp (p : ℝ≥0∞) (f : E4 → ℝ) : ℝ := (eLpNorm f p μ).toReal

private theorem holder_six : ENNReal.HolderTriple (6 : ℝ≥0∞) 6 3 := by
  apply (ENNReal.holderTriple_iff 6 6 3).2
  have h : (6 : ℝ≥0)⁻¹ + (6 : ℝ≥0)⁻¹ = (3 : ℝ≥0)⁻¹ := by
    apply Subtype.ext
    change (6 : ℝ)⁻¹ + 6⁻¹ = (3 : ℝ)⁻¹
    norm_num
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (show (6 : ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (3 : ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_ofNat] using
    congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h

private theorem holder_three : ENNReal.HolderConjugate (3 : ℝ≥0∞) q := by
  apply ENNReal.holderConjugate_iff.2
  have h : (3 : ℝ≥0)⁻¹ + (3 / 2 : ℝ≥0)⁻¹ = 1 := by
    apply Subtype.ext
    change (3 : ℝ)⁻¹ + (3 / 2 : ℝ)⁻¹ = 1
    norm_num
  simpa only [q, ENNReal.coe_add, ENNReal.coe_inv (show (3 : ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (3 / 2 : ℝ≥0) ≠ 0 by positivity),
    ENNReal.coe_div (show (2 : ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_ofNat, ENNReal.coe_one] using
    congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h

private theorem normLp_mul_le {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {f g : E4 → ℝ} (hf : MemLp f p μ) (hg : MemLp g q μ) :
    normLp r (f * g) ≤ normLp p f * normLp q g := by
  have hContinuous : Continuous (Function.uncurry (fun a b : ℝ => a * b)) :=
    continuous_fst.mul continuous_snd
  have hPoint : ∀ᵐ x ∂μ, ‖f x * g x‖ ≤ (1 : ℝ) * ‖f x‖ * ‖g x‖ :=
    Eventually.of_forall (fun x => by rw [norm_mul, one_mul])
  have hBound : eLpNorm (f * g) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
    change eLpNorm (fun x => f x * g x) r μ ≤ _
    simpa only [ENNReal.coe_one, one_mul] using
      eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := p) (q := q) (r := r)
        (fun a b : ℝ => a * b) 1 hContinuous hf.aestronglyMeasurable hg.aestronglyMeasurable hPoint
  simpa only [normLp, ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hBound

private theorem normLp_add_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : E4 → ℝ} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    normLp p (f + g) ≤ normLp p f + normLp p g := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (f := f) (g := g) (μ := μ) hp)
  simpa only [normLp, ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] using h

private theorem normLp_tendsto_zero {p : ℝ≥0∞} {f : ℕ → E4 → ℝ}
    (h : Tendsto (fun n => eLpNorm (f n) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => normLp p (f n)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp h

private theorem products_converge_in_l3 {F G : ℕ → E4 → ℝ} {f g : E4 → ℝ}
    (hF : ∀ n, MemLp (F n) 6 μ) (hG : ∀ n, MemLp (G n) 6 μ) (hf : MemLp f 6 μ) (hg : MemLp g 6 μ)
    (hGbound : ∀ n, normLp 6 (G n) ≤ normLp 6 g)
    (hFlimit : Tendsto (fun n => normLp 6 (F n - f)) atTop (𝓝 0))
    (hGlimit : Tendsto (fun n => normLp 6 (G n - g)) atTop (𝓝 0)) :
    Tendsto (fun n => normLp 3 (F n * G n - f * g)) atTop (𝓝 0) := by
  have hHolder : ENNReal.HolderTriple (6 : ℝ≥0∞) 6 3 := holder_six
  have hBound (n : ℕ) : normLp 3 (F n * G n - f * g) ≤
      normLp 6 (F n - f) * normLp 6 g + normLp 6 f * normLp 6 (G n - g) := by
    have hSplit : F n * G n - f * g = (F n - f) * G n + f * (G n - g) := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      ring
    rw [hSplit]
    calc
      _ ≤ normLp 3 ((F n - f) * G n) + normLp 3 (f * (G n - g)) :=
        normLp_add_le (by norm_num) (((hF n).sub hf).mul (hG n)) (hf.mul ((hG n).sub hg))
      _ ≤ normLp 6 (F n - f) * normLp 6 (G n) + normLp 6 f * normLp 6 (G n - g) :=
        add_le_add (normLp_mul_le ((hF n).sub hf) (hG n)) (normLp_mul_le hf ((hG n).sub hg))
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (hGbound n)
          (show 0 ≤ normLp 6 (F n - f) from ENNReal.toReal_nonneg)) le_rfl
  have hRight : Tendsto
      (fun n => normLp 6 (F n - f) * normLp 6 g + normLp 6 f * normLp 6 (G n - g)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, add_zero] using
      (hFlimit.mul_const (normLp 6 g)).add (hGlimit.const_mul (normLp 6 f))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRight
    (fun _ => ENNReal.toReal_nonneg) hBound

private theorem integrable_test {a φ : E4 → ℝ} (ha : MemLp a 3 μ) (hφ : MemLp φ q μ) :
    Integrable (fun x => a x * φ x) μ ∧
    ‖∫ x, a x * φ x ∂μ‖ ≤ normLp 3 a * normLp q φ := by
  have hHolder : ENNReal.HolderConjugate (3 : ℝ≥0∞) q := holder_three
  have hProd : MemLp (a * φ) 1 μ := ha.mul hφ
  refine ⟨memLp_one_iff_integrable.1 hProd, ?_⟩
  calc
    _ ≤ ∫ x, ‖a x * φ x‖ ∂μ := norm_integral_le_integral_norm _
    _ = normLp 1 (a * φ) := by
      change (∫ x, ‖(a * φ) x‖ ∂μ) = (eLpNorm (a * φ) 1 μ).toReal
      rw [eLpNorm_one_eq_lintegral_enorm hProd.aestronglyMeasurable,
        integral_norm_eq_lintegral_enorm hProd.aestronglyMeasurable]
    _ ≤ _ := normLp_mul_le ha hφ

private theorem tested_integrals_converge {A : ℕ → E4 → ℝ} {a φ : E4 → ℝ}
    (hA : ∀ n, MemLp (A n) 3 μ) (ha : MemLp a 3 μ) (hφ : MemLp φ q μ)
    (hLimit : Tendsto (fun n => normLp 3 (A n - a)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, A n x * φ x ∂μ) atTop (𝓝 (∫ x, a x * φ x ∂μ)) := by
  apply tendsto_iff_dist_tendsto_zero.2
  have hBound (n : ℕ) :
      dist (∫ x, A n x * φ x ∂μ) (∫ x, a x * φ x ∂μ) ≤ normLp 3 (A n - a) * normLp q φ := by
    rw [dist_eq_norm, ← integral_sub (integrable_test (hA n) hφ).1 (integrable_test ha hφ).1]
    have hEq : (fun x => A n x * φ x - a x * φ x) = fun x => (A n - a) x * φ x := by
      funext x
      simp only [Pi.sub_apply, sub_mul]
    rw [hEq]
    exact (integrable_test ((hA n).sub ha) hφ).2
  have hRight : Tendsto (fun n => normLp 3 (A n - a) * normLp q φ) atTop (𝓝 0) := by
    simpa only [zero_mul] using hLimit.mul_const (normLp q φ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRight
    (fun _ => dist_nonneg) hBound

run_cmd Lean.logInfo "B457_HOLDER_PRODUCT_AND_TEST_LIMITS"

theorem original_compact_bounded_weak_l6_scalar_product_rule :
    let μ : Measure E4 := volume;
      let WD := fun (i : Fin 4) (u v : E4 → ℝ) =>
        ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x : E4 => v x * φ x) μ ∧
          Integrable (fun x : E4 => u x * fderiv ℝ φ x (basis i)) μ ∧
          (∫ x : E4, v x * φ x ∂μ) = -(∫ x : E4, u x * fderiv ℝ φ x (basis i) ∂μ);
      ∀ (K : Set E4), IsCompact K →
      ∀ (i : Fin 4) (f g fD gD : E4 → ℝ),
        MemLp f 6 μ → MemLp g 6 μ → MemLp fD 6 μ → MemLp gD 6 μ →
        MemLp f ⊤ μ → MemLp g ⊤ μ →
        Function.support f ⊆ K → Function.support g ⊆ K →
        Function.support fD ⊆ K → Function.support gD ⊆ K →
        WD i f fD → WD i g gD →
        let product := fun x : E4 => f x * g x;
        let derivative := fun x : E4 => fD x * g x + f x * gD x;
        MemLp product 6 μ ∧ MemLp derivative 6 μ ∧
        Function.support product ⊆ K ∧ Function.support derivative ⊆ K ∧
        WD i product derivative := by
  dsimp only
  intro K hK i f g fD gD hf hg hfD hgD hfTop hgTop hfK hgK hfDK hgDK hWeakF hWeakG
  have hProduct6 : MemLp (f * g) 6 μ := hf.mul hgTop
  have hDLeft6 : MemLp (fD * g) 6 μ := hfD.mul hgTop
  have hDRight6 : MemLp (f * gD) 6 μ := hfTop.mul hgD
  have hZero (a : E4 → ℝ) (ha : Function.support a ⊆ K) {x : E4} (hx : x ∉ K) : a x = 0 :=
    notMem_support.mp fun h => hx (ha h)
  refine ⟨hProduct6, hDLeft6.add hDRight6, ?_, ?_, ?_⟩
  · intro x hx
    by_contra hout
    exact (mem_support.1 hx) (by simp only [hZero f hfK hout, zero_mul])
  · intro x hx
    by_contra hout
    exact (mem_support.1 hx) (by simp only [hZero f hfK hout, hZero fD hfDK hout, zero_mul, add_zero])
  intro φ hφ hφCompact
  let ψ := fun x => fderiv ℝ φ x (basis i)
  have hφq : MemLp φ q μ := hφ.continuous.memLp_of_hasCompactSupport hφCompact
  have hψCont : Continuous ψ :=
    (hφ.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  have hψq : MemLp ψ q μ := hψCont.memLp_of_hasCompactSupport (hφCompact.fderiv_apply ℝ (basis i))
  have hHolder : ENNReal.HolderTriple (6 : ℝ≥0∞) 6 3 := holder_six
  have hProduct3 : MemLp (f * g) 3 μ := hf.mul hg
  have hDLeft3 : MemLp (fD * g) 3 μ := hfD.mul hg
  have hDRight3 : MemLp (f * gD) 3 μ := hf.mul hgD
  refine ⟨(integrable_test (hDLeft3.add hDRight3) hφq).1, (integrable_test hProduct3 hψq).1, ?_⟩

  obtain ⟨k, _, hk, hkSupp, hkCompact, hkNonnegEven, hMass, _⟩ :=
    S4FourCoordinateL2Mollifier.exists_actual_four_coordinate_l2_mollification
  have hMollifier := FourCoordinateRealL6MollifierApproximation.original_compact_four_coordinate_l6_mollifier
    k hk hkSupp.le (fun z => (hkNonnegEven z).1) hMass
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hScale : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hε⟩
  let S := fun (a : E4 → ℝ) (n : ℕ) => scalarMollify k (ε n) a
  have hSeq (a : E4 → ℝ) (ha : MemLp a 6 μ) (haK : Function.support a ⊆ K) :
      (∀ n, ContDiff ℝ ∞ (S a n) ∧ MemLp (S a n) 6 μ ∧ normLp 6 (S a n) ≤ normLp 6 a) ∧
        Tendsto (fun n => normLp 6 (S a n - a)) atTop (𝓝 0) := by
    obtain ⟨hAt, hLim⟩ := hMollifier K a hK haK ha
    refine ⟨fun n => ?_, normLp_tendsto_zero (hLim.comp hScale)⟩
    have hn := hAt (ε n) (hε n)
    exact ⟨hn.1, hn.2.2.2.1, ENNReal.toReal_mono ha.eLpNorm_ne_top hn.2.2.2.2⟩
  obtain ⟨hF, hFLim⟩ := hSeq f hf hfK
  obtain ⟨hG, hGLim⟩ := hSeq g hg hgK
  obtain ⟨hFD, hFDLim⟩ := hSeq fD hfD hfDK
  obtain ⟨hGD, hGDLim⟩ := hSeq gD hgD hgDK
  have hDirF (n : ℕ) (x : E4) : fderiv ℝ (S f n) x (basis i) = S fD n x :=
    real_directional_mollification k hk hkCompact f fD i
      (compact_supported_l2 K hK f hf hfK) (compact_supported_l2 K hK fD hfD hfDK)
      hWeakF (ε n) (hε n) (hF n).1 x
  have hDirG (n : ℕ) (x : E4) : fderiv ℝ (S g n) x (basis i) = S gD n x :=
    real_directional_mollification k hk hkCompact g gD i
      (compact_supported_l2 K hK g hg hgK) (compact_supported_l2 K hK gD hgD hgDK)
      hWeakG (ε n) (hε n) (hG n).1 x

  let P := fun n => S f n * S g n
  let L := fun n => S fD n * S g n
  let R := fun n => S f n * S gD n
  have hP (n : ℕ) : MemLp (P n) 3 μ := (hF n).2.1.mul (hG n).2.1
  have hL (n : ℕ) : MemLp (L n) 3 μ := (hFD n).2.1.mul (hG n).2.1
  have hR (n : ℕ) : MemLp (R n) 3 μ := (hF n).2.1.mul (hGD n).2.1
  have hPLim : Tendsto (fun n => normLp 3 (P n - f * g)) atTop (𝓝 0) :=
    products_converge_in_l3 (fun n => (hF n).2.1) (fun n => (hG n).2.1) hf hg
      (fun n => (hG n).2.2) hFLim hGLim
  have hLLim : Tendsto (fun n => normLp 3 (L n - fD * g)) atTop (𝓝 0) :=
    products_converge_in_l3 (fun n => (hFD n).2.1) (fun n => (hG n).2.1) hfD hg
      (fun n => (hG n).2.2) hFDLim hGLim
  have hRLim : Tendsto (fun n => normLp 3 (R n - f * gD)) atTop (𝓝 0) :=
    products_converge_in_l3 (fun n => (hF n).2.1) (fun n => (hGD n).2.1) hf hgD
      (fun n => (hGD n).2.2) hFLim hGDLim
  have hSumIntegral (a b : E4 → ℝ) (ha : MemLp a 3 μ) (hb : MemLp b 3 μ) :
      (∫ x, (a + b) x * φ x ∂μ) = (∫ x, a x * φ x ∂μ) + (∫ x, b x * φ x ∂μ) := by
    simp only [Pi.add_apply, add_mul, integral_add (integrable_test ha hφq).1 (integrable_test hb hφq).1]
  have hSumN (n : ℕ) := hSumIntegral (L n) (R n) (hL n) (hR n)
  have hSumLimit := hSumIntegral (fD * g) (f * gD) hDLeft3 hDRight3
  have hTestedDerivative : Tendsto (fun n => ∫ x, (L n + R n) x * φ x ∂μ) atTop
      (𝓝 (∫ x, (fD * g + f * gD) x * φ x ∂μ)) := by
    simp only [hSumN, hSumLimit]
    exact (tested_integrals_converge hL hDLeft3 hφq hLLim).add
      (tested_integrals_converge hR hDRight3 hφq hRLim)
  have hTestedProduct := tested_integrals_converge hP hProduct3 hψq hPLim

  have hN (n : ℕ) : (∫ x, (L n + R n) x * φ x ∂μ) = -(∫ x, P n x * ψ x ∂μ) := by
    have hFSmooth := (hF n).1.differentiable (by simp)
    have hGSmooth := (hG n).1.differentiable (by simp)
    have hProductSmooth : Differentiable ℝ (P n) := hFSmooth.mul hGSmooth
    have hDP (x : E4) : fderiv ℝ (P n) x (basis i) = (L n + R n) x := by
      change fderiv ℝ (S f n * S g n) x (basis i) = _
      rw [fderiv_mul (hFSmooth x) (hGSmooth x)]
      change S f n x * fderiv ℝ (S g n) x (basis i) +
        S g n x * fderiv ℝ (S f n) x (basis i) =
          S fD n x * S g n x + S f n x * S gD n x
      rw [hDirF n x, hDirG n x]
      ring
    have hFirst : Integrable (fun x => fderiv ℝ (P n) x (basis i) * φ x) μ := by
      simpa only [hDP] using (integrable_test ((hL n).add (hR n)) hφq).1
    have hParts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
      (f := P n) (g := φ) (v := basis i) hFirst
      (integrable_test (hP n) hψq).1 (integrable_test (hP n) hφq).1
      (fun x _ => hProductSmooth x) (fun x _ => hφ.differentiable (by simp) x)
    simpa only [hDP, neg_neg] using (congrArg (fun t : ℝ => -t) hParts.symm)
  have hSame : (fun n => ∫ x, (L n + R n) x * φ x ∂μ) =
      (fun n => -(∫ x, P n x * ψ x ∂μ)) := funext hN
  rw [hSame] at hTestedDerivative
  exact tendsto_nhds_unique hTestedDerivative hTestedProduct.neg

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeakL6ProductRule

run_cmd Lean.logInfo "B457_SOURCE_EOF"
