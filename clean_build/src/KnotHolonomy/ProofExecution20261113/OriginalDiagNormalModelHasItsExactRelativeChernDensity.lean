import KnotHolonomy.ProofExecution20261113.OriginalFourDimensionalChernSimonsDifferential
import KnotHolonomy.ProofExecution20261113.OriginalNormalAngularCutoffHasItsExactCurvatureIntegral

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Interval _root_.Topology Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalDiagNormalModelHasItsExactRelativeChernDensity

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B835:{stage}:NOT_PASS {stamp}"
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a5ea07b1f2b8_B835_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Plane := ℝ × ℝ
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev K := Matrix (Fin 2) (Fin 2) ℂ

private def generator : K := Matrix.diagonal ![Complex.I, -Complex.I]
private def tanCLM : E4 →L[ℝ] Plane :=
  (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0).prod (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 1)
private def norCLM : E4 →L[ℝ] Plane :=
  (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 2).prod (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 3)
private def putPoint (p q : Plane) : E4 := !₂[p.1, p.2, q.1, q.2]
private def basis (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private def d (i : Fin 4) (f : E4 → K) (x : E4) := fderiv ℝ f x (basis i)
private def curv (A : Fin 4 → E4 → K) (i j : Fin 4) (x : E4) :=
  d i (A j) x - d j (A i) x + A i x * A j x - A j x * A i x
private def wedge (A : Fin 4 → E4 → K) (x : E4) :=
  (2 : ℂ) * Matrix.trace
    (curv A 0 1 x * curv A 2 3 x - curv A 0 2 x * curv A 1 3 x +
      curv A 0 3 x * curv A 1 2 x)
private def alt (a b i j : Fin 4) : ℝ :=
  if i = a ∧ j = b then 1 else if i = b ∧ j = a then -1 else 0

private def curlPlane (φ ψ : Plane → ℝ) (p : Plane) :=
  fderiv ℝ ψ p (1, 0) - fderiv ℝ φ p (0, 1)

private def baseModel (β₁ β₂ : Plane → ℝ) (i : Fin 4) (x : E4) : K :=
  (![β₁ (tanCLM x), β₂ (tanCLM x), (0 : ℝ), 0] i) • generator

private def fullModel (β₁ β₂ η₁ η₂ : Plane → ℝ) (w : ℝ) (i : Fin 4) (x : E4) : K :=
  (![β₁ (tanCLM x), β₂ (tanCLM x), -w * η₁ (norCLM x), -w * η₂ (norCLM x)] i) • generator

@[simp] private theorem tan_put (p q : Plane) : tanCLM (putPoint p q) = p := by
  cases p
  rfl

@[simp] private theorem nor_put (p q : Plane) : norCLM (putPoint p q) = q := by
  cases q
  rfl

private theorem tan_basis (i : Fin 4) :
    tanCLM (basis i) = ![((1 : ℝ), (0 : ℝ)), (0, 1), (0, 0), (0, 0)] i := by
  fin_cases i <;> ext <;> simp [tanCLM, basis]

private theorem nor_basis (i : Fin 4) :
    norCLM (basis i) = ![((0 : ℝ), (0 : ℝ)), (0, 0), (1, 0), (0, 1)] i := by
  fin_cases i <;> ext <;> simp [norCLM, basis]

private def scaleH : ℝ →L[ℝ] K := (ContinuousLinearMap.id ℝ ℝ).smulRight generator

private theorem smooth_comp_scale (S : E4 →L[ℝ] Plane) (g : Plane → ℝ)
    (U : Set Plane) (h : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun x => g (S x) • generator) (S ⁻¹' U) :=
  scaleH.contDiff.comp_contDiffOn (h.comp S.contDiff.contDiffOn (fun _ hx => hx))

private theorem smooth_const_mul_comp_scale (S : E4 →L[ℝ] Plane) (g : Plane → ℝ) (w : ℝ)
    (U : Set Plane) (h : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun x => (w * g (S x)) • generator) (S ⁻¹' U) :=
  smooth_comp_scale S (fun y => w * g y) U (contDiffOn_const.mul h)

private theorem scaled_comp_derivative (S : E4 →L[ℝ] Plane) (g : Plane → ℝ) (x v : E4)
    (hg : DifferentiableAt ℝ g (S x)) :
    fderiv ℝ (fun y => g (S y) • generator) x v = fderiv ℝ g (S x) (S v) • generator := by
  have hd := scaleH.hasFDerivAt.comp x (hg.hasFDerivAt.comp x S.hasFDerivAt)
  exact congrArg (fun D : E4 →L[ℝ] K => D v) hd.fderiv

private theorem const_mul_comp_derivative (S : E4 →L[ℝ] Plane) (g : Plane → ℝ)
    (w : ℝ) (x v : E4) (hg : DifferentiableAt ℝ g (S x)) :
    fderiv ℝ (fun y => (w * g (S y)) • generator) x v =
      (w * fderiv ℝ g (S x) (S v)) • generator := by
  let h : Plane → ℝ := fun y => w * g y
  have hh : HasFDerivAt h (w • fderiv ℝ g (S x)) (S x) := hg.hasFDerivAt.const_smul w
  rw [scaled_comp_derivative S h x v hh.differentiableAt, hh.fderiv]
  rfl

private def baseSlope (β₁ β₂ : Plane → ℝ) (x : E4) (i j : Fin 4) : ℝ :=
  ![fderiv ℝ β₁ (tanCLM x) (tanCLM (basis i)), fderiv ℝ β₂ (tanCLM x) (tanCLM (basis i)), (0 : ℝ), 0] j

private def normalSlope (η₁ η₂ : Plane → ℝ) (w : ℝ) (x : E4) (i j : Fin 4) : ℝ :=
  ![(0 : ℝ), 0, -w * fderiv ℝ η₁ (norCLM x) (norCLM (basis i)),
    -w * fderiv ℝ η₂ (norCLM x) (norCLM (basis i))] j

private theorem base_derivative (β₁ β₂ : Plane → ℝ) (x : E4)
    (h₁ : DifferentiableAt ℝ β₁ (tanCLM x)) (h₂ : DifferentiableAt ℝ β₂ (tanCLM x)) (i j : Fin 4) :
    d i (baseModel β₁ β₂ j) x = baseSlope β₁ β₂ x i j • generator := by
  fin_cases j
  · exact scaled_comp_derivative tanCLM β₁ x (basis i) h₁
  · exact scaled_comp_derivative tanCLM β₂ x (basis i) h₂
  · change fderiv ℝ (fun _ : E4 => (0 : ℝ) • generator) x (basis i) = (0 : ℝ) • generator
    simp
  · change fderiv ℝ (fun _ : E4 => (0 : ℝ) • generator) x (basis i) = (0 : ℝ) • generator
    simp

private theorem full_derivative (β₁ β₂ η₁ η₂ : Plane → ℝ) (w : ℝ) (x : E4)
    (h₁ : DifferentiableAt ℝ β₁ (tanCLM x)) (h₂ : DifferentiableAt ℝ β₂ (tanCLM x))
    (g₁ : DifferentiableAt ℝ η₁ (norCLM x)) (g₂ : DifferentiableAt ℝ η₂ (norCLM x))
    (i j : Fin 4) :
    d i (fullModel β₁ β₂ η₁ η₂ w j) x =
      (baseSlope β₁ β₂ x i j + normalSlope η₁ η₂ w x i j) • generator := by
  fin_cases j
  · change fderiv ℝ (fun y => β₁ (tanCLM y) • generator) x (basis i) =
      (fderiv ℝ β₁ (tanCLM x) (tanCLM (basis i)) + 0) • generator
    rw [add_zero]
    exact scaled_comp_derivative tanCLM β₁ x (basis i) h₁
  · change fderiv ℝ (fun y => β₂ (tanCLM y) • generator) x (basis i) =
      (fderiv ℝ β₂ (tanCLM x) (tanCLM (basis i)) + 0) • generator
    rw [add_zero]
    exact scaled_comp_derivative tanCLM β₂ x (basis i) h₂
  · change fderiv ℝ (fun y => (-w * η₁ (norCLM y)) • generator) x (basis i) =
      (0 + -w * fderiv ℝ η₁ (norCLM x) (norCLM (basis i))) • generator
    rw [zero_add]
    exact const_mul_comp_derivative norCLM η₁ (-w) x (basis i) g₁
  · change fderiv ℝ (fun y => (-w * η₂ (norCLM y)) • generator) x (basis i) =
      (0 + -w * fderiv ℝ η₂ (norCLM x) (norCLM (basis i))) • generator
    rw [zero_add]
    exact const_mul_comp_derivative norCLM η₂ (-w) x (basis i) g₂

@[simp] private theorem map_zero_pair (L : Plane →L[ℝ] ℝ) : L (0, 0) = 0 :=
  L.map_zero

private theorem base_skew (β₁ β₂ : Plane → ℝ) (x : E4) (i j : Fin 4) :
    baseSlope β₁ β₂ x i j - baseSlope β₁ β₂ x j i =
      alt 0 1 i j * curlPlane β₁ β₂ (tanCLM x) := by
  fin_cases i <;> fin_cases j <;> simp [baseSlope, tan_basis, alt, curlPlane]

private theorem normal_skew (η₁ η₂ : Plane → ℝ) (w : ℝ) (x : E4) (i j : Fin 4) :
    normalSlope η₁ η₂ w x i j - normalSlope η₁ η₂ w x j i =
      -(alt 2 3 i j * w * curlPlane η₁ η₂ (norCLM x)) := by
  fin_cases i <;> fin_cases j <;> simp [normalSlope, nor_basis, alt, curlPlane] <;> ring

private theorem diagonal_commutes (p q : ℝ) : (p • generator) * (q • generator) = (q • generator) * (p • generator) := by
  simpa only [smul_mul_assoc, mul_smul_comm, smul_smul] using
    congrArg (fun a : ℝ => a • (generator * generator)) (mul_comm q p)

private theorem diagonal_curvature (C : Fin 4 → E4 → ℝ) (i j : Fin 4) (x : E4) :
    curv (fun k y => C k y • generator) i j x =
      d i (fun y => C j y • generator) x - d j (fun y => C i y • generator) x := by
  unfold curv
  rw [diagonal_commutes (C i x) (C j x), add_sub_cancel_right]

private theorem base_curvature (β₁ β₂ : Plane → ℝ) (x : E4)
    (h₁ : DifferentiableAt ℝ β₁ (tanCLM x)) (h₂ : DifferentiableAt ℝ β₂ (tanCLM x))
    (i j : Fin 4) :
    curv (baseModel β₁ β₂) i j x = (alt 0 1 i j * curlPlane β₁ β₂ (tanCLM x)) • generator := by
  calc
    _ = d i (baseModel β₁ β₂ j) x - d j (baseModel β₁ β₂ i) x := diagonal_curvature _ i j x
    _ = _ := by
      rw [base_derivative β₁ β₂ x h₁ h₂ i j, base_derivative β₁ β₂ x h₁ h₂ j i,
        ← sub_smul, base_skew]

private theorem full_curvature (β₁ β₂ η₁ η₂ : Plane → ℝ) (w : ℝ) (x : E4)
    (h₁ : DifferentiableAt ℝ β₁ (tanCLM x)) (h₂ : DifferentiableAt ℝ β₂ (tanCLM x))
    (g₁ : DifferentiableAt ℝ η₁ (norCLM x)) (g₂ : DifferentiableAt ℝ η₂ (norCLM x)) (i j : Fin 4) :
    curv (fullModel β₁ β₂ η₁ η₂ w) i j x = curv (baseModel β₁ β₂) i j x -
      (alt 2 3 i j * w * curlPlane η₁ η₂ (norCLM x)) • generator := by
  have hb := base_curvature β₁ β₂ x h₁ h₂ i j
  calc
    _ = d i (fullModel β₁ β₂ η₁ η₂ w j) x - d j (fullModel β₁ β₂ η₁ η₂ w i) x :=
      diagonal_curvature _ i j x
    _ = ((baseSlope β₁ β₂ x i j - baseSlope β₁ β₂ x j i) +
          (normalSlope η₁ η₂ w x i j - normalSlope η₁ η₂ w x j i)) • generator := by
      rw [full_derivative β₁ β₂ η₁ η₂ w x h₁ h₂ g₁ g₂ i j,
        full_derivative β₁ β₂ η₁ η₂ w x h₁ h₂ g₁ g₂ j i, ← sub_smul]
      congr 1
      ring
    _ = _ := by rw [base_skew, normal_skew, hb, ← sub_smul, sub_eq_add_neg]

run_cmd recordBoundary "ACTUAL_DIAGONAL_DERIVATIVES_AND_SIGNED_CURVATURE"

private theorem diagonal_square_trace : Matrix.trace (generator * generator) = (-2 : ℂ) := by
  unfold generator
  rw [Matrix.diagonal_mul_diagonal]
  norm_num [Matrix.trace, Fin.sum_univ_two, Complex.I_mul_I]

private theorem diagonal_product_trace (u v : ℝ) :
    Matrix.trace ((u • generator) * (v • generator)) = (-2 : ℂ) * ((u * v : ℝ) : ℂ) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.trace_smul, diagonal_square_trace]
  change ((u * v : ℝ) : ℂ) * (-2 : ℂ) = _
  ring

private theorem density_formula (A B : Fin 4 → E4 → K) (x : E4) (f w W : ℝ)
    (hB : ∀ i j : Fin 4, curv B i j x = (alt 0 1 i j * f) • generator)
    (hA : ∀ i j : Fin 4, curv A i j x = curv B i j x - (alt 2 3 i j * w * W) • generator) :
    (1 / (8 * (Real.pi : ℂ)^2)) * (wedge A x - wedge B x) =
      (((w / (2 * Real.pi^2)) * f * W : ℝ) : ℂ) := by
  have hwA : wedge A x = (2 : ℂ) * Matrix.trace ((f • generator) * ((-(w * W)) • generator)) := by
    simp [wedge, hA, hB, alt, neg_smul]
  have hwB : wedge B x = 0 := by simp [wedge, hB, alt]
  rw [hwA, hwB, sub_zero, diagonal_product_trace]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

run_cmd recordBoundary "ACTUAL_SIX_PAIR_TRACE_AND_RELATIVE_DENSITY"

private def punctured : Set Plane := ({(0 : Plane)} : Set Plane)ᶜ

private theorem integrated_density (D : E4 → ℂ) (f W : Plane → ℝ) (w : ℝ) (V : Set Plane)
    (hV : MeasurableSet V) (hf : IntegrableOn f V (volume : Measure Plane))
    (hW : Integrable W (volume : Measure Plane))
    (hWInt : (∫ q : Plane, W q) = -(2 * Real.pi))
    (hD : ∀ p ∈ V, ∀ q ∈ punctured, D (putPoint p q) =
      (((w / (2 * Real.pi^2)) * f p * W q : ℝ) : ℂ)) :
    (∀ p ∈ V, IntegrableOn (fun q : Plane => D (putPoint p q)) punctured (volume : Measure Plane)) ∧
    IntegrableOn (fun p : Plane => ∫ q in punctured, D (putPoint p q)) V (volume : Measure Plane) ∧
    (∫ p in V, (∫ q in punctured, D (putPoint p q))) =
      ((2 * w * (-(∫ p in V, f p) / (2 * Real.pi)) : ℝ) : ℂ) := by
  let k := w / (2 * Real.pi^2)
  let s := k * (-(2 * Real.pi))
  have hPmeas : MeasurableSet punctured := (measurableSet_singleton (0 : Plane)).compl
  have hPfull : punctured =ᵐ[(volume : Measure Plane)] (univ : Set Plane) :=
    ae_eq_univ.2 (by simp [punctured])
  have hInner (p : Plane) (hp : p ∈ V) :
      (∫ q in punctured, D (putPoint p q)) = ((s * f p : ℝ) : ℂ) := by
    calc
      _ = ∫ q in punctured, (((k * f p) * W q : ℝ) : ℂ) :=
        setIntegral_congr_fun hPmeas (hD p hp)
      _ = ∫ q : Plane, (((k * f p) * W q : ℝ) : ℂ) := by
        rw [setIntegral_congr_set hPfull, setIntegral_univ]
      _ = _ := by
        rw [integral_complex_ofReal, integral_const_mul, hWInt]
        apply congrArg Complex.ofReal
        dsimp [s]
        ring
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have hint : Integrable (fun q : Plane => (((k * f p) * W q : ℝ) : ℂ)) (volume : Measure Plane) :=
      (hW.const_mul (k * f p)).ofReal
    exact hint.integrableOn.congr_fun (fun q hq => (hD p hp q hq).symm) hPmeas
  · have hint : IntegrableOn (fun p : Plane => ((s * f p : ℝ) : ℂ)) V (volume : Measure Plane) :=
      (hf.const_mul s).ofReal
    exact hint.congr_fun (fun p hp => (hInner p hp).symm) hV
  · rw [setIntegral_congr_fun hV hInner, integral_complex_ofReal, integral_const_mul]
    apply congrArg Complex.ofReal
    dsimp [s, k]
    field_simp [Real.pi_ne_zero]

run_cmd recordBoundary "ACTUAL_PUNCTURED_NORMAL_INTEGRAL_ON_THE_SAME_PATCH"

theorem the_original_diagonal_normal_model_has_its_exact_relative_chern_density :
let N := ℝ × ℝ;
let E4 := EuclideanSpace ℝ (Fin 4);
let K := Matrix (Fin 2) (Fin 2) ℂ;
let H : K := Matrix.diagonal ![Complex.I,-Complex.I];
let tan := fun x : E4 => (x 0, x 1);
let nor := fun x : E4 => (x 2, x 3);
let put := fun (p q : N) => (!₂[p.1,p.2,q.1,q.2] : E4);
let r := fun x : N => Real.sqrt (x.1^2 + x.2^2);
let P := ({(0 : N)} : Set N)ᶜ;
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
let Kcurv := fun (A : Fin 4 → E4 → K) (i j : Fin 4) (x : E4) =>
  d i (A j) x - d j (A i) x + A i x * A j x - A j x * A i x;
let wedge := fun (A : Fin 4 → E4 → K) (x : E4) =>
  (2 : ℂ) * Matrix.trace
    (Kcurv A 0 1 x * Kcurv A 2 3 x - Kcurv A 0 2 x * Kcurv A 1 3 x +
      Kcurv A 0 3 x * Kcurv A 1 2 x);
∀ (U : Set N) (β₁ β₂ : N → ℝ) (a c : ℝ) (χ : ℝ → ℝ) (omega : ℝ),
  IsOpen U → ContDiffOn ℝ ∞ β₁ U → ContDiffOn ℝ ∞ β₂ U →
  0 < a → a < c → ContDiff ℝ ∞ χ →
  (∀ t : ℝ, t ≤ a → χ t = 1) → (∀ t : ℝ, c ≤ t → χ t = 0) →
  let η₁ := fun x : N => -x.2 * χ (r x) / (r x)^2;
  let η₂ := fun x : N => x.1 * χ (r x) / (r x)^2;
  let Ω := fun x : N => deriv χ (r x) / r x;
  let f := fun x : N => fderiv ℝ β₂ x (1,0) - fderiv ℝ β₁ x (0,1);
  let B := fun (i : Fin 4) (x : E4) =>
    (![β₁ (tan x),β₂ (tan x),(0 : ℝ),0] i) • H;
  let A := fun (i : Fin 4) (x : E4) =>
    (![β₁ (tan x),β₂ (tan x),-omega * η₁ (nor x),-omega * η₂ (nor x)] i) • H;
  let alt := fun (a b i j : Fin 4) =>
    if i = a ∧ j = b then (1 : ℝ) else if i = b ∧ j = a then -1 else 0;
  let density := fun x : E4 =>
    (1 / (8 * (Real.pi : ℂ)^2)) * (wedge A x - wedge B x);
  (∀ i : Fin 4, ContDiffOn ℝ ∞ (B i) (tan ⁻¹' U) ∧
    ContDiffOn ℝ ∞ (A i) (tan ⁻¹' U ∩ nor ⁻¹' P)) ∧
  (∀ x : E4, tan x ∈ U →
    (∀ i j : Fin 4, Kcurv B i j x = (alt 0 1 i j * f (tan x)) • H) ∧
    (nor x ≠ 0 →
      (∀ i j : Fin 4, Kcurv A i j x = Kcurv B i j x -
        (alt 2 3 i j * omega * Ω (nor x)) • H) ∧
      density x = (((omega / (2 * Real.pi^2)) * f (tan x) * Ω (nor x) : ℝ) : ℂ))) ∧
  ∀ V : Set N, MeasurableSet V → V ⊆ U → IntegrableOn f V (volume : Measure N) →
    let m := -(∫ p in V, f p ∂(volume : Measure N)) / (2 * Real.pi);
    (∀ p ∈ V, IntegrableOn (fun q : N => density (put p q)) P (volume : Measure N)) ∧
    IntegrableOn (fun p : N => ∫ q in P, density (put p q) ∂(volume : Measure N))
      V (volume : Measure N) ∧
    (∫ p in V, (∫ q in P, density (put p q) ∂(volume : Measure N)) ∂(volume : Measure N)) =
      ((2 * omega * m : ℝ) : ℂ)
:= by
  intro N E4 K H tan nor put r P b d Kcurv wedge U β₁ β₂ a c χ w hU hβ₁ hβ₂ ha hac hχ hOne hZero η₁ η₂ Ω f B A alt density
  obtain ⟨hη₁, hη₂, hAngular, _, _, _, hInt, hIntVal⟩ :=
    OriginalNormalAngularCutoffHasItsExactCurvatureIntegral.the_original_normal_angular_cutoff_has_its_exact_curvature_integral
      a c χ ha hac hχ hOne hZero
  have hP : IsOpen P := isClosed_singleton.isOpen_compl
  have hs : ∀ i : Fin 4, ContDiffOn ℝ ∞ (B i) (tan ⁻¹' U) ∧
      ContDiffOn ℝ ∞ (A i) (tan ⁻¹' U ∩ nor ⁻¹' P) := by
    intro i
    fin_cases i
    · have h := smooth_comp_scale tanCLM β₁ U hβ₁
      exact ⟨h, h.mono inter_subset_left⟩
    · have h := smooth_comp_scale tanCLM β₂ U hβ₂
      exact ⟨h, h.mono inter_subset_left⟩
    · have hC : ContDiffOn ℝ ∞ (fun _ : E4 => (0 : ℝ) • H) (tan ⁻¹' U) := contDiffOn_const
      exact ⟨hC, (smooth_const_mul_comp_scale norCLM η₁ (-w) P hη₁).mono inter_subset_right⟩
    · have hC : ContDiffOn ℝ ∞ (fun _ : E4 => (0 : ℝ) • H) (tan ⁻¹' U) := contDiffOn_const
      exact ⟨hC, (smooth_const_mul_comp_scale norCLM η₂ (-w) P hη₂).mono inter_subset_right⟩
  have hpoint : ∀ x : E4, tan x ∈ U →
      (∀ i j : Fin 4, Kcurv B i j x = (alt 0 1 i j * f (tan x)) • H) ∧
      (nor x ≠ 0 →
        (∀ i j : Fin 4, Kcurv A i j x = Kcurv B i j x -
          (alt 2 3 i j * w * Ω (nor x)) • H) ∧
        density x = (((w / (2 * Real.pi^2)) * f (tan x) * Ω (nor x) : ℝ) : ℂ)) := by
    intro x hx
    have h₁ := (hβ₁.differentiableOn (by simp) (tan x) hx).differentiableAt (hU.mem_nhds hx)
    have h₂ := (hβ₂.differentiableOn (by simp) (tan x) hx).differentiableAt (hU.mem_nhds hx)
    have hb (i j : Fin 4) : Kcurv B i j x = (alt 0 1 i j * f (tan x)) • H :=
      base_curvature β₁ β₂ x h₁ h₂ i j
    refine ⟨hb, ?_⟩
    intro hn
    have hnP : nor x ∈ P := hn
    have g₁ := (hη₁.differentiableOn (by simp) (nor x) hnP).differentiableAt (hP.mem_nhds hnP)
    have g₂ := (hη₂.differentiableOn (by simp) (nor x) hnP).differentiableAt (hP.mem_nhds hnP)
    have hc : curlPlane η₁ η₂ (norCLM x) = Ω (nor x) := (hAngular (nor x) hn).2.2
    have hA (i j : Fin 4) : Kcurv A i j x = Kcurv B i j x -
        (alt 2 3 i j * w * Ω (nor x)) • H := by
      have hRaw := full_curvature β₁ β₂ η₁ η₂ w x h₁ h₂ g₁ g₂ i j
      rw [hc] at hRaw
      exact hRaw
    exact ⟨hA, density_formula A B x (f (tan x)) w (Ω (nor x)) hb hA⟩
  refine ⟨hs, hpoint, ?_⟩
  intro V hV hSub hf
  apply integrated_density density f Ω w V hV hf hInt hIntVal
  intro p hp q hq
  have ht : tan (put p q) = p := tan_put p q
  have hn : nor (put p q) = q := nor_put p q
  have htan : tan (put p q) ∈ U := ht.symm ▸ hSub hp
  have hnor : nor (put p q) ≠ 0 := hn.symm ▸ (show q ≠ 0 from hq)
  change density (put p q) = _
  rw [((hpoint (put p q) htan).2 hnor).2, ht, hn]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalDiagNormalModelHasItsExactRelativeChernDensity
