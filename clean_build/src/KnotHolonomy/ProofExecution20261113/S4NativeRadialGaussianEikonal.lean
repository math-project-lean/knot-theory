import KnotHolonomy.ProofExecution20261113.S4NativeNormalExponentialAndRadialJacobian
import KnotHolonomy.ProofExecution20261113.S4NativeNormalCoordinateRoundMeasure
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open MeasureTheory Set Filter KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped InnerProductSpace Topology NNReal ENNReal BigOperators ContDiff Pointwise

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4NativeRadialGaussianEikonal


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B640:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_fa84c0451dee_B640_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B640" then
    IO.FS.withFile "B640_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev coordBasis : OrthonormalBasis (Fin 4) ℝ E4 :=
  EuclideanSpace.basisFun (Fin 4) ℝ

private theorem radial_metric_reduces {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {D : V → V →L[ℝ] E5}
    (hMetric : ∀ (q u w : V),
      let rad := fun v => (inner ℝ q v / ‖q‖ ^ 2) • q
      inner ℝ (D q u) (D q w) =
        inner ℝ (rad u) (rad w) +
          Real.sinc ‖q‖ ^ 2 * inner ℝ (u - rad u) (w - rad w))
    (q w : V) : inner ℝ (D q q) (D q w) = inner ℝ q w := by
  by_cases hq : q = 0
  · simp [hq]
  have hn : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
  have hSelf : (inner ℝ q q / ‖q‖ ^ 2) • q = q := by
    rw [real_inner_self_eq_norm_sq, div_self hn, one_smul]
  rw [hMetric]
  dsimp only
  rw [hSelf, sub_self, inner_zero_left, mul_zero, add_zero,
    real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hn]

private theorem phase_derivative (x v : E4) :
    fderiv ℝ (fun z : E4 => ‖z‖ ^ 2 / 4) x v = (1 / 2 : ℝ) * inner ℝ x v := by
  have hPhase : (fun z : E4 => ‖z‖ ^ 2 / 4) = (fun z : E4 => ‖z‖ ^ 2 * (1 / 4 : ℝ)) := by
    funext z
    rw [div_eq_mul_one_div]
  rw [hPhase, ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (1 / 4 : ℝ)).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

run_cmd recordBoundary "EXACT_RADIAL_METRIC_AND_PHASE_DERIVATIVE"

private theorem coordinate_divergence (J : E4 → ℝ) (x : E4)
    (hJ : DifferentiableAt ℝ J x) (hPos : 0 < J x) :
    (J x)⁻¹ * (∑ i : Fin 4, fderiv ℝ
      (fun z : E4 => J z * (((1 / 2 : ℝ) • z) i)) x (EuclideanSpace.single i (1 : ℝ))) =
        2 + (2 * J x)⁻¹ * fderiv ℝ J x x := by
  let D := fderiv ℝ J x
  let b := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
  have hBasis : ∑ i : Fin 4, (x i) • b i = x := by
    simpa only [b, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using coordBasis.sum_repr x
  have hCoordSum : ∑ i : Fin 4, x i * D (b i) = D x := by
    calc
      _ = ∑ i : Fin 4, D (x i • b i) :=
        Finset.sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul])
      _ = D x := by rw [← map_sum, hBasis]
  have hTerm (i : Fin 4) :
      fderiv ℝ (fun z : E4 => J z * ((1 / 2 : ℝ) • z) i) x (b i) =
        J x * (1 / 2 : ℝ) + (1 / 2 : ℝ) * (x i * D (b i)) := by
    let coord : E4 →L[ℝ] ℝ := EuclideanSpace.proj i
    let dCoord : E4 →L[ℝ] ℝ := (1 / 2 : ℝ) • coord
    have hCoord : HasFDerivAt (fun z : E4 => (((1 / 2 : ℝ) • z) i)) dCoord x :=
      dCoord.hasFDerivAt
    rw [(hJ.hasFDerivAt.fun_mul hCoord).fderiv]
    change J x * ((1 / 2 : ℝ) * b i i) + ((1 / 2 : ℝ) * x i) * D (b i) = _
    have hb : b i i = 1 := by simp [b, EuclideanSpace.single]
    rw [hb, mul_one, mul_assoc]
  have hSum :
      (∑ i : Fin 4, fderiv ℝ (fun z : E4 => J z * ((1 / 2 : ℝ) • z) i) x (b i)) =
        2 * J x + (1 / 2 : ℝ) * D x := by
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum, hCoordSum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  change (J x)⁻¹ *
    (∑ i : Fin 4, fderiv ℝ (fun z : E4 => J z * ((1 / 2 : ℝ) • z) i) x (b i)) =
      2 + (2 * J x)⁻¹ * D x
  rw [hSum]
  field_simp [hPos.ne']

run_cmd recordBoundary "EXACT_WEIGHTED_FOUR_COORDINATE_DIVERGENCE"

private theorem half_density_transport (J : E4 → ℝ) (x : E4)
    (hJ : DifferentiableAt ℝ J x) (hPos : 0 < J x) :
    fderiv ℝ (fun z : E4 => (Real.sqrt (J z))⁻¹) x x +
        ((2 * J x)⁻¹ * fderiv ℝ J x x) * (Real.sqrt (J x))⁻¹ = 0 := by
  let s := Real.sqrt (J x)
  have hs : s ≠ 0 := (Real.sqrt_pos.2 hPos).ne'
  have hSq : s ^ 2 = J x := Real.sq_sqrt hPos.le
  have hRoot := hJ.hasFDerivAt.sqrt hPos.ne'
  have hInv := (hasDerivAt_inv hs).comp_hasFDerivAt x hRoot
  change HasFDerivAt (fun z => (Real.sqrt (J z))⁻¹) _ x at hInv
  rw [hInv.fderiv]
  change (-(s ^ 2)⁻¹) * ((1 / (2 * s)) * fderiv ℝ J x x) +
    ((2 * J x)⁻¹ * fderiv ℝ J x x) * s⁻¹ = 0
  rw [hSq]
  field_simp [hPos.ne', hs]
  ring

run_cmd recordBoundary "HALF_DENSITY_TRANSPORT_AND_NORMALIZATION"

set_option linter.unusedTactic false in
theorem original_radial_gaussian_has_exact_round_eikonal_and_leading_transport :
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
    letI : BorelSpace S4 := S4RoundVolume.borelSpace
    let μ := S4RoundVolume.roundVolume
    let d := fun (p q : S4) => InnerProductGeometry.angle (p : E5) (q : E5)
    ∀ p : S4,
    let V := (ℝ ∙ (p : E5))ᗮ
    ∀ (e : E4 ≃ₗᵢ[ℝ] V) (ρ : ℝ), 0 < ρ → ρ < Real.pi / 2 →
    let B := Metric.ball (0 : E4) ρ
    let C := {q : S4 | d p q < ρ}
    let J := fun x : E4 => Real.sinc ‖x‖ ^ 3
    let a := fun x : E4 => (Real.sqrt (J x))⁻¹
    let φ := fun x : E4 => ‖x‖ ^ 2 / 4
    let grad := fun x : E4 => (1 / 2 : ℝ) • x
    let basis := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let lap := fun x : E4 => (J x)⁻¹ *
      (∑ i : Fin 4, fderiv ℝ (fun z : E4 => J z * (grad z) i) x (basis i))
    ∃ N : E4 → S4,
      (∀ x : E4, (N x : E5) =
        Real.cos ‖x‖ • (p : E5) + Real.sinc ‖x‖ • ((e x : V) : E5)) ∧
      N 0 = p ∧
      (∀ x ∈ B, d p (N x) = ‖x‖) ∧
      Measure.map N (((volume : Measure E4).restrict B).withDensity
        (fun x => ENNReal.ofReal (J x))) = μ.restrict C ∧
      ContDiff ℝ ∞ (fun x : E4 => (N x : E5)) ∧
      ContDiff ℝ ∞ J ∧ ContDiffOn ℝ ∞ a B ∧ a 0 = 1 ∧
      let D := fun x : E4 => fderiv ℝ (fun z : E4 => (N z : E5)) x
      let g := fun x v w : E4 => inner ℝ (D x v) (D x w)
      ∀ x ∈ B,
        0 < J x ∧ a x * Real.sqrt (J x) = 1 ∧
        (∀ v : E4, g x (grad x) v = fderiv ℝ φ x v) ∧
        g x (grad x) (grad x) = φ x ∧
        lap x = 2 + (2 * J x)⁻¹ * fderiv ℝ J x x ∧
        fderiv ℝ a x x + (lap x - 2) * a x = 0 := by
  intro μ d p V e ρ hρ hHalf B C J a φ grad basis lap
  have hBall : IsOpen B := Metric.isOpen_ball
  have hρπ : ρ < Real.pi := hHalf.trans (by linarith [Real.pi_pos])
  obtain ⟨N, hNFormula, _, hNZero, _, _, _, hNAngle, hMeasure, _⟩ :=
    S4NativeNormalCoordinateRoundMeasure.original_normal_exponential_transports_literal_round_measure_with_radial_jacobian p e ρ hρ hHalf
  obtain ⟨_, expP, _, hExpFormula, _, _, _, hExpSmooth, hSincSmooth, _, _, _, hMetric, hGram⟩ :=
    S4NativeNormalExponentialAndRadialJacobian.round_sphere_normal_exponential_has_exact_radial_metric_and_jacobian p
  let eL : E4 →L[ℝ] V := e.toContinuousLinearEquiv.toContinuousLinearMap
  have hNExp : (fun x : E4 => (N x : E5)) = (fun x : E4 => (expP (e x) : E5)) := by
    funext x
    calc
      (N x : E5) = Real.cos ‖x‖ • (p : E5) + Real.sinc ‖x‖ • ((e x : V) : E5) :=
        hNFormula x
      _ = (expP (e x) : E5) := by
        simpa only [e.norm_map] using (hExpFormula (e x)).symm
  have hNSmooth : ContDiff ℝ ∞ (fun x : E4 => (N x : E5)) := by
    rw [hNExp]
    exact hExpSmooth.comp eL.contDiff
  have hJ : ContDiff ℝ ∞ J := by
    have hPref : ContDiff ℝ ∞ (fun x : E4 => Real.sinc ‖e x‖ ^ 3) :=
      (hSincSmooth.comp eL.contDiff).pow 3
    simpa only [J, e.norm_map] using hPref
  have hJPos (x : E4) (hx : x ∈ B) : 0 < J x := by
    have hn : ‖x‖ < ρ := by simpa only [B, Metric.mem_ball, dist_zero_right] using hx
    have hne : ‖e x‖ < Real.pi := (e.norm_map x).symm ▸ hn.trans hρπ
    have hDet := hGram (e x) (coordBasis.map e) hne
    have hRoot := hDet.2.1
    rw [hDet.2.2, e.norm_map] at hRoot
    exact hRoot
  have hASmooth : ContDiffOn ℝ ∞ a B :=
    (hJ.contDiffOn.sqrt (fun x hx => (hJPos x hx).ne')).inv
      (fun x hx => (Real.sqrt_pos.mpr (hJPos x hx)).ne')
  have hAZero : a 0 = 1 := by simp [a, J]
  run_tac do liftM (recordBoundary "SAME_B635_B636_EXPONENTIAL_AND_ROUND_MEASURE")
  refine ⟨N, hNFormula, hNZero, hNAngle, hMeasure, hNSmooth, hJ, hASmooth, hAZero, ?_⟩
  intro D g x hx
  let L := fun q : V => fderiv ℝ (fun u : V => (expP u : E5)) q
  have hD : D x = (L (e x)).comp eL := by
    change fderiv ℝ (fun u : E4 => (N u : E5)) x = _
    rw [hNExp]
    exact ((hExpSmooth.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp x
      eL.hasFDerivAt).fderiv
  have hGrad (v : E4) : g x (grad x) v = fderiv ℝ φ x v := by
    have hRad : inner ℝ (D x x) (D x v) = inner ℝ x v := by
      rw [hD]
      change inner ℝ (L (e x) (e x)) (L (e x) (e v)) = _
      exact (radial_metric_reduces hMetric (e x) (e v)).trans (e.inner_map_map x v)
    change inner ℝ (D x ((1 / 2 : ℝ) • x)) (D x v) =
      fderiv ℝ (fun z : E4 => ‖z‖ ^ 2 / 4) x v
    rw [phase_derivative, map_smul, real_inner_smul_left, hRad]
  have hEnergy : g x (grad x) (grad x) = φ x := by
    rw [hGrad]
    change fderiv ℝ (fun z : E4 => ‖z‖ ^ 2 / 4) x ((1 / 2 : ℝ) • x) = ‖x‖ ^ 2 / 4
    rw [phase_derivative, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hJDiff : DifferentiableAt ℝ J x := (hJ.differentiable (by norm_num)).differentiableAt
  have hLap : lap x = 2 + (2 * J x)⁻¹ * fderiv ℝ J x x :=
    coordinate_divergence J x hJDiff (hJPos x hx)
  have hLead : fderiv ℝ a x x + (lap x - 2) * a x = 0 := by
    have hDiff : lap x - 2 = (2 * J x)⁻¹ * fderiv ℝ J x x := by rw [hLap]; ring
    rw [hDiff]
    exact half_density_transport J x hJDiff (hJPos x hx)
  refine ⟨hJPos x hx, ?_, hGrad, hEnergy, hLap, hLead⟩
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hJPos x hx)).ne'

run_cmd recordBoundary "EXACT_GAUSSIAN_WHOLE_THEOREM_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeRadialGaussianEikonal
