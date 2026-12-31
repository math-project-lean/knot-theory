import KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisTubeStereographicJacobian

noncomputable section
open Set Function MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BigOperators Real InnerProductSpace ContDiff _root_.Topology Matrix
set_option autoImplicit false
set_option Elab.async false

set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalTubeChartHasItsPositiveOrientedJacobian

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B912:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B728_PARENT"

open Filter

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5
private abbrev S4 := S4StereographicMetric.S4
private abbrev eb (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private abbrev σ₀ := S4StereographicMetric.sphereMap false
private abbrev τ₀ := RoundS4CyclicGeometry.chartZeroOPH

private def emb (u : E2) : E4 := !₂[u 0,u 1,0,0]
private def base (x : E4) : E2 := !₂[x 0,x 1]
private def z (x : E4) : ℝ × ℝ := (x 2,x 3)
private def rad (w : ℝ × ℝ) : ℝ := Real.sqrt (w.1^2 + w.2^2)
private def r (x : E4) : ℝ := rad (z x)
private def normal (w : ℝ × ℝ) : E5 :=
  w.1 • EuclideanSpace.single 3 (1 : ℝ) + w.2 • EuclideanSpace.single 4 (1 : ℝ)
private def flat : E4 →L[ℝ] E4 := (show E4 →ₗ[ℝ] E4 from
  { toFun := fun x => !₂[x 0,x 1,0,0]
    map_add' := fun x y => by ext i; fin_cases i <;> simp
    map_smul' := fun a x => by ext i; fin_cases i <;> simp }).toContinuousLinearMap
private def normalL : E4 →L[ℝ] E5 := (show E4 →ₗ[ℝ] E5 from
  { toFun := fun x => normal (z x)
    map_add' := fun x y => by
      simp only [normal, z, PiLp.add_apply, add_smul]
      abel
    map_smul' := fun a x => by simp [normal, z, PiLp.smul_apply, smul_add, smul_smul] }).toContinuousLinearMap

private theorem flat_value (x : E4) : flat x = emb (base x) := by
  ext i
  fin_cases i <;> simp [flat, emb, base]

private theorem flat_on_axisDirection (i : Fin 4) (hi : i.val < 2) : flat (eb i) = eb i := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [flat, eb] at hi ⊢

private theorem flat_on_normalDirection (i : Fin 4) (hi : 2 ≤ i.val) : flat (eb i) = 0 := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [flat, eb] at hi ⊢

private theorem normal_on_axisDirection (i : Fin 4) (hi : i.val < 2) : normalL (eb i) = 0 := by
  fin_cases i <;> simp [normalL, normal, z, eb] at hi ⊢

private theorem normal_on_normalDirection (i : Fin 4) (hi : 2 ≤ i.val) :
    normalL (eb i) = EuclideanSpace.single i.succ (1 : ℝ) := by
  fin_cases i <;> simp [normalL, normal, z, eb] at hi ⊢

private theorem normal_norm (w : ℝ × ℝ) : ‖normal w‖ = rad w := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (by positivity : 0 ≤ w.1^2 + w.2^2)]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [normal, PiLp.single_apply]

private theorem sinc_positive {s : ℝ} (h0 : 0 ≤ s) (hπ : s < Real.pi / 2) : 0 < Real.sinc s := by
  by_cases hs : s = 0
  · simp [hs]
  · rw [Real.sinc_of_ne_zero hs]
    have hp : 0 < s := lt_of_le_of_ne h0 (Ne.symm hs)
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])) hp

private theorem rad_eq_norm (x : E4) : r x = ‖normalL x‖ :=
  (normal_norm (z x)).symm

private theorem rad_smul (t : ℝ) (x : E4) : r (t • x) = |t| * r x := by
  simp only [rad_eq_norm, map_smul, norm_smul, Real.norm_eq_abs]

private theorem basis_radius (i : Fin 4) (hi : 2 ≤ i.val) : r (eb i) = 1 := by
  rw [rad_eq_norm, normal_on_normalDirection i hi]
  simp

private theorem sigma_at_zero : (σ₀ 0 : E5) = RoundS4CyclicGeometry.north := by
  change S4StereographicMetric.sigmaZero 0 = RoundS4CyclicGeometry.north
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · norm_num [S4StereographicMetric.sigmaZero, S4StereographicMetric.denominator,
      RoundS4CyclicGeometry.north]
  · simp [S4StereographicMetric.sigmaZero, RoundS4CyclicGeometry.north, Fin.succ_ne_zero]

private theorem sigma_first (x : E4) :
    1 + (σ₀ x : E5) 0 = 2 / S4StereographicMetric.denominator x := by
  change 1 + (1 - ‖x‖ ^ 2) / S4StereographicMetric.denominator x =
    2 / S4StereographicMetric.denominator x
  field_simp [(S4StereographicMetric.denominator_positive x).ne']
  norm_num [S4StereographicMetric.denominator]

private theorem sigma_tail (x : E4) (i : Fin 4) :
    (σ₀ x : E5) i.succ = (1 + (σ₀ x : E5) 0) * x i := by
  rw [sigma_first]
  change 2 * x i / S4StereographicMetric.denominator x =
    (2 / S4StereographicMetric.denominator x) * x i
  ring

private theorem sinc_abs_mul (t : ℝ) : Real.sinc |t| * t = Real.sin t := by
  have hs : Real.sinc |t| = Real.sinc t := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, Real.sinc_neg]
  rw [hs]
  by_cases ht : t = 0
  · simp [ht]
  · rw [Real.sinc_of_ne_zero ht, div_mul_cancel₀ _ ht]

private theorem cos_abs (t : ℝ) : Real.cos |t| = Real.cos t := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg ht, Real.cos_neg]

private theorem tangential_line {g : E4 → E5}
    (hModel : ∀ x, g x = Real.cos (r x) • (σ₀ (flat x) : E5) +
      Real.sinc (r x) • normalL x)
    (i : Fin 4) (hi : i.val < 2) (t : ℝ) : g (t • eb i) = (σ₀ (t • eb i) : E5) := by
  have hz : r (t • eb i) = 0 := by
    rw [rad_eq_norm, map_smul, normal_on_axisDirection i hi, smul_zero, norm_zero]
  rw [hModel, hz, map_smul, flat_on_axisDirection i hi,
    map_smul, normal_on_axisDirection i hi]
  simp

private theorem normal_line {g : E4 → E5}
    (hModel : ∀ x, g x = Real.cos (r x) • (σ₀ (flat x) : E5) +
      Real.sinc (r x) • normalL x)
    (i : Fin 4) (hi : 2 ≤ i.val) (t : ℝ) :
    g (t • eb i) = Real.cos t • RoundS4CyclicGeometry.north +
      Real.sin t • (EuclideanSpace.single i.succ (1 : ℝ) : E5) := by
  rw [hModel, rad_smul, basis_radius i hi, mul_one, cos_abs, map_smul,
    flat_on_normalDirection i hi, smul_zero, sigma_at_zero, map_smul,
    normal_on_normalDirection i hi, smul_smul, sinc_abs_mul]

private theorem normal_chart_line {g : E4 → E5} {chart : E4 → E4} {U : Set E4}
    (hU : IsOpen U) (h0 : (0 : E4) ∈ U)
    (hModel : ∀ x, g x = Real.cos (r x) • (σ₀ (flat x) : E5) +
      Real.sinc (r x) • normalL x)
    (hChart : ∀ x ∈ U, (σ₀ (chart x) : E5) = g x)
    (i : Fin 4) (hi : 2 ≤ i.val) :
    (fun t : ℝ => chart (t • eb i)) =ᶠ[𝓝 0]
      (fun t : ℝ => (Real.sin t / (1 + Real.cos t)) • eb i) := by
  have hLineContinuous : Continuous (fun t : ℝ => t • eb i) := continuous_id.smul continuous_const
  have hm : ∀ᶠ t : ℝ in 𝓝 0, t • eb i ∈ U :=
    hLineContinuous.continuousAt.eventually_mem (by simpa using hU.mem_nhds h0)
  filter_upwards [hm] with t ht
  have hG := hChart (t • eb i) ht
  have hFirst : (g (t • eb i)) 0 = Real.cos t := by
    rw [normal_line hModel i hi]
    simp [RoundS4CyclicGeometry.north, Fin.succ_ne_zero]
  have hNonzero : 1 + Real.cos t ≠ 0 := by
    rw [← hFirst, ← hG, sigma_first]
    exact div_ne_zero (by norm_num) (S4StereographicMetric.denominator_positive _).ne'
  ext j
  have hTail := sigma_tail (chart (t • eb i)) j
  have hTailG : (g (t • eb i)) j.succ = Real.sin t * eb i j := by
    rw [normal_line hModel i hi]
    simp [RoundS4CyclicGeometry.north, eb, PiLp.single_apply, Fin.succ_ne_zero]
  rw [hG, hTailG, hFirst] at hTail
  change chart (t • eb i) j = (Real.sin t / (1 + Real.cos t)) * eb i j
  rw [div_mul_eq_mul_div, eq_div_iff hNonzero]
  exact (mul_comm _ _).trans hTail.symm

private def axisSlope (i : Fin 4) : ℝ := if i.val < 2 then 1 else 1 / 2

private theorem derivative_at_origin {chart : E4 → E4} (hDiff : DifferentiableAt ℝ chart 0)
    (hTang : ∀ (i : Fin 4), i.val < 2 → ∀ t : ℝ, chart (t • eb i) = t • eb i)
    (hNormal : ∀ (i : Fin 4), 2 ≤ i.val →
      (fun t : ℝ => chart (t • eb i)) =ᶠ[𝓝 0]
        (fun t : ℝ => (Real.sin t / (1 + Real.cos t)) • eb i)) :
    ∀ i : Fin 4, fderiv ℝ chart 0 (eb i) = axisSlope i • eb i := by
  intro i
  have hLine : HasDerivAt (fun t : ℝ => t • eb i) (eb i) 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (eb i))
  have hD : HasDerivAt (fun t : ℝ => chart (t • eb i)) (fderiv ℝ chart 0 (eb i)) 0 :=
    hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)
  by_cases hi : i.val < 2
  · have hEq : (fun t : ℝ => chart (t • eb i)) = fun t : ℝ => t • eb i :=
      funext (hTang i hi)
    rw [hEq] at hD
    simpa only [axisSlope, ite_eq_left hi, one_smul] using hD.deriv.symm.trans hLine.deriv
  · have hSin := Real.hasDerivAt_sin (0 : ℝ)
    have hCos := (Real.hasDerivAt_cos (0 : ℝ)).const_add 1
    have hQuot := (hSin.div hCos (by norm_num)).smul_const (eb i)
    have hQuot' : HasDerivAt
        (fun t : ℝ => (Real.sin t / (1 + Real.cos t)) • eb i) ((1 / 2 : ℝ) • eb i) 0 := by
      convert hQuot using 1
      norm_num [div_eq_mul_inv]
    have hD' := hQuot'.congr_of_eventuallyEq (hNormal i (Nat.le_of_not_gt hi))
    simpa only [axisSlope, ite_eq_right hi] using hD.deriv.symm.trans hD'.deriv

private theorem det_positive_at_origin {L : E4 →L[ℝ] E4}
    (hL : ∀ i : Fin 4, L (eb i) = axisSlope i • eb i) : 0 < L.det := by
  let B := EuclideanSpace.basisFun (Fin 4) ℝ
  have hMat : LinearMap.toMatrix B.toBasis B.toBasis L.toLinearMap =
      Matrix.diagonal axisSlope := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, show B j = eb j from EuclideanSpace.basisFun_apply (Fin 4) ℝ j]
    rw [EuclideanSpace.basisFun_repr]
    change L (eb j) i = _
    rw [hL]
    by_cases hij : i = j
    · subst j
      simp [eb]
    · simp [eb, hij]
  change 0 < L.toLinearMap.det
  rw [← LinearMap.det_toMatrix B.toBasis L.toLinearMap, hMat, Matrix.det_diagonal]
  exact Finset.prod_pos (fun i _ => by unfold axisSlope; split <;> norm_num)

private theorem det_positive_on {ε : ℝ} {chart : E4 → E4}
    (hOpen : IsOpen {x : E4 | r x < ε})
    (hSmooth : ContDiffOn ℝ ∞ chart {x : E4 | r x < ε})
    (h0 : 0 < (fderiv ℝ chart 0).det)
    (hNe : ∀ x : E4, r x < ε → (fderiv ℝ chart x).det ≠ 0)
    (x : E4) (hx : r x < ε) : 0 < (fderiv ℝ chart x).det := by
  let J : ℝ → ℝ := fun t => (fderiv ℝ chart (t • x)).det
  have hSegment : MapsTo (fun t : ℝ => t • x) (Icc 0 1) {z : E4 | r z < ε} := by
    intro t ht
    change r (t • x) < ε
    rw [rad_smul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2).trans_lt hx
  have hJ : ContinuousOn J (Icc 0 1) := by
    have hDet := (ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := E4)).comp_continuousOn
      (hSmooth.continuousOn_fderiv_of_isOpen hOpen (by simp))
    exact hDet.comp (continuous_id.smul continuous_const).continuousOn hSegment
  by_contra! hNeg
  have hZero : (0 : ℝ) ∈ Icc (J 1) (J 0) := by
    exact ⟨by simpa [J] using hNeg, by simpa [J] using h0.le⟩
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one hJ hZero
  exact hNe (t • x) (hSegment ht) ht0

run_cmd recordBoundary "ORIGIN_DERIVATIVE_AND_POSITIVE_SIGN"

theorem the_original_tube_chart_has_its_positive_oriented_jacobian :
let E2 := EuclideanSpace ℝ (Fin 2);
let E4 := S4StereographicMetric.E4;
let E5 := S4StereographicMetric.E5;
let S4 := S4StereographicMetric.S4;
let Axis := ↥RoundS4CyclicGeometry.axis;
let W := ℝ × ℝ;
let radius := fun z : W => Real.sqrt (z.1^2 + z.2^2);
let normal := fun z : W =>
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : E5) +
    z.2 • (EuclideanSpace.single 4 (1 : ℝ) : E5);
let emb := fun u : E2 => (!₂[u 0,u 1,0,0] : E4);
let b := S4StereographicMetric.basis;
let stereoFactor := S4StereographicMetric.conformalFactor;
let σ₀ := S4StereographicMetric.sphereMap false;
let R := fun p : S4 => radius ((p : E5) 3, (p : E5) 4);
let hole := {p : S4 | (p : E5) 1 = 0 ∧ (p : E5) 2 = 0 ∧ (p : E5) 0 ≤ 0};
∀ F : Axis × W → S4,
  (∀ (y : Axis) (z : W), (F (y,z) : E5) =
    Real.cos (radius z) • ((y : S4) : E5) + Real.sinc (radius z) • normal z) →
  ∃ axisChart : E2 → Axis,
    (∀ u : E2, (axisChart u : S4) = σ₀ (emb u)) ∧
    Continuous axisChart ∧ Function.Injective axisChart ∧
    Set.range axisChart = {p : Axis | (p : S4) ≠ S4RoundVolume.southPole} ∧
    let base := fun x : E4 => (!₂[x 0,x 1] : E2);
    let z := fun x : E4 => (x 2,x 3);
    let r := fun x : E4 => radius (z x);
    let G := fun x : E4 => F (axisChart (base x),z x);
    let g := fun x : E4 => (G x : E5);
    let chart := fun x : E4 => RoundS4CyclicGeometry.chartZeroOPH (G x);
    let gram := fun x : E4 => (fun i j : Fin 4 =>
      inner ℝ (fderiv ℝ g x (b i)) (fderiv ℝ g x (b j)) : Matrix (Fin 4) (Fin 4) ℝ);
    let tangential := fun x : E4 => (Real.cos (r x))^2 * (stereoFactor (emb (base x)))^2;
    let normalGram := fun (x : E4) (i j : Fin 4) =>
      let δ := if i = j then (1 : ℝ) else 0;
      if r x = 0 then δ else
        (Real.sinc (r x))^2 * δ + (1 - (Real.sinc (r x))^2) * (x i * x j / (r x)^2);
    ContDiff ℝ ∞ g ∧
    (∀ x (i j : Fin 4),
      gram x i j = if i.val < 2 then
        if j.val < 2 then if i = j then tangential x else 0 else 0
        else if j.val < 2 then 0 else normalGram x i j) ∧
    ∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
      let U := {x : E4 | r x < ε};
      let tube := {p : S4 | R p < Real.sin ε};
      IsOpen U ∧ ContDiffOn ℝ ∞ chart U ∧ Set.InjOn chart U ∧
      (∀ x ∈ U, σ₀ (chart x) = G x) ∧
      G '' U = tube \ hole ∧
      chart '' U = σ₀ ⁻¹' (tube \ hole) ∧
      (∀ x ∈ U, Matrix.det (gram x) = (tangential x)^2 * (Real.sinc (r x))^2 ∧
        Real.sqrt (Matrix.det (gram x)) = tangential x * Real.sinc (r x) ∧
        (stereoFactor (chart x))^4 * |(fderiv ℝ chart x).det| = tangential x * Real.sinc (r x) ∧
        0 < (fderiv ℝ chart x).det ∧
        (stereoFactor (chart x))^4 * (fderiv ℝ chart x).det =
          tangential x * Real.sinc (r x)) := by
  intro E2' E4' E5' S4' Axis' W radius' normal' emb' b stereoFactor σ R hole F hF
  obtain ⟨axisChart, hAxis, hCont, hInj, hRange, hG, hGram, hTube⟩ :=
    S4ActualFixedAxisTubeStereographicJacobian.actual_fixed_tube_chart_has_the_round_cos_squared_sinc_jacobian F hF
  refine ⟨axisChart, hAxis, hCont, hInj, hRange, ?_⟩
  intro base' z' r' G g chart gram tangential normalGram
  refine ⟨hG, hGram, ?_⟩
  intro ε hε hπ U tube
  obtain ⟨hOpen, hSmooth, hCI, hLeft, hImage, hCImage, hJac⟩ := hTube ε hε hπ
  refine ⟨hOpen, hSmooth, hCI, hLeft, hImage, hCImage, ?_⟩
  have hModel (x : E4) : g x = Real.cos (r x) • (σ₀ (flat x) : E5) +
      Real.sinc (r x) • normalL x := by
    have hValue := hF (axisChart (base x)) (z x)
    change g x = Real.cos (r x) • ((axisChart (base x) : S4) : E5) +
      Real.sinc (r x) • normalL x at hValue
    have hAxisValue : ((axisChart (base x) : S4) : E5) = (σ₀ (flat x) : E5) :=
      (congrArg (fun p : S4 => (p : E5)) (hAxis (base x))).trans
        (congrArg (fun u : E4 => (σ₀ u : E5)) (flat_value x).symm)
    rw [hAxisValue] at hValue
    exact hValue
  have hOrigin : (0 : E4) ∈ U := by
    change r 0 < ε
    simpa [rad_eq_norm] using hε
  have hDiff : DifferentiableAt ℝ chart (0 : E4) :=
    ((hSmooth 0 hOrigin).contDiffAt (hOpen.mem_nhds hOrigin)).differentiableAt (by simp)
  have hTang (i : Fin 4) (hi : i.val < 2) (t : ℝ) :
      chart (t • eb i) = t • eb i := by
    have hg : G (t • eb i) = σ₀ (t • eb i) := Subtype.ext (tangential_line hModel i hi t)
    change τ₀ (G (t • eb i)) = t • eb i
    rw [hg]
    change τ₀ (S4StereographicMetric.sphereMap false (t • eb i)) = t • eb i
    rw [← S4StereographicTransitionPositive.actual_chart_transition.1]
    exact RoundS4CyclicGeometry.chartZero_inverse (t • eb i)
  have hNormal (i : Fin 4) (hi : 2 ≤ i.val) :
      (fun t : ℝ => chart (t • eb i)) =ᶠ[𝓝 0]
        (fun t : ℝ => (Real.sin t / (1 + Real.cos t)) • eb i) :=
    normal_chart_line hOpen hOrigin hModel (fun x hx => congrArg Subtype.val (hLeft x hx)) i hi
  have hDetOrigin : 0 < (fderiv ℝ chart (0 : E4)).det :=
    det_positive_at_origin (derivative_at_origin hDiff hTang hNormal)
  have hNe (x : E4) (hx : r x < ε) : (fderiv ℝ chart x).det ≠ 0 := by
    have hNonneg : 0 ≤ r x := Real.sqrt_nonneg _
    have hcos := Real.cos_pos_of_mem_Ioo (show r x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨(by linarith [Real.pi_pos]), hx.trans hπ⟩)
    have hsinc := sinc_positive hNonneg (hx.trans hπ)
    have hPos : 0 < tangential x * Real.sinc (r x) := by
      change 0 < (Real.cos (r x))^2 * (S4StereographicMetric.conformalFactor (emb (base x)))^2 *
        Real.sinc (r x)
      exact mul_pos (mul_pos (pow_pos hcos 2)
        (pow_pos (S4StereographicMetric.conformalFactor_positive _) 2)) hsinc
    intro he
    have hAbs := (hJac x hx).2.2
    rw [he, abs_zero, mul_zero] at hAbs
    exact hPos.ne' hAbs.symm
  intro x hx
  have hDetPos := det_positive_on hOpen hSmooth hDetOrigin hNe x hx
  obtain ⟨hGramDet, hSqrt, hAbs⟩ := hJac x hx
  exact ⟨hGramDet, hSqrt, hAbs, hDetPos, by rwa [abs_of_pos hDetPos] at hAbs⟩

run_cmd recordBoundary "SAME_TUBE_SIGNED_AND_ABSOLUTE_JACOBIAN"

end KnotHolonomy.ProofExecution20261113.OriginalTubeChartHasItsPositiveOrientedJacobian
