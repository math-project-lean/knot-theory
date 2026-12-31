import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4FixedSurfaceNormalHeatLocalization

open Filter MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology BigOperators

private theorem le_arcsin_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ Real.arcsin x := by
  have harc0 : 0 ≤ Real.arcsin x := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hx0
  calc
    x = Real.sin (Real.arcsin x) := (Real.sin_arcsin (by linarith) hx1).symm
    _ ≤ Real.arcsin x := Real.sin_le harc0

private theorem exp_neg_div_le_cube {K t : ℝ} (hK : 0 < K) (ht : 0 < t) :
    Real.exp (-K / t) ≤ 27 * t ^ 3 / K ^ 3 := by
  have h1 : K / (3 * t) ≤ Real.exp (K / (3 * t)) := by
    linarith [Real.add_one_le_exp (K / (3 * t))]
  have h3 : (K / (3 * t)) ^ 3 ≤ Real.exp (K / t) := by
    calc
      (K / (3 * t)) ^ 3 ≤ Real.exp (K / (3 * t)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      _ = Real.exp ((3 : ℕ) * (K / (3 * t))) := (Real.exp_nat_mul _ 3).symm
      _ = Real.exp (K / t) := by
        congr 1
        push_cast
        have htne : t ≠ 0 := ht.ne'
        field_simp [htne]
  have hpos : 0 < (K / (3 * t)) ^ 3 := by positivity
  calc
    Real.exp (-K / t) = (Real.exp (K / t))⁻¹ := by rw [neg_div, Real.exp_neg]
    _ ≤ ((K / (3 * t)) ^ 3)⁻¹ := inv_anti₀ hpos h3
    _ = 27 * t ^ 3 / K ^ 3 := by
      have hKne : K ≠ 0 := hK.ne'
      have htne : t ≠ 0 := ht.ne'
      field_simp [hKne, htne]
      ring

private theorem integrable_gaussian_prod {b : ℝ} (hb : 0 < b) :
    Integrable (fun w : ℝ × ℝ => Real.exp (-(b * (w.1 ^ 2 + w.2 ^ 2))))
      (volume : Measure (ℝ × ℝ)) := by
  have h1 : Integrable (fun u : ℝ => Real.exp (-b * u ^ 2)) (volume : Measure ℝ) :=
    integrable_exp_neg_mul_sq hb
  have h2 : Integrable (fun w : ℝ × ℝ => Real.exp (-b * w.1 ^ 2) * Real.exp (-b * w.2 ^ 2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    h1.mul_prod h1
  refine h2.congr (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

private theorem gaussian_integral_prod {b : ℝ} (hb : 0 < b) :
    (∫ w : ℝ × ℝ, Real.exp (-(b * (w.1 ^ 2 + w.2 ^ 2))) ∂(volume : Measure (ℝ × ℝ))) =
      Real.pi / b := by
  have heq : (fun w : ℝ × ℝ => Real.exp (-(b * (w.1 ^ 2 + w.2 ^ 2)))) =
      (fun w : ℝ × ℝ => Real.exp (-b * w.1 ^ 2) * Real.exp (-b * w.2 ^ 2)) := by
    funext w
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  change (∫ w : ℝ × ℝ, Real.exp (-b * w.1 ^ 2) * Real.exp (-b * w.2 ^ 2)
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) = Real.pi / b
  rw [integral_prod_mul (f := fun u : ℝ => Real.exp (-b * u ^ 2))
      (g := fun v : ℝ => Real.exp (-b * v ^ 2)),
    integral_gaussian b, Real.mul_self_sqrt (div_pos Real.pi_pos hb).le]

private theorem integral_prod_comp_scale {g : ℝ × ℝ → ℂ} {u : ℝ} (hu : 0 < u)
    (hg : Integrable g (volume : Measure (ℝ × ℝ)))
    (hgu : Integrable (fun w : ℝ × ℝ => g (u * w.1, u * w.2)) (volume : Measure (ℝ × ℝ))) :
    (∫ w : ℝ × ℝ, g (u * w.1, u * w.2) ∂(volume : Measure (ℝ × ℝ))) =
      ((u ^ 2 : ℝ)⁻¹ : ℂ) * ∫ z : ℝ × ℝ, g z ∂(volume : Measure (ℝ × ℝ)) := by
  change (∫ w : ℝ × ℝ, g (u * w.1, u * w.2)
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) = _
  rw [integral_prod _ hgu]
  have hinner : ∀ w₁ : ℝ,
      (∫ w₂ : ℝ, g (u * w₁, u * w₂)) = |u⁻¹| • ∫ z₂ : ℝ, g (u * w₁, z₂) :=
    fun w₁ => Measure.integral_comp_mul_left (fun z₂ => g (u * w₁, z₂)) u
  simp_rw [hinner, integral_smul]
  rw [Measure.integral_comp_mul_left (fun z₁ => ∫ z₂ : ℝ, g (z₁, z₂)) u]
  rw [← integral_prod g hg]
  have hune : u ≠ 0 := hu.ne'
  rw [abs_of_pos (inv_pos.mpr hu), smul_smul,
    show u⁻¹ * u⁻¹ = (u ^ 2)⁻¹ by field_simp [hune], Complex.real_smul, Complex.ofReal_inv]
  rfl

theorem round_inverse_rotation_chord :
  ∀ (θ : ℝ) (p : RoundS4CyclicGeometry.S4),
    ‖(p : RoundS4CyclicGeometry.E5) -
        (RoundS4CyclicGeometry.sphereRotate (-θ) p : RoundS4CyclicGeometry.E5)‖ ^ 2 =
      4 * Real.sin (θ / 2) ^ 2 * ((p.1 3) ^ 2 + (p.1 4) ^ 2) := by
  intro θ p
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith
  have hsc := Real.sin_sq_add_cos_sq θ
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_zero,
    PiLp.sub_apply, RoundS4CyclicGeometry.sphereRotate, RoundS4CyclicGeometry.ambientRotate,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Real.cos_neg, Real.sin_neg]
  norm_num
  linear_combination
    ((p.1 3) ^ 2 + (p.1 4) ^ 2) * hsc - 2 * ((p.1 3) ^ 2 + (p.1 4) ^ 2) * hcos

theorem round_off_axis_heat_tail :
  letI : MeasurableSpace RoundS4CyclicGeometry.S4 := S4RoundVolume.borelMeasurableSpace;
  ∀ θ δ : ℝ, Real.sin (θ / 2) ≠ 0 → 0 < δ →
    ∀ a : RoundS4CyclicGeometry.S4 → ℂ,
      Measurable a → (∃ M : ℝ, 0 ≤ M ∧ ∀ p, ‖a p‖ ≤ M) →
      Tendsto (fun t : ℝ =>
        (((t : ℂ) ^ 2)⁻¹) * ∫ p,
          (if δ ^ 2 ≤ (p.1 3) ^ 2 + (p.1 4) ^ 2 then
            (Real.exp (-(4 * (Real.arcsin
              (‖(p : RoundS4CyclicGeometry.E5) -
                (RoundS4CyclicGeometry.sphereRotate (-θ) p : RoundS4CyclicGeometry.E5)‖ / 2)) ^ 2) /
                  (4 * t)) : ℂ) * a p
            else 0) ∂S4RoundVolume.roundVolume)
        (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  let : MeasurableSpace RoundS4CyclicGeometry.S4 := S4RoundVolume.borelMeasurableSpace
  intro θ δ hsin hδ a _ha ⟨M, hM, ha_bound⟩
  have : IsFiniteMeasure S4RoundVolume.roundVolume :=
    S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  let K : ℝ := Real.sin (θ / 2) ^ 2 * δ ^ 2
  have hK : 0 < K := mul_pos (sq_pos_of_ne_zero hsin) (sq_pos_of_ne_zero hδ.ne')
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim_rhs : Tendsto
      (fun t : ℝ => 27 / K ^ 3 * M * S4RoundVolume.roundVolume.real Set.univ * t)
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using
      ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).const_mul
        (27 / K ^ 3 * M * S4RoundVolume.roundVolume.real Set.univ)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim_rhs
  refine eventually_of_mem self_mem_nhdsWithin fun t ht => ?_
  dsimp only
  have htpos : 0 < t := ht
  have hpt : ∀ p : RoundS4CyclicGeometry.S4,
      ‖if δ ^ 2 ≤ (p.1 3) ^ 2 + (p.1 4) ^ 2 then
          (Real.exp (-(4 * (Real.arcsin
            (‖(p : RoundS4CyclicGeometry.E5) -
              (RoundS4CyclicGeometry.sphereRotate (-θ) p : RoundS4CyclicGeometry.E5)‖ / 2)) ^ 2) /
                (4 * t)) : ℂ) * a p
        else 0‖ ≤ Real.exp (-K / t) * M := by
    intro p
    by_cases hp : δ ^ 2 ≤ (p.1 3) ^ 2 + (p.1 4) ^ 2
    · simp only [hp, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      let c : ℝ := ‖(p : RoundS4CyclicGeometry.E5) -
        (RoundS4CyclicGeometry.sphereRotate (-θ) p : RoundS4CyclicGeometry.E5)‖ / 2
      have hc0 : 0 ≤ c := div_nonneg (norm_nonneg _) (by norm_num)
      have hc1 : c ≤ 1 := by
        have hp1 : ‖(p : RoundS4CyclicGeometry.E5)‖ = 1 :=
          mem_sphere_zero_iff_norm.mp p.2
        have hq1 : ‖(RoundS4CyclicGeometry.sphereRotate (-θ) p : RoundS4CyclicGeometry.E5)‖ = 1 :=
          mem_sphere_zero_iff_norm.mp (RoundS4CyclicGeometry.sphereRotate (-θ) p).2
        have hsub : ‖(p : RoundS4CyclicGeometry.E5) -
            (RoundS4CyclicGeometry.sphereRotate (-θ) p : RoundS4CyclicGeometry.E5)‖ ≤ 2 := by
          calc
            ‖(p : RoundS4CyclicGeometry.E5) -
                (RoundS4CyclicGeometry.sphereRotate (-θ) p : RoundS4CyclicGeometry.E5)‖
                ≤ ‖(p : RoundS4CyclicGeometry.E5)‖ +
                  ‖(RoundS4CyclicGeometry.sphereRotate (-θ) p : RoundS4CyclicGeometry.E5)‖ :=
              norm_sub_le _ _
            _ = 2 := by rw [hp1, hq1]; norm_num
        dsimp only [c]
        linarith
      have hcarc : c ≤ Real.arcsin c := le_arcsin_of_mem_Icc hc0 hc1
      have hcsq : c ^ 2 = Real.sin (θ / 2) ^ 2 * ((p.1 3) ^ 2 + (p.1 4) ^ 2) := by
        dsimp only [c]
        rw [div_pow, round_inverse_rotation_chord θ p]
        ring
      have hK_le : K ≤ (Real.arcsin c) ^ 2 := by
        calc
          K = Real.sin (θ / 2) ^ 2 * δ ^ 2 := rfl
          _ ≤ Real.sin (θ / 2) ^ 2 * ((p.1 3) ^ 2 + (p.1 4) ^ 2) :=
            mul_le_mul_of_nonneg_left hp (sq_nonneg _)
          _ = c ^ 2 := hcsq.symm
          _ ≤ (Real.arcsin c) ^ 2 := pow_le_pow_left₀ hc0 hcarc 2
      have hexp : Real.exp (-(4 * (Real.arcsin c) ^ 2) / (4 * t)) ≤ Real.exp (-K / t) := by
        apply Real.exp_le_exp.mpr
        have heq : -(4 * (Real.arcsin c) ^ 2) / (4 * t) = -(Real.arcsin c) ^ 2 / t := by
          have htne : t ≠ 0 := htpos.ne'
          field_simp [htne]
        rw [heq]
        exact div_le_div_of_nonneg_right (neg_le_neg hK_le) htpos.le
      exact mul_le_mul hexp (ha_bound p) (norm_nonneg _) (Real.exp_pos _).le
    · simp only [hp, ↓reduceIte, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le hM
  have hint : ‖∫ p,
      (if δ ^ 2 ≤ (p.1 3) ^ 2 + (p.1 4) ^ 2 then
        (Real.exp (-(4 * (Real.arcsin
          (‖(p : RoundS4CyclicGeometry.E5) -
            (RoundS4CyclicGeometry.sphereRotate (-θ) p : RoundS4CyclicGeometry.E5)‖ / 2)) ^ 2) /
              (4 * t)) : ℂ) * a p
        else 0) ∂S4RoundVolume.roundVolume‖ ≤
      Real.exp (-K / t) * M * S4RoundVolume.roundVolume.real Set.univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall hpt)
  have hpref : ‖((t : ℂ) ^ 2)⁻¹‖ = (t ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg htpos.le]
  rw [norm_mul, hpref]
  have hmeas_nn : 0 ≤ S4RoundVolume.roundVolume.real Set.univ := by
    rw [Measure.real]
    exact ENNReal.toReal_nonneg
  have hexp_cube := exp_neg_div_le_cube hK htpos
  calc
    (t ^ 2)⁻¹ * ‖∫ p,
        (if δ ^ 2 ≤ (p.1 3) ^ 2 + (p.1 4) ^ 2 then
          (Real.exp (-(4 * (Real.arcsin
            (‖(p : RoundS4CyclicGeometry.E5) -
              (RoundS4CyclicGeometry.sphereRotate (-θ) p : RoundS4CyclicGeometry.E5)‖ / 2)) ^ 2) /
                (4 * t)) : ℂ) * a p
          else 0) ∂S4RoundVolume.roundVolume‖
        ≤ (t ^ 2)⁻¹ * (Real.exp (-K / t) * M * S4RoundVolume.roundVolume.real Set.univ) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    _ ≤ (t ^ 2)⁻¹ * (27 * t ^ 3 / K ^ 3 * M * S4RoundVolume.roundVolume.real Set.univ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hmeas_nn
      exact mul_le_mul_of_nonneg_right hexp_cube hM
    _ = 27 / K ^ 3 * M * S4RoundVolume.roundVolume.real Set.univ * t := by
      have htne : t ≠ 0 := htpos.ne'
      have hKne : K ≠ 0 := hK.ne'
      field_simp [htne, hKne]

theorem round_normal_gaussian_scaling.{u} :
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ],
    ∀ θ ε : ℝ, Real.sin (θ / 2) ≠ 0 → 0 < ε → ε < Real.pi / 2 →
    let W := ℝ × ℝ;
  let r := fun (z : W) => Real.sqrt (z.1 ^ 2 + z.2 ^ 2);
  let s := Real.sin (θ / 2);
  let phase := fun (z : W) => 4 * (Real.arcsin (|s| * Real.sin (r z))) ^ 2;
    let weighted := fun (t : ℝ) (a : X × W → ℂ) =>
    ∫ x, (if r x.2 < ε then (Real.exp (- phase x.2 / (4 * t)) : ℂ) * a x else 0)
        ∂(μ.prod (volume : Measure W));
    ∀ a : X × W → ℂ, (Measurable a ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖a x‖ ≤ M) ∧
    (∀ x : X, ContinuousAt (fun z : W => a (x, z)) (0 : W))) →
      Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * weighted t a)
        (𝓝[Set.Ioi 0] 0)
        (𝓝 (((Real.pi / s ^ 2 : ℝ) : ℂ) * ∫ x, a (x, (0 : W)) ∂μ)) := by
  intro X _ μ _ θ ε hs hε0 hεpi W r s phase weighted a ⟨ha_meas, ⟨M, hM, ha_bound⟩, ha_cont⟩
  let c : ℝ := (4 / Real.pi ^ 2) * s ^ 2
  have hc : 0 < c := mul_pos (div_pos (by norm_num) (sq_pos_of_ne_zero Real.pi_ne_zero))
    (sq_pos_of_ne_zero hs)
  have hr_cont : Continuous r :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hphase_cont : Continuous phase :=
    continuous_const.mul
      ((Real.continuous_arcsin.comp (continuous_const.mul (Real.continuous_sin.comp hr_cont))).pow 2)
  have hphase_lb : ∀ z : W, r z < ε → 4 * c * (z.1 ^ 2 + z.2 ^ 2) ≤ phase z := by
    intro z hz
    have hrz0 : 0 ≤ r z := Real.sqrt_nonneg _
    have hrz_le : r z ≤ Real.pi / 2 := (hz.trans hεpi).le
    have hjordan : 2 / Real.pi * r z ≤ Real.sin (r z) := Real.mul_le_sin hrz0 hrz_le
    have hsin_nn : 0 ≤ Real.sin (r z) :=
      le_trans (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) hrz0) hjordan
    have hs_le1 : |s| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    have hprod_nn : 0 ≤ |s| * Real.sin (r z) := mul_nonneg (abs_nonneg s) hsin_nn
    have hprod_le1 : |s| * Real.sin (r z) ≤ 1 := by
      calc
        |s| * Real.sin (r z) ≤ 1 * 1 :=
          mul_le_mul hs_le1 (Real.sin_le_one _) hsin_nn zero_le_one
        _ = 1 := one_mul 1
    have hlin : 2 / Real.pi * |s| * r z ≤ Real.arcsin (|s| * Real.sin (r z)) := by
      calc
        2 / Real.pi * |s| * r z = |s| * (2 / Real.pi * r z) := by ring
        _ ≤ |s| * Real.sin (r z) := mul_le_mul_of_nonneg_left hjordan (abs_nonneg s)
        _ ≤ Real.arcsin (|s| * Real.sin (r z)) := le_arcsin_of_mem_Icc hprod_nn hprod_le1
    have hlin_nn : 0 ≤ 2 / Real.pi * |s| * r z :=
      mul_nonneg (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) (abs_nonneg s)) hrz0
    have hsq : (2 / Real.pi * |s| * r z) ^ 2 ≤ (Real.arcsin (|s| * Real.sin (r z))) ^ 2 :=
      pow_le_pow_left₀ hlin_nn hlin 2
    have hsq_eq : (2 / Real.pi * |s| * r z) ^ 2 = c * (z.1 ^ 2 + z.2 ^ 2) := by
      dsimp only [c, r]
      rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      ring
    rw [hsq_eq] at hsq
    dsimp only [phase]
    linarith
  let F_orig : ℝ → X × W → ℂ := fun t p =>
    if r p.2 < ε then (Real.exp (-phase p.2 / (4 * t)) : ℂ) * a p else 0
  let F : ℝ → X × W → ℂ := fun t p =>
    F_orig t (p.1, (Real.sqrt t * p.2.1, Real.sqrt t * p.2.2))
  let domW : W → ℝ := fun w => M * Real.exp (-(c * (w.1 ^ 2 + w.2 ^ 2)))
  let dom : X × W → ℝ := fun p => domW p.2
  have hF_orig_meas : ∀ t : ℝ, Measurable (F_orig t) := by
    intro t
    have hset : MeasurableSet {p : X × W | r p.2 < ε} :=
      measurableSet_lt (hr_cont.measurable.comp measurable_snd) measurable_const
    have hbody : Measurable fun p : X × W => (Real.exp (-phase p.2 / (4 * t)) : ℂ) * a p :=
      ((Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (hphase_cont.neg.div_const (4 * t)))).measurable.comp
        measurable_snd).mul ha_meas
    exact Measurable.ite hset hbody measurable_const
  have hF_meas : ∀ t : ℝ, Measurable (F t) := by
    intro t
    have hscale : Measurable fun p : X × W => (p.1, (Real.sqrt t * p.2.1, Real.sqrt t * p.2.2)) :=
      measurable_fst.prodMk
        (((continuous_const.mul continuous_fst).prodMk
            (continuous_const.mul continuous_snd)).measurable.comp measurable_snd)
    exact (hF_orig_meas t).comp hscale
  have hF_orig_bound : ∀ t : ℝ, 0 < t → ∀ p : X × W,
      ‖F_orig t p‖ ≤ M * Real.exp (-((c / t) * (p.2.1 ^ 2 + p.2.2 ^ 2))) := by
    intro t ht p
    dsimp only [F_orig]
    by_cases hp : r p.2 < ε
    · simp only [hp, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hlb := hphase_lb p.2 hp
      have hexp : Real.exp (-phase p.2 / (4 * t)) ≤ Real.exp (-((c / t) * (p.2.1 ^ 2 + p.2.2 ^ 2))) := by
        apply Real.exp_le_exp.mpr
        have hrhs : -((c / t) * (p.2.1 ^ 2 + p.2.2 ^ 2)) = -(4 * c * (p.2.1 ^ 2 + p.2.2 ^ 2)) / (4 * t) := by
          have htne : t ≠ 0 := ht.ne'
          field_simp [htne]
        rw [hrhs]
        exact div_le_div_of_nonneg_right (neg_le_neg hlb) (by positivity)
      calc
        Real.exp (-phase p.2 / (4 * t)) * ‖a p‖
            ≤ Real.exp (-((c / t) * (p.2.1 ^ 2 + p.2.2 ^ 2))) * M :=
          mul_le_mul hexp (ha_bound p) (norm_nonneg _) (Real.exp_pos _).le
        _ = M * Real.exp (-((c / t) * (p.2.1 ^ 2 + p.2.2 ^ 2))) := mul_comm _ _
    · simp only [hp, ↓reduceIte, norm_zero]
      exact mul_nonneg hM (Real.exp_pos _).le
  have hF_bound : ∀ t : ℝ, 0 < t → ∀ p : X × W, ‖F t p‖ ≤ dom p := by
    intro t ht p
    have h := hF_orig_bound t ht (p.1, (Real.sqrt t * p.2.1, Real.sqrt t * p.2.2))
    have hsq : (c / t) * ((Real.sqrt t * p.2.1) ^ 2 + (Real.sqrt t * p.2.2) ^ 2) =
        c * (p.2.1 ^ 2 + p.2.2 ^ 2) := by
      have hst : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
      have htne : t ≠ 0 := ht.ne'
      calc
        (c / t) * ((Real.sqrt t * p.2.1) ^ 2 + (Real.sqrt t * p.2.2) ^ 2)
            = (c / t) * ((Real.sqrt t) ^ 2 * (p.2.1 ^ 2 + p.2.2 ^ 2)) := by ring
        _ = (c / t) * (t * (p.2.1 ^ 2 + p.2.2 ^ 2)) := by rw [hst]
        _ = c * (p.2.1 ^ 2 + p.2.2 ^ 2) := by field_simp [htne]
    simpa only [F, dom, domW, hsq] using h
  have hdomW_int : Integrable domW (volume : Measure W) :=
    (integrable_gaussian_prod hc).const_mul M
  have hdom_int : Integrable dom (μ.prod (volume : Measure W)) :=
    hdomW_int.comp_snd μ
  have hscaled_eq : ∀ t : ℝ, 0 < t →
      (t : ℂ)⁻¹ * weighted t a = ∫ p, F t p ∂(μ.prod (volume : Measure W)) := by
    intro t ht
    have hdom_origW : Integrable (fun w : W => M * Real.exp (-((c / t) * (w.1 ^ 2 + w.2 ^ 2))))
        (volume : Measure W) :=
      (integrable_gaussian_prod (div_pos hc ht)).const_mul M
    have hF_orig_int : Integrable (F_orig t) (μ.prod (volume : Measure W)) :=
      (hdom_origW.comp_snd μ).mono' (hF_orig_meas t).aestronglyMeasurable
        (Eventually.of_forall (hF_orig_bound t ht))
    have hF_int : Integrable (F t) (μ.prod (volume : Measure W)) :=
      hdom_int.mono' (hF_meas t).aestronglyMeasurable (Eventually.of_forall (hF_bound t ht))
    change (t : ℂ)⁻¹ * (∫ p, F_orig t p ∂(μ.prod (volume : Measure W))) =
      ∫ p, F t p ∂(μ.prod (volume : Measure W))
    rw [integral_prod _ hF_orig_int, integral_prod _ hF_int, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hg_int : Integrable (fun z : W => F_orig t (x, z)) (volume : Measure W) :=
      hdom_origW.mono' ((hF_orig_meas t).comp measurable_prodMk_left).aestronglyMeasurable
        (Eventually.of_forall fun z => hF_orig_bound t ht (x, z))
    have hgu_int : Integrable (fun w : W => F_orig t (x, (Real.sqrt t * w.1, Real.sqrt t * w.2)))
        (volume : Measure W) :=
      hdomW_int.mono' ((hF_meas t).comp measurable_prodMk_left).aestronglyMeasurable
        (Eventually.of_forall fun w => hF_bound t ht (x, w))
    have hsc := integral_prod_comp_scale (Real.sqrt_pos.mpr ht) hg_int hgu_int
    rw [Real.sq_sqrt ht.le] at hsc
    exact hsc.symm
  let G : X × W → ℂ := fun p =>
    ((Real.exp (-(s ^ 2 * (p.2.1 ^ 2 + p.2.2 ^ 2))) : ℝ) : ℂ) * a (p.1, (0 : W))
  have hpointwise : ∀ p : X × W, Tendsto (fun t : ℝ => F t p) (𝓝[Set.Ioi 0] 0) (𝓝 (G p)) := by
    intro ⟨x, w⟩
    have hsqrt0 : Tendsto Real.sqrt (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hsqrt_pos_tendsto : Tendsto Real.sqrt (𝓝[Set.Ioi 0] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsqrt0
        (eventually_of_mem self_mem_nhdsWithin fun t ht => Real.sqrt_pos.mpr ht)
    have hrt_eq : ∀ t : ℝ, 0 < t →
        r (Real.sqrt t * w.1, Real.sqrt t * w.2) = r w * Real.sqrt t := by
      intro t _ht
      change Real.sqrt ((Real.sqrt t * w.1) ^ 2 + (Real.sqrt t * w.2) ^ 2) =
        Real.sqrt (w.1 ^ 2 + w.2 ^ 2) * Real.sqrt t
      rw [show (Real.sqrt t * w.1) ^ 2 + (Real.sqrt t * w.2) ^ 2 =
          (w.1 ^ 2 + w.2 ^ 2) * (Real.sqrt t) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.sqrt_nonneg t)]
    have hlt_ev : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, r (Real.sqrt t * w.1, Real.sqrt t * w.2) < ε := by
      have hrt0 : Tendsto (fun t : ℝ => r w * Real.sqrt t) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
        simpa only [mul_zero] using hsqrt0.const_mul (r w)
      filter_upwards [self_mem_nhdsWithin, hrt0 (Iio_mem_nhds hε0)] with t ht hlt
      rw [hrt_eq t ht]
      exact hlt
    let g : ℝ → ℝ := fun u => Real.arcsin (|s| * Real.sin (r w * u))
    have hg_deriv : HasDerivAt g (|s| * r w) 0 := by
      have h1 : HasDerivAt (fun u : ℝ => r w * u) (r w) 0 := hasDerivAt_const_mul (r w)
      have h2 : HasDerivAt (fun u : ℝ => Real.sin (r w * u)) (r w) 0 := by
        simpa only [Function.comp_def, mul_zero, Real.cos_zero, one_mul] using
          (Real.hasDerivAt_sin (r w * 0)).comp (0 : ℝ) h1
      have h3 : HasDerivAt (fun u : ℝ => |s| * Real.sin (r w * u)) (|s| * r w) 0 :=
        h2.const_mul |s|
      have harc : HasDerivAt Real.arcsin
          (1 / Real.sqrt (1 - (|s| * Real.sin (r w * 0)) ^ 2)) (|s| * Real.sin (r w * 0)) := by
        apply Real.hasDerivAt_arcsin
        · simp
        · simp
      simpa only [g, Function.comp_def, mul_zero, Real.sin_zero, zero_pow two_ne_zero, sub_zero,
        Real.sqrt_one, div_one, one_mul] using harc.comp (0 : ℝ) h3
    have hslope : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹ • (g (0 + Real.sqrt t) - g 0))
        (𝓝[Set.Ioi 0] 0) (𝓝 (|s| * r w)) :=
      hg_deriv.tendsto_slope_zero_right.comp hsqrt_pos_tendsto
    have hexp_lim : Tendsto
        (fun t : ℝ => (Real.exp (-phase (Real.sqrt t * w.1, Real.sqrt t * w.2) / (4 * t)) : ℂ))
        (𝓝[Set.Ioi 0] 0)
        (𝓝 ((Real.exp (-(s ^ 2 * (w.1 ^ 2 + w.2 ^ 2))) : ℝ) : ℂ)) := by
      have hlim_val : -((|s| * r w) ^ 2) = -(s ^ 2 * (w.1 ^ 2 + w.2 ^ 2)) := by
        dsimp only [r]
        rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      have hbase : Tendsto
          (fun t : ℝ =>
            ((Real.exp (-(((Real.sqrt t)⁻¹ • (g (0 + Real.sqrt t) - g 0)) ^ 2)) : ℝ) : ℂ))
          (𝓝[Set.Ioi 0] 0)
          (𝓝 ((Real.exp (-(s ^ 2 * (w.1 ^ 2 + w.2 ^ 2))) : ℝ) : ℂ)) := by
        rw [← hlim_val]
        exact (Complex.continuous_ofReal.tendsto _).comp
          ((Real.continuous_exp.tendsto _).comp (hslope.pow 2).neg)
      refine hbase.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hg0 : g 0 = 0 := by simp [g]
      have hsqt : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
      have htne : t ≠ 0 := ht.ne'
      congr 2
      simp only [phase, hrt_eq t ht, zero_add, hg0, sub_zero, smul_eq_mul, g]
      rw [mul_pow, inv_pow, hsqt]
      field_simp [htne]
    have hpt_w : Tendsto (fun t : ℝ => (Real.sqrt t * w.1, Real.sqrt t * w.2))
        (𝓝[Set.Ioi 0] 0) (𝓝 (0 : W)) := by
      change Tendsto (fun t : ℝ => (Real.sqrt t * w.1, Real.sqrt t * w.2))
        (𝓝[Set.Ioi 0] 0) (𝓝 ((0 : ℝ), (0 : ℝ)))
      simpa only [zero_mul] using (hsqrt0.mul_const w.1).prodMk_nhds (hsqrt0.mul_const w.2)
    have ha_lim : Tendsto (fun t : ℝ => a (x, (Real.sqrt t * w.1, Real.sqrt t * w.2)))
        (𝓝[Set.Ioi 0] 0) (𝓝 (a (x, (0 : W)))) :=
      (ha_cont x).tendsto.comp hpt_w
    have hprod_lim := hexp_lim.mul ha_lim
    refine hprod_lim.congr' ?_
    filter_upwards [hlt_ev] with t hlt
    simp only [F, F_orig, hlt, ↓reduceIte]
  have hdct : Tendsto (fun t : ℝ => ∫ p, F t p ∂(μ.prod (volume : Measure W)))
      (𝓝[Set.Ioi 0] 0) (𝓝 (∫ p, G p ∂(μ.prod (volume : Measure W)))) :=
    tendsto_integral_filter_of_dominated_convergence dom
      (Eventually.of_forall fun t => (hF_meas t).aestronglyMeasurable)
      (eventually_of_mem self_mem_nhdsWithin fun t ht => Eventually.of_forall (hF_bound t ht))
      hdom_int
      (Eventually.of_forall hpointwise)
  have hG_int :
      (∫ p, G p ∂(μ.prod (volume : Measure W))) =
        ((Real.pi / s ^ 2 : ℝ) : ℂ) * ∫ x, a (x, (0 : W)) ∂μ := by
    have hcomm :
        (∫ p, G p ∂(μ.prod (volume : Measure W))) =
          ∫ p, a (p.1, (0 : W)) *
            ((Real.exp (-(s ^ 2 * (p.2.1 ^ 2 + p.2.2 ^ 2))) : ℝ) : ℂ)
              ∂(μ.prod (volume : Measure W)) :=
      integral_congr_ae (Eventually.of_forall fun p => mul_comm _ _)
    rw [hcomm,
      integral_prod_mul (f := fun x : X => a (x, (0 : W)))
        (g := fun w : W => ((Real.exp (-(s ^ 2 * (w.1 ^ 2 + w.2 ^ 2))) : ℝ) : ℂ)),
      integral_complex_ofReal (f := fun y : W => Real.exp (-(s ^ 2 * (y.1 ^ 2 + y.2 ^ 2)))),
      gaussian_integral_prod (sq_pos_of_ne_zero hs), mul_comm]
  rw [hG_int] at hdct
  refine hdct.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hscaled_eq t ht).symm

theorem round_nonidentity_fixed_surface_coefficient.{u} :
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ],
    ∀ (θ ε : ℝ) (ell N : ℕ), Real.sin (θ / 2) ≠ 0 → 0 < ε →
      ε < Real.pi / 2 → 1 ≤ N →
    let W := ℝ × ℝ;
  let r := fun (z : W) => Real.sqrt (z.1 ^ 2 + z.2 ^ 2);
  let s := Real.sin (θ / 2);
  let phase := fun (z : W) => 4 * (Real.arcsin (|s| * Real.sin (r z))) ^ 2;
    let weighted := fun (t : ℝ) (a : X × W → ℂ) =>
    ∫ x, (if r x.2 < ε then (Real.exp (- phase x.2 / (4 * t)) : ℂ) * a x else 0)
        ∂(μ.prod (volume : Measure W));
    ∀ (A : ℕ → X × W → ℂ) (F : X → ℂ) (m : ℤ)
      (remainder : ℝ → ℂ),
      (∀ j, let a := A j; Measurable a ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖a x‖ ≤ M) ∧
    (∀ x : X, ContinuousAt (fun z : W => a (x, z)) (0 : W))) →
      Integrable F μ →
      (Complex.I / (2 * (Real.pi : ℂ))) * (∫ x, F x ∂μ) = (m : ℂ) →
      (∀ x, A 1 (x, (0 : W)) = (4 * (s : ℂ)) *
        (Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) -
          Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))) * F x) →
      Tendsto remainder (𝓝[Set.Ioi 0] 0) (𝓝 0) →
      Tendsto (fun t : ℝ => remainder t + ∑ j ∈ Finset.Icc 1 N,
        (t : ℂ) ^ j / ((4 * (Real.pi : ℂ)) ^ 2 * (t : ℂ) ^ 2) * weighted t (A j))
        (𝓝[Set.Ioi 0] 0)
        (𝓝 (-(m : ℂ) * (Real.sin ((ell : ℝ) * θ) : ℂ) / (s : ℂ))) := by
  intro X _ μ _ θ ε ell N hs hε0 hεpi hN W r s phase weighted A F m remainder hA _hF_int hm hA1 hrem
  let L1 : ℂ := ((4 * (Real.pi : ℂ)) ^ 2)⁻¹ * (((Real.pi / s ^ 2 : ℝ) : ℂ) * ∫ x, A 1 (x, (0 : W)) ∂μ)
  let L : ℕ → ℂ := fun j => if j = 1 then L1 else 0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hterm : ∀ j ∈ Finset.Icc 1 N,
      Tendsto (fun t : ℝ =>
        (t : ℂ) ^ j / ((4 * (Real.pi : ℂ)) ^ 2 * (t : ℂ) ^ 2) * weighted t (A j))
        (𝓝[Set.Ioi 0] 0) (𝓝 (L j)) := by
    intro j hj
    have hj_ge1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hscale : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * weighted t (A j))
        (𝓝[Set.Ioi 0] 0)
        (𝓝 (((Real.pi / s ^ 2 : ℝ) : ℂ) * ∫ x, A j (x, (0 : W)) ∂μ)) :=
      round_normal_gaussian_scaling X μ θ ε hs hε0 hεpi (A j) (hA j)
    have hrewrite : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0,
        ((4 * (Real.pi : ℂ)) ^ 2)⁻¹ * (t : ℂ) ^ (j - 1) * ((t : ℂ)⁻¹ * weighted t (A j)) =
          (t : ℂ) ^ j / ((4 * (Real.pi : ℂ)) ^ 2 * (t : ℂ) ^ 2) * weighted t (A j) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hpow : (t : ℂ) ^ j = (t : ℂ) ^ (j - 1) * (t : ℂ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hj_ge1, pow_succ]
      rw [hpow]
      field_simp [htC, hpi]
    by_cases hj1 : j = 1
    · subst hj1
      have hlim1 : Tendsto (fun t : ℝ =>
          ((4 * (Real.pi : ℂ)) ^ 2)⁻¹ * (t : ℂ) ^ (1 - 1) * ((t : ℂ)⁻¹ * weighted t (A 1)))
          (𝓝[Set.Ioi 0] 0) (𝓝 (L 1)) := by
        simpa only [Nat.sub_self, pow_zero, mul_one, L, L1, ↓reduceIte] using
          hscale.const_mul ((4 * (Real.pi : ℂ)) ^ 2)⁻¹
      exact hlim1.congr' hrewrite
    · have hsub_ne : j - 1 ≠ 0 := by omega
      have ht0 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
        simpa only [Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have htpow : Tendsto (fun t : ℝ => (t : ℂ) ^ (j - 1)) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
        simpa only [zero_pow hsub_ne] using ht0.pow (j - 1)
      have hlim0 : Tendsto (fun t : ℝ =>
          ((4 * (Real.pi : ℂ)) ^ 2)⁻¹ * (t : ℂ) ^ (j - 1) * ((t : ℂ)⁻¹ * weighted t (A j)))
          (𝓝[Set.Ioi 0] 0) (𝓝 (L j)) := by
        simpa only [mul_zero, zero_mul, L, hj1, ↓reduceIte] using
          (htpow.const_mul ((4 * (Real.pi : ℂ)) ^ 2)⁻¹).mul hscale
      exact hlim0.congr' hrewrite
  have hsum : Tendsto (fun t : ℝ => ∑ j ∈ Finset.Icc 1 N,
      (t : ℂ) ^ j / ((4 * (Real.pi : ℂ)) ^ 2 * (t : ℂ) ^ 2) * weighted t (A j))
      (𝓝[Set.Ioi 0] 0) (𝓝 (∑ j ∈ Finset.Icc 1 N, L j)) :=
    tendsto_finsetSum (Finset.Icc 1 N) hterm
  have hsum_val : (∑ j ∈ Finset.Icc 1 N, L j) = L1 := by
    simp only [L, Finset.sum_ite_eq', Finset.mem_Icc, le_rfl, hN, and_self, ↓reduceIte]
  have hL1_val : L1 = -(m : ℂ) * (Real.sin ((ell : ℝ) * θ) : ℂ) / (s : ℂ) := by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hsin_exp :
        Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) -
          Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ)) =
          -2 * Complex.I * (Real.sin ((ell : ℝ) * θ) : ℂ) := by
      rw [Complex.ofReal_sin]
      have hcast : (((ell : ℝ) * θ : ℝ) : ℂ) = (ell : ℂ) * (θ : ℂ) := by push_cast; ring
      rw [hcast]
      change Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) -
          Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ)) =
          -2 * Complex.I * ((Complex.exp (-((ell : ℂ) * (θ : ℂ)) * Complex.I) -
            Complex.exp (((ell : ℂ) * (θ : ℂ)) * Complex.I)) * Complex.I / 2)
      have he1 : -((ell : ℂ) * (θ : ℂ)) * Complex.I = -Complex.I * (ell : ℂ) * (θ : ℂ) := by ring
      have he2 : ((ell : ℂ) * (θ : ℂ)) * Complex.I = Complex.I * (ell : ℂ) * (θ : ℂ) := by ring
      rw [he1, he2]
      calc
        Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) -
            Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))
            = -(-1) * (Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) -
                Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))) := by ring
        _ = -(Complex.I * Complex.I) * (Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) -
              Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))) := by rw [hI]
        _ = -2 * Complex.I * ((Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) -
              Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ))) * Complex.I / 2) := by ring
    have hF_val : (∫ x, F x ∂μ) = -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) := by
      have h := congrArg (fun z : ℂ => -2 * (Real.pi : ℂ) * Complex.I * z) hm
      have hcoeff : -2 * (Real.pi : ℂ) * Complex.I * (Complex.I / (2 * (Real.pi : ℂ))) = 1 := by
        calc
          -2 * (Real.pi : ℂ) * Complex.I * (Complex.I / (2 * (Real.pi : ℂ)))
              = -(Complex.I * Complex.I) * ((2 * (Real.pi : ℂ)) / (2 * (Real.pi : ℂ))) := by ring
          _ = -(-1) * 1 := by rw [hI, div_self (mul_ne_zero two_ne_zero hpi)]
          _ = 1 := by ring
      rw [← mul_assoc, hcoeff, one_mul] at h
      exact h
    have hA1_int :
        (∫ x, A 1 (x, (0 : W)) ∂μ) =
          (4 * (s : ℂ)) * (-2 * Complex.I * (Real.sin ((ell : ℝ) * θ) : ℂ)) *
            (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) := by
      rw [integral_congr_ae (Eventually.of_forall hA1), integral_const_mul, hsin_exp, hF_val]
    dsimp only [L1]
    rw [hA1_int, Complex.ofReal_div, Complex.ofReal_pow]
    have hgroup :
        ((4 * (Real.pi : ℂ)) ^ 2)⁻¹ * ((Real.pi : ℂ) / (s : ℂ) ^ 2 *
          (4 * (s : ℂ) * (-2 * Complex.I * (Real.sin ((ell : ℝ) * θ) : ℂ)) *
            (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)))) =
        (Complex.I * Complex.I) * (((4 * (Real.pi : ℂ)) ^ 2)⁻¹ * ((Real.pi : ℂ) / (s : ℂ) ^ 2 *
          (16 * (Real.pi : ℂ) * (s : ℂ) * (m : ℂ) * (Real.sin ((ell : ℝ) * θ) : ℂ)))) := by
      ring
    rw [hgroup, hI]
    field_simp [hpi, hsC]
    ring
  simpa only [hsum_val, hL1_val, zero_add] using hrem.add hsum

end KnotHolonomy.ProofExecution20261113.S4FixedSurfaceNormalHeatLocalization
