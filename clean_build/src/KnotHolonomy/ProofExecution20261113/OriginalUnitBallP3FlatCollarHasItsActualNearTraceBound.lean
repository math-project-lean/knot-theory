import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FlatCollarHasItsActualVerticalTraceBound
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FlatCollarHasItsActualHorizontalTraceBound
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Filter Set Function
open scoped Topology ContDiff ENNReal NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FlatCollarHasItsActualNearTraceBound

universe u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := S4StereographicMetric.E4
private abbrev Sphere := Metric.sphere (0 : E3) 1
private abbrev μ : Measure E3 := volume
private abbrev σ : Measure Sphere := μ.toSphere
private abbrev ρ : Measure ℝ := volume.restrict (Ioo 0 1)

private theorem norm_sphere (θ : Sphere) : ‖(θ : E3)‖ = 1 := by
  simp

private theorem polar_lintegral (f : E3 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y : E3, f y ∂μ) =
      ∫⁻ θ : Sphere, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * f (r • (θ : E3)) ∂volume ∂σ := by
  let P := homeomorphUnitSphereProd E3
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  have hP : MeasurePreserving P (μ.comap Subtype.val) (σ.prod (Measure.volumeIoiPow 2)) := by
    have hp := μ.measurePreserving_homeomorphUnitSphereProd
    rw [hdim] at hp
    exact hp
  change (∫⁻ y : E3, f y ∂μ) = _
  rw [← restrict_compl_singleton (μ := μ) (0 : E3), ← lintegral_subtype_comap (measurableSet_singleton (0 : E3)).compl f]
  calc
    (∫⁻ y : ({0}ᶜ : Set E3), f y.val ∂(μ.comap Subtype.val)) =
        ∫⁻ z : Sphere × Ioi (0 : ℝ), f (z.2.val • (z.1 : E3)) ∂(σ.prod (Measure.volumeIoiPow 2)) := by
      have hz : Measurable (fun z : Sphere × Ioi (0 : ℝ) => f (z.2.val • (z.1 : E3))) :=
        hf.comp (by fun_prop)
      have hEq := hP.lintegral_comp (f := fun z : Sphere × Ioi (0 : ℝ) => f (z.2.val • (z.1 : E3))) hz
      rw [← hEq]
      apply lintegral_congr
      intro y
      rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply]
    _ = _ := by
      rw [lintegral_prod _ (show Measurable (fun z : Sphere × Ioi (0 : ℝ) =>
        f (z.2.val • (z.1 : E3))) from hf.comp (by fun_prop)).aemeasurable]
      apply lintegral_congr
      intro θ
      change (∫⁻ r : Ioi (0 : ℝ), f (r.val • (θ : E3)) ∂(Measure.volumeIoiPow 2)) = _
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
        (f := fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ 2))
        (g := fun r : Ioi (0 : ℝ) => f (r.val • (θ : E3)))
        (by fun_prop) (hf.comp (by fun_prop))]
      exact lintegral_subtype_comap (s := Ioi (0 : ℝ)) measurableSet_Ioi
        (fun r : ℝ => ENNReal.ofReal (r ^ 2) * f (r • (θ : E3)))

private theorem near_polar {V : Type u} [NormedAddCommGroup V] (w : E3 → V)
    (hw : Continuous w) (x : E3) :
    (∫⁻ y : E3, ENNReal.ofReal (if ‖y‖ < 1 then ‖w (x + y) - w x‖ ^ 3 / ‖y‖ ^ 5 else 0) ∂μ) =
      ∫⁻ θ : Sphere, ∫⁻ r, ENNReal.ofReal (‖w (x + r • (θ : E3)) - w x‖ ^ 3 / r ^ 3) ∂ρ ∂σ := by
  have hmeas : Measurable (fun y : E3 =>
      ENNReal.ofReal (if ‖y‖ < 1 then ‖w (x + y) - w x‖ ^ 3 / ‖y‖ ^ 5 else 0)) := by
    apply Measurable.ennreal_ofReal
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const
  rw [polar_lintegral _ hmeas]
  apply lintegral_congr
  intro θ
  rw [show ρ = volume.restrict (Ioo (0 : ℝ) 1) by rfl, ← lintegral_indicator measurableSet_Ioo]
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro r
  by_cases hr : 0 < r
  · have hnorm : ‖r • (θ : E3)‖ = r := by
      rw [norm_smul, norm_sphere, mul_one, Real.norm_of_nonneg hr.le]
    by_cases hs : r < 1
    · rw [Set.indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr),
        Set.indicator_of_mem (show r ∈ Ioo (0 : ℝ) 1 from ⟨hr,hs⟩)]
      simp only [hnorm, ite_eq_left hs]
      rw [← ENNReal.ofReal_mul (sq_nonneg r)]
      congr 1
      field_simp
    · simp [hnorm, hs, hr]
  · simp [hr]


private theorem integrable_from_mass {X : Type*} [MeasurableSpace X] {m : Measure X}
    {f : X → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (hfin : (∫⁻ x, ENNReal.ofReal (f x) ∂m) < ⊤) : Integrable f m :=
  ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all m h0)).2 hfin⟩

private theorem collar_cube {V : Type u} [NormedAddCommGroup V]
    (a b c d : V) : ‖d - a‖ ^ 3 ≤ 9 * (‖b - a‖ ^ 3 + ‖d - c‖ ^ 3 + ‖c - b‖ ^ 3) := by
  have htriangle : ‖d - a‖ ≤ ‖b - a‖ + ‖d - c‖ + ‖c - b‖ := by
    calc
      ‖d - a‖ = ‖(b - a) + ((d - c) + (c - b))‖ := by congr 1; abel
      _ ≤ ‖b - a‖ + ‖(d - c) + (c - b)‖ := norm_add_le _ _
      _ ≤ ‖b - a‖ + (‖d - c‖ + ‖c - b‖) := add_le_add_right (norm_add_le _ _) _
      _ = _ := (add_assoc _ _ _).symm
  refine (pow_le_pow_left₀ (norm_nonneg _) htriangle 3).trans ?_
  generalize hx' : ‖b - a‖ = x
  generalize hy' : ‖d - c‖ = y
  generalize hz' : ‖c - b‖ = z
  have hx : 0 ≤ x := by rw [← hx']; exact norm_nonneg _
  have hy : 0 ≤ y := by rw [← hy']; exact norm_nonneg _
  have hz : 0 ≤ z := by rw [← hz']; exact norm_nonneg _
  nlinarith [
    mul_nonneg (sq_nonneg (x - y)) (add_nonneg hx hy),
    mul_nonneg (sq_nonneg (x - z)) (add_nonneg hx hz),
    mul_nonneg (sq_nonneg (y - z)) (add_nonneg hy hz),
    mul_nonneg (sq_nonneg (x - y)) (add_nonneg (add_nonneg hx hy) hz),
    mul_nonneg (sq_nonneg (x - z)) (add_nonneg (add_nonneg hx hy) hz),
    mul_nonneg (sq_nonneg (y - z)) (add_nonneg (add_nonneg hx hy) hz)]

private theorem vertical_assembly {a v : E3 × ℝ → ℝ}
    (ha : Measurable a) (ha0 : ∀ xr, 0 ≤ a xr) (hv : Measurable v) (hv0 : ∀ xr, 0 ≤ v xr)
    (hvi : Integrable v (μ.prod ρ))
    (hpoint : ∀ x, Integrable (fun r => a (x,r)) ρ ∧
      (∫ r, a (x,r) ∂ρ) ≤ 4 * ∫ r, v (x,r) ∂ρ)
    (hvs : ∀ x, Integrable (fun r => v (x,r)) ρ) :
    Integrable a (μ.prod ρ) ∧
      (∫ xr, a xr ∂(μ.prod ρ)) ≤ 4 * (∫ xr, v xr ∂(μ.prod ρ)) := by
  have h4 : ENNReal.ofReal (4 : ℝ) = 4 := by norm_num
  have hbound : (∫⁻ xr, ENNReal.ofReal (a xr) ∂(μ.prod ρ)) ≤
      4 * (∫⁻ xr, ENNReal.ofReal (v xr) ∂(μ.prod ρ)) := by
    rw [lintegral_prod _ ha.ennreal_ofReal.aemeasurable, lintegral_prod _ hv.ennreal_ofReal.aemeasurable,
      ← lintegral_const_mul 4 hv.ennreal_ofReal.lintegral_prod_right']
    apply lintegral_mono
    intro x
    change (∫⁻ r, ENNReal.ofReal (a (x,r)) ∂ρ) ≤ 4 * ∫⁻ r, ENNReal.ofReal (v (x,r)) ∂ρ
    rw [← ofReal_integral_eq_lintegral_ofReal (hpoint x).1 (ae_of_all _ fun r => ha0 (x,r)),
      ← ofReal_integral_eq_lintegral_ofReal (hvs x) (ae_of_all _ fun r => hv0 (x,r))]
    simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), h4] using
      (ENNReal.ofReal_le_ofReal (hpoint x).2)
  have hai : Integrable a (μ.prod ρ) := by
    apply integrable_from_mass ha ha0 (hbound.trans_lt ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal hvi (ae_of_all _ hv0)]
    exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hai (ae_of_all _ ha0),
    ← ofReal_integral_eq_lintegral_ofReal hvi (ae_of_all _ hv0),
    ← h4,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)] at hbound
  exact ⟨hai, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (integral_nonneg hv0))).1 hbound⟩

private theorem shift_radial {a : E3 × ℝ → ℝ} (ha : Measurable a) (ha0 : ∀ xr, 0 ≤ a xr)
    (hai : Integrable a (μ.prod ρ)) (e : E3) :
    let b := fun xr : E3 × ℝ => a (xr.1 + xr.2 • e,xr.2)
    Integrable b (μ.prod ρ) ∧ (∫ xr, b xr ∂(μ.prod ρ)) = ∫ xr, a xr ∂(μ.prod ρ) := by
  let b := fun xr : E3 × ℝ => a (xr.1 + xr.2 • e,xr.2)
  have hb : Measurable b := ha.comp (by fun_prop)
  have hb0 (xr : E3 × ℝ) : 0 ≤ b xr := ha0 _
  have heq : (∫⁻ xr, ENNReal.ofReal (b xr) ∂(μ.prod ρ)) =
      ∫⁻ xr, ENNReal.ofReal (a xr) ∂(μ.prod ρ) := by
    rw [lintegral_prod_symm _ hb.ennreal_ofReal.aemeasurable,
      lintegral_prod_symm _ ha.ennreal_ofReal.aemeasurable]
    exact lintegral_congr fun r => lintegral_add_right_eq_self
      (μ := μ) (fun x => ENNReal.ofReal (a (x,r))) (r • e)
  have hbi : Integrable b (μ.prod ρ) := by
    apply integrable_from_mass hb hb0
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hai (ae_of_all _ ha0)]
    exact ENNReal.ofReal_lt_top
  exact ⟨hbi, by
    rw [integral_prod_symm _ hbi, integral_prod_symm _ hai]
    exact integral_congr_ae (ae_of_all _ fun r =>
      integral_add_right_eq_self (μ := μ) (fun x => a (x,r)) (r • e))⟩

private theorem angular_fubini {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (m : Measure X) (s : Measure Y) (r : Measure Z)
    [SFinite m] [SFinite s] [SFinite r] (g : X → Y → Z → ℝ≥0∞)
    (hg : Measurable fun z : (X × Y) × Z => g z.1.1 z.1.2 z.2) :
    (∫⁻ x, ∫⁻ y, ∫⁻ t, g x y t ∂r ∂s ∂m) =
      ∫⁻ y, ∫⁻ p : X × Z, g p.1 y p.2 ∂(m.prod r) ∂s := by
  let k : X × Y → ℝ≥0∞ := fun p => ∫⁻ t, g p.1 p.2 t ∂r
  have hk : Measurable k := hg.lintegral_prod_right'
  calc
    (∫⁻ x, ∫⁻ y, k (x,y) ∂s ∂m) = ∫⁻ y, ∫⁻ x, k (x,y) ∂m ∂s :=
      lintegral_lintegral_swap hk.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      have hp : Measurable (fun p : X × Z => ((p.1,y),p.2)) :=
        (measurable_fst.prodMk measurable_const).prodMk measurable_snd
      have hm : Measurable (fun p : X × Z => g p.1 y p.2) := hg.comp hp
      exact (lintegral_prod (μ := m) (ν := r) _ hm.aemeasurable).symm

set_option backward.isDefEq.respectTransparency true in
private theorem aggregate_angles {V : Type u} [NormedAddCommGroup V]
    (w : E3 → V) (hw : Continuous w) (C : ℝ) (hC : 0 ≤ C)
    (hangle : ∀ θ : Sphere,
      (∫⁻ xr : E3 × ℝ, ENNReal.ofReal (‖w (xr.1 + xr.2 • (θ : E3)) - w xr.1‖ ^ 3 /
        |xr.2| ^ 3) ∂(μ.prod ρ)) ≤ ENNReal.ofReal C) :
    let f := fun xy : E3 × E3 =>
      if ‖xy.2‖ < 1 then ‖w (xy.1 + xy.2) - w xy.1‖ ^ 3 / ‖xy.2‖ ^ 5 else 0
    Integrable f (μ.prod μ) ∧ (∫ xy, f xy ∂(μ.prod μ)) ≤ σ.real univ * C := by
  let f := fun xy : E3 × E3 =>
    if ‖xy.2‖ < 1 then ‖w (xy.1 + xy.2) - w xy.1‖ ^ 3 / ‖xy.2‖ ^ 5 else 0
  let g := fun (x : E3) (θ : Sphere) (r : ℝ) =>
    ENNReal.ofReal (‖w (x + r • (θ : E3)) - w x‖ ^ 3 / |r| ^ 3)
  have hf : Measurable f := by
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const
  have hf0 (xy : E3 × E3) : 0 ≤ f xy := by dsimp [f]; split <;> positivity
  have hg : Measurable fun z : (E3 × Sphere) × ℝ => g z.1.1 z.1.2 z.2 := by
    unfold g
    fun_prop
  have hpol (x : E3) :
      (∫⁻ y : E3, ENNReal.ofReal (f (x,y)) ∂μ) = ∫⁻ θ : Sphere, ∫⁻ r, g x θ r ∂ρ ∂σ := by
    rw [show (∫⁻ y : E3, ENNReal.ofReal (f (x,y)) ∂μ) = _ from near_polar w hw x]
    apply lintegral_congr
    intro θ
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    dsimp [g]
    rw [abs_of_pos hr.1]
  let dirMass : Sphere → ℝ≥0∞ := fun θ => ∫⁻ xr : E3 × ℝ, g xr.1 θ xr.2 ∂(μ.prod ρ)
  have hper (θ : Sphere) : dirMass θ ≤ ENNReal.ofReal C := hangle θ
  have heq : (∫⁻ xy, ENNReal.ofReal (f xy) ∂(μ.prod μ)) = ∫⁻ θ, dirMass θ ∂σ := by
    rw [lintegral_prod _ hf.ennreal_ofReal.aemeasurable]
    exact (lintegral_congr hpol).trans (angular_fubini μ σ ρ g hg)
  have hσ0 : 0 ≤ σ.real univ := ENNReal.toReal_nonneg
  have hconst : (∫⁻ _ : Sphere, ENNReal.ofReal C ∂σ) = ENNReal.ofReal (σ.real univ * C) := by
    rw [lintegral_const, ENNReal.ofReal_mul hσ0, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]
  have hmass : (∫⁻ xy, ENNReal.ofReal (f xy) ∂(μ.prod μ)) ≤ ENNReal.ofReal (σ.real univ * C) := by
    rw [heq, ← hconst]
    exact lintegral_mono hper
  have hfi := integrable_from_mass hf hf0 (hmass.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hfi, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hσ0 hC)).1 (by
    rw [ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0)]
    exact hmass)⟩


private theorem norm_cube_integrable {W : Type*} [NormedAddCommGroup W]
    {f : E3 × ℝ → W} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun xr => ‖f xr‖ ^ 3) (μ.prod ρ) := by
  have hs' : HasCompactSupport (fun xr => ‖f xr‖ ^ 3) :=
    hs.comp_left (g := fun w => ‖w‖ ^ 3) (by simp)
  have hI : Integrable (fun xr => ‖f xr‖ ^ 3) (volume : Measure (E3 × ℝ)) :=
    (hf.norm.pow 3).integrable_of_hasCompactSupport hs'
  rw [Measure.volume_eq_prod] at hI
  exact hI.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)

theorem the_same_unit_ball_p3_flat_collar_has_its_actual_near_trace_bound :
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
      let E4 := S4StereographicMetric.E4
      let E3 := EuclideanSpace ℝ (Fin 3)
      let σ : Measure (Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere
      ∀ (J : (E3 × ℝ) ≃L[ℝ] E4) (F : E4 → V),
      ContDiff ℝ 1 F → HasCompactSupport F →
      let trace := fun x : E3 => F (J (x,0))
      let vert := fun (x : E3) (t : ℝ) => fderiv ℝ F (J (x,t)) (J (0,1))
      let near := fun xh : E3 × E3 =>
        if ‖xh.2‖ < 1 then ‖trace (xh.1 + xh.2) - trace xh.1‖ ^ 3 / ‖xh.2‖ ^ 5 else 0
      let area := σ.real Set.univ
      Integrable near ((volume : Measure E3).prod (volume : Measure E3)) ∧
      (∫ xh : E3 × E3, near xh ∂((volume : Measure E3).prod (volume : Measure E3))) ≤
        9 * area *
          (8 * (∫ t in Set.Ioo (0 : ℝ) 1, ∫ x : E3, ‖vert x t‖ ^ 3) +
            ‖J.toContinuousLinearMap‖ ^ 3 *
            (∫ t in Set.Ioo (0 : ℝ) 1, ∫ x : E3, ‖fderiv ℝ F (J (x,t))‖ ^ 3)) := by
  intro V _ _ _
  dsimp only
  intro J F hF hs
  let τ : E3 → V := fun x => F (J (x,0))
  let v : E3 × ℝ → V := fun xr => fderiv ℝ F (J xr) (J (0,1))
  let g : E3 × ℝ → (E4 →L[ℝ] V) := fun xr => fderiv ℝ F (J xr)
  let a : E3 × ℝ → ℝ := fun xr => ‖F (J xr) - τ xr.1‖ ^ 3 / |xr.2| ^ 3
  let Iv := ∫ t, ∫ x : E3, ‖v (x,t)‖ ^ 3 ∂μ ∂ρ
  let Ig := ∫ t, ∫ x : E3, ‖g (x,t)‖ ^ 3 ∂μ ∂ρ
  let C := 9 * (8 * Iv + ‖J.toContinuousLinearMap‖ ^ 3 * Ig)
  have hτ : Continuous τ := hF.continuous.comp (J.continuous.comp (by fun_prop))
  have hg : Continuous g := (hF.continuous_fderiv (by norm_num)).comp J.continuous
  have hv : Continuous v := hg.clm_apply continuous_const
  have hgi := norm_cube_integrable hg ((hs.fderiv (𝕜 := ℝ)).comp_homeomorph J.toHomeomorph)
  have hvi := norm_cube_integrable hv ((hs.fderiv_apply (𝕜 := ℝ) (J (0,1))).comp_homeomorph J.toHomeomorph)
  have hNum : Continuous (fun xr : E3 × ℝ => ‖F (J xr) - τ xr.1‖ ^ 3) :=
    ((hF.continuous.comp J.continuous).sub (hτ.comp continuous_fst)).norm.pow 3
  have hDen : Continuous (fun xr : E3 × ℝ => |xr.2| ^ 3) := continuous_snd.abs.pow 3
  have ha : Measurable a := hNum.measurable.div hDen.measurable
  have ha0 (xr : E3 × ℝ) : 0 ≤ a xr := by unfold a; positivity
  have hLine (x : E3) (t : ℝ) : J (x,0) + t • J (0,1) = J (x,t) := by
    rw [← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hVP := (OriginalUnitBallP3FlatCollarHasItsActualVerticalTraceBound.the_same_unit_ball_p3_flat_collar_has_its_actual_vertical_trace_bound V F (J (0,1)) hF).2.1
  have hvSlice (x : E3) : Integrable (fun t => ‖v (x,t)‖ ^ 3) ρ := by
    have hc : Continuous fun t => ‖v (x,t)‖ ^ 3 := (hv.comp (by fun_prop)).norm.pow 3
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hvPoint (x : E3) : Integrable (fun r => a (x,r)) ρ ∧
      (∫ r, a (x,r) ∂ρ) ≤ 4 * ∫ r, ‖v (x,r)‖ ^ 3 ∂ρ := by
    let av (r : ℝ) := ‖F (J (x,0) + r • J (0,1)) - F (J (x,0))‖ ^ 3 / r ^ 3
    have heq : av =ᵐ[ρ] fun r => a (x,r) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
      dsimp [av, a, τ]
      rw [hLine, abs_of_pos hr.1]
    have hp := hVP (J (x,0))
    change Integrable av ρ ∧
      (∫ r, av r ∂ρ) ≤ 4 * (∫ t in (0 : ℝ)..1, ‖fderiv ℝ F (J (x,0) + t • J (0,1)) (J (0,1))‖ ^ 3) at hp
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo] at hp
    simp only [hLine] at hp
    exact ⟨hp.1.congr heq, (integral_congr_ae heq.symm).le.trans hp.2⟩
  have hvMeas : Measurable (fun xr : E3 × ℝ => ‖v xr‖ ^ 3) := (hv.norm.pow 3).measurable
  obtain ⟨hai, haBound⟩ := vertical_assembly (v := fun xr => ‖v xr‖ ^ 3) ha ha0 hvMeas
    (fun xr => pow_nonneg (norm_nonneg (v xr)) 3) hvi hvPoint hvSlice
  have haBound' : (∫ xr, a xr ∂(μ.prod ρ)) ≤ 4 * Iv := by
    rw [integral_prod_symm _ hvi] at haBound
    exact haBound
  have hIv : 0 ≤ Iv := integral_nonneg fun _ => integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  have hIg : 0 ≤ Ig := integral_nonneg fun _ => integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrAe : ∀ᵐ xr ∂(μ.prod ρ), xr.2 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := volume) measurableSet_Ioo)
  have hangle (θ : Sphere) :
      (∫⁻ xr : E3 × ℝ, ENNReal.ofReal (‖τ (xr.1 + xr.2 • (θ : E3)) - τ xr.1‖ ^ 3 /
        |xr.2| ^ 3) ∂(μ.prod ρ)) ≤ ENNReal.ofReal C := by
    let e : E3 := θ
    let ash : E3 × ℝ → ℝ := fun xr => a (xr.1 + xr.2 • e,xr.2)
    let b : E3 × ℝ → ℝ := fun xr => ‖F (J (xr.1 + xr.2 • e,xr.2)) - F (J xr)‖ ^ 3 / |xr.2| ^ 3
    let q : E3 × ℝ → V := fun xr => g xr (J (e,0))
    let n : E3 × ℝ → ℝ := fun xr => ‖τ (xr.1 + xr.2 • e) - τ xr.1‖ ^ 3 / |xr.2| ^ 3
    let M : E3 × ℝ → ℝ := fun xr => 9 * (a xr + ash xr + b xr)
    have hn : Measurable n := by unfold n; fun_prop
    have hn0 (xr : E3 × ℝ) : 0 ≤ n xr := by unfold n; positivity
    obtain ⟨hashI0, hashEq0⟩ := shift_radial ha ha0 hai e
    have hashI : Integrable ash (μ.prod ρ) := hashI0
    have hashEq : (∫ xr, ash xr ∂(μ.prod ρ)) = ∫ xr, a xr ∂(μ.prod ρ) := hashEq0
    have hqc : Continuous q := hg.clm_apply continuous_const
    have hqi := norm_cube_integrable hqc
      ((hs.fderiv_apply (𝕜 := ℝ) (J (e,0))).comp_homeomorph J.toHomeomorph)
    have hHorizontal := (OriginalUnitBallP3FlatCollarHasItsActualHorizontalTraceBound.the_same_unit_ball_p3_flat_collar_has_its_actual_horizontal_trace_bound V J F e hF hs).2
    let b0 : E3 × ℝ → ℝ :=
      fun xr => ‖F (J (xr.1 + xr.2 • e,xr.2)) - F (J xr)‖ ^ 3 / xr.2 ^ 3
    have hbeq : b0 =ᵐ[μ.prod ρ] b := by
      filter_upwards [hrAe] with xr hr
      dsimp [b0,b]
      rw [abs_of_pos hr.1]
    have hbi : Integrable b (μ.prod ρ) := hHorizontal.1.congr hbeq
    have hbBound :
        (∫ xr, b xr ∂(μ.prod ρ)) ≤ ∫ xr, ‖q xr‖ ^ 3 ∂(μ.prod ρ) := by
      rw [integral_congr_ae hbeq.symm, integral_prod_symm _ hHorizontal.1, integral_prod_symm _ hqi]
      exact hHorizontal.2
    have hJe : ‖J (e,0)‖ ≤ ‖J.toContinuousLinearMap‖ := by
      calc
        ‖J (e,0)‖ ≤ ‖J.toContinuousLinearMap‖ * ‖(e,(0:ℝ))‖ := J.toContinuousLinearMap.le_opNorm _
        _ = ‖J.toContinuousLinearMap‖ := by
          rw [Prod.norm_def, show ‖e‖ = 1 from norm_sphere θ, norm_zero,
            max_eq_left (by norm_num : (0:ℝ) ≤ 1), mul_one]
    have hDir (xr : E3 × ℝ) : ‖q xr‖ ^ 3 ≤ ‖J.toContinuousLinearMap‖ ^ 3 * ‖g xr‖ ^ 3 := by
      have h0 := (g xr).le_opNorm (J (e,0))
      have hh := h0.trans (mul_le_mul_of_nonneg_left hJe (norm_nonneg (g xr)))
      change ‖q xr‖ ≤ ‖g xr‖ * ‖J.toContinuousLinearMap‖ at hh
      calc
        ‖q xr‖ ^ 3 ≤ (‖g xr‖ * ‖J.toContinuousLinearMap‖) ^ 3 :=
          pow_le_pow_left₀ (norm_nonneg _) hh 3
        _ = _ := by ring
    have hbBound' : (∫ xr, b xr ∂(μ.prod ρ)) ≤ ‖J.toContinuousLinearMap‖ ^ 3 * Ig := by
      have hh := integral_mono hqi (hgi.const_mul (‖J.toContinuousLinearMap‖ ^ 3)) hDir
      rw [integral_const_mul, integral_prod_symm _ hgi] at hh
      exact hbBound.trans hh
    have hM : Integrable M (μ.prod ρ) := ((hai.add hashI).add hbi).const_mul 9
    have hTri (xr : E3 × ℝ) : n xr ≤ M xr := by
      have h := collar_cube (τ xr.1) (F (J xr))
        (F (J (xr.1 + xr.2 • e,xr.2))) (τ (xr.1 + xr.2 • e))
      rw [norm_sub_rev (τ (xr.1 + xr.2 • e)) (F (J (xr.1 + xr.2 • e,xr.2)))] at h
      dsimp [n, M, a, ash, b]
      rw [← add_div, ← add_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right h (by positivity)
    have hNi := hM.mono' hn.aestronglyMeasurable
      (ae_of_all _ fun xr => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hn0 xr)] using hTri xr)
    have hInt := integral_mono hNi hM hTri
    have hMread :
        (∫ xr, M xr ∂(μ.prod ρ)) =
          9 * ((∫ xr, a xr ∂(μ.prod ρ)) + (∫ xr, ash xr ∂(μ.prod ρ)) + (∫ xr, b xr ∂(μ.prod ρ))) := by
      dsimp only [M]
      rw [integral_const_mul]
      congr 1
      calc
        _ = (∫ xr, a xr + ash xr ∂(μ.prod ρ)) + (∫ xr, b xr ∂(μ.prod ρ)) :=
          integral_add (f := fun xr => a xr + ash xr) (hai.add hashI) hbi
        _ = _ := congrArg (fun t : ℝ => t + ∫ xr, b xr ∂(μ.prod ρ)) (integral_add hai hashI)
    have hNC : (∫ xr, n xr ∂(μ.prod ρ)) ≤ C := by
      rw [hMread, hashEq] at hInt
      dsimp only [C]
      linarith only [hInt, haBound', hbBound']
    rw [← ofReal_integral_eq_lintegral_ofReal hNi (ae_of_all _ hn0)]
    exact ENNReal.ofReal_le_ofReal hNC
  obtain ⟨hNearI, hNearBound⟩ := aggregate_angles τ hτ C hC hangle
  refine ⟨hNearI, hNearBound.trans_eq ?_⟩
  dsimp only [C, Iv, Ig, v, g]
  ring


#print axioms the_same_unit_ball_p3_flat_collar_has_its_actual_near_trace_bound

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FlatCollarHasItsActualNearTraceBound
