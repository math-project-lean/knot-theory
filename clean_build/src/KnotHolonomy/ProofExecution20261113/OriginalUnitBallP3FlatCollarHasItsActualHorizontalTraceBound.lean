import KnotHolonomy.ProofExecution20261113.OriginalAdjointCoulombNeumannInverseOnItsActualCompleteSpaces
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FlatCollarHasItsActualHorizontalTraceBound

universe u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := S4StereographicMetric.E4

private def shear (e : E3) (z : E3 × ℝ) (t : ℝ) : E3 × ℝ :=
  (z.1 + (t * z.2) • e, z.2)

private theorem shear_continuous (e : E3) : Continuous (shear e).uncurry := by
  unfold Function.uncurry shear
  fun_prop

private theorem slice_compactSupport {X Y W : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [Zero W] {f : X × Y → W} (hf : HasCompactSupport f) (y : Y) :
    HasCompactSupport (fun x : X => f (x, y)) := by
  have hK := hf.isCompact.image (continuous_fst : Continuous (Prod.fst : X × Y → X))
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro x hx
  exact ⟨(x, y), subset_closure hx, rfl⟩

private theorem compactSupport_norm_cube {X W : Type*} [TopologicalSpace X] [NormedAddCommGroup W]
    {f : X → W} (hf : HasCompactSupport f) : HasCompactSupport (fun x => ‖f x‖ ^ 3) :=
  hf.comp_left (g := fun v => ‖v‖ ^ 3) (by simp)

/-- Cubic Hölder on the unit interval, in the equivalent probability-measure form. -/
private theorem integral_norm_cube_on_unit {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {f : ℝ → W} (hf : Continuous f) :
    ‖∫ t in (0 : ℝ)..1, f t‖ ^ 3 ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ‖f t‖ ^ 3 := by
  let m := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  let _ : IsProbabilityMeasure m := ⟨by
    change ((volume : Measure ℝ).restrict (Set.Ioc 0 1)) Set.univ = 1
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num⟩
  have hNorm : Integrable (fun t => ‖f t‖) m :=
    hf.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hCube : Integrable (fun t => ‖f t‖ ^ 3) m :=
    (hf.norm.pow 3).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hJ := (convexOn_pow (𝕜 := ℝ) 3).map_integral_le
    ((continuous_pow 3).continuousOn) isClosed_Ici
    (Eventually.of_forall (fun t => (norm_nonneg (f t) : ‖f t‖ ∈ Set.Ici (0 : ℝ))))
    hNorm hCube
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 3).trans hJ

private theorem horizontal_FTC {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (J : (E3 × ℝ) ≃L[ℝ] E4) (F : E4 → W)
    (e : E3) (hF : ContDiff ℝ 1 F) (x : E3) (r : ℝ) :
    F (J (x + r • e, r)) - F (J (x, r)) =
      r • ∫ t in (0 : ℝ)..1, fderiv ℝ F (J (shear e (x, r) t)) (J (e, 0)) := by
  let p := fun t : ℝ => J (shear e (x, r) t)
  let g := fun t : ℝ => fderiv ℝ F (p t) (J (e, 0))
  have hp (t : ℝ) : p t = J (x, r) + t • (r • J (e, 0)) := by
    have h : shear e (x, r) t = (x, r) + t • (r • (e, (0 : ℝ))) := by
      apply Prod.ext
      · change x + (t * r) • e = x + t • (r • e)
        rw [mul_smul]
      · change r = r + t * (r * 0)
        ring
    change J (shear e (x, r) t) = _
    rw [h, map_add, map_smul, map_smul]
  have hDeriv (t : ℝ) : HasDerivAt p (r • J (e, 0)) t := by
    rw [funext hp]
    simpa using (((hasDerivAt_id t).smul_const (r • J (e, 0))).const_add (J (x, r)))
  have hDerivF (t : ℝ) : HasDerivAt (F ∘ p) (r • g t) t := by
    have h := ((hF.differentiable (by norm_num) (p t)).hasFDerivAt).comp_hasDerivAt t (hDeriv t)
    simpa only [g, map_smul] using h
  have hpCont : Continuous p := continuous_iff_continuousAt.mpr fun t => (hDeriv t).continuousAt
  have hg : Continuous g :=
    ((hF.continuous_fderiv (by norm_num)).comp hpCont).clm_apply continuous_const
  have hl := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hDerivF t) ((continuous_const.smul hg).intervalIntegrable (μ := volume) 0 1)
  rw [intervalIntegral.integral_smul] at hl
  simpa [Function.comp_def, g, p, shear] using hl.symm

private def average {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : E3) (H : E3 × ℝ → W) (z : E3 × ℝ) : W :=
  ∫ t in (0 : ℝ)..1, H (shear e z t)

private theorem average_continuous {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {H : E3 × ℝ → W} (hH : Continuous H) (e : E3) : Continuous (average e H) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun z t => H (shear e z t)) (hH.comp (shear_continuous e)) 0 1

/-- The inverse tangential shift of the compact support over the unit path interval is compact. -/
private theorem average_compactSupport {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {H : E3 × ℝ → W} (hH : HasCompactSupport H) (e : E3) : HasCompactSupport (average e H) := by
  let undo := fun p : (E3 × ℝ) × ℝ => (p.1.1 - (p.2 * p.1.2) • e, p.1.2)
  have hUndo : Continuous undo := by unfold undo; fun_prop
  let K := undo '' (tsupport H ×ˢ Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K := (hH.isCompact.prod isCompact_Icc).image hUndo
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro z hz
  by_contra hzK
  apply hz
  have hvanish (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : H (shear e z t) = 0 := by
    by_contra h
    apply hzK
    refine ⟨(shear e z t, t), ⟨subset_closure h, Ioc_subset_Icc_self ht⟩, ?_⟩
    apply Prod.ext
    · change z.1 + (t * z.2) • e - (t * z.2) • e = z.1
      exact add_sub_cancel_right _ _
    · rfl
  unfold average
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc
    _ = ∫ t in Set.Ioc (0 : ℝ) 1, (0 : W) :=
      setIntegral_congr_fun measurableSet_Ioc hvanish
    _ = 0 := by simp

private theorem average_slice_bound {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {H : E3 × ℝ → W} (hCont : Continuous H) (hSupp : HasCompactSupport H)
    (e : E3) (r : ℝ) :
    (∫ x : E3, ‖average e H (x, r)‖ ^ 3) ≤ ∫ x : E3, ‖H (x, r)‖ ^ 3 := by
  let μ : Measure E3 := volume
  let m := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  let f := fun x : E3 => ‖H (x, r)‖ ^ 3
  let g := fun z : E3 × ℝ => ‖H (shear e (z.1, r) z.2)‖ ^ 3
  have hcontF : Continuous f := ((hCont.comp (continuous_id.prodMk continuous_const)).norm).pow 3
  have hSuppF : HasCompactSupport f := compactSupport_norm_cube (slice_compactSupport hSupp r)
  have hContG : Continuous g := by
    have hs : Continuous (fun z : E3 × ℝ => ((z.1, r), z.2)) := by fun_prop
    exact ((hCont.comp ((shear_continuous e).comp hs)).norm).pow 3
  have hMoved (t : ℝ) : ∫ x : E3, g (x, t) ∂μ = ∫ x : E3, f x ∂μ :=
    integral_add_right_eq_self (μ := μ) f ((t * r) • e)
  have hg : Integrable g (μ.prod m) := by
    refine (integrable_prod_iff' hContG.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · apply Eventually.of_forall
      intro t
      let A := Homeomorph.addRight ((t * r) • e)
      have hh := (hcontF.comp A.continuous).integrable_of_hasCompactSupport (μ := μ) (hSuppF.comp_homeomorph A)
      exact hh
    · have hConst (t : ℝ) : ∫ x : E3, ‖g (x, t)‖ ∂μ = ∫ x : E3, f x ∂μ := by
        convert hMoved t using 1
        apply integral_congr_ae
        exact Eventually.of_forall (fun _ => Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3))
      simp only [hConst]
      exact integrable_const _
  have hAvgC : Continuous (fun x : E3 => average e H (x, r)) :=
    (average_continuous hCont e).comp (continuous_id.prodMk continuous_const)
  have hAvgSupp := slice_compactSupport (average_compactSupport hSupp e) r
  have hAvgInt : Integrable (fun x : E3 => ‖average e H (x, r)‖ ^ 3) μ :=
    (hAvgC.norm.pow 3).integrable_of_hasCompactSupport (compactSupport_norm_cube hAvgSupp)
  calc
    (∫ x : E3, ‖average e H (x, r)‖ ^ 3 ∂μ) ≤ ∫ x : E3, ∫ t : ℝ, g (x, t) ∂m ∂μ := by
      refine integral_mono_ae hAvgInt hg.integral_prod_left (Eventually.of_forall fun x => ?_)
      exact integral_norm_cube_on_unit (f := fun t => H (shear e (x, r) t))
        (hCont.comp ((shear_continuous e).comp (continuous_const.prodMk continuous_id)))
    _ = ∫ t : ℝ, ∫ x : E3, g (x, t) ∂μ ∂m := integral_integral_swap hg
    _ = ∫ x : E3, f x ∂μ := by
      simp only [hMoved, integral_const, measureReal_def, m, Measure.restrict_apply_univ,
        Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]

theorem the_same_unit_ball_p3_flat_collar_has_its_actual_horizontal_trace_bound :
∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
    let E4 := S4StereographicMetric.E4
    let E3 := EuclideanSpace ℝ (Fin 3)
    ∀ (J : (E3 × ℝ) ≃L[ℝ] E4) (F : E4 → V) (e : E3),
    ContDiff ℝ 1 F → HasCompactSupport F →
    let horizontal := fun (x : E3) (r : ℝ) => fderiv ℝ F (J (x,r)) (J (e,0))
    let difference := fun (x : E3) (r : ℝ) => F (J (x + r • e,r)) - F (J (x,r))
    let radial := fun (x : E3) (r : ℝ) => ‖difference x r‖ ^ 3 / r ^ 3
    (∀ r ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun x => ‖difference x r‖ ^ 3) (volume : Measure E3) ∧
      Integrable (fun x => ‖horizontal x r‖ ^ 3) (volume : Measure E3) ∧
      (∫ x : E3, ‖difference x r‖ ^ 3) ≤ r ^ 3 * (∫ x : E3, ‖horizontal x r‖ ^ 3)) ∧
    Integrable (fun xr : E3 × ℝ => radial xr.1 xr.2)
      ((volume : Measure E3).prod ((volume : Measure ℝ).restrict (Set.Ioo 0 1))) ∧
    (∫ r in Set.Ioo (0 : ℝ) 1, ∫ x : E3, radial x r) ≤
      ∫ r in Set.Ioo (0 : ℝ) 1, ∫ x : E3, ‖horizontal x r‖ ^ 3
:= by
  intro V _ _ _ E₄ E₃ J F e hF hFsupport horizontal difference radial
  let H : E3 × ℝ → V := fun z => horizontal z.1 z.2
  have hContH : Continuous H :=
    ((hF.continuous_fderiv (by norm_num)).comp J.continuous).clm_apply continuous_const
  have hSuppH : HasCompactSupport H :=
    (hFsupport.fderiv_apply (𝕜 := ℝ) (J (e, 0))).comp_homeomorph J.toHomeomorph
  have hAvg := average_continuous hContH e
  have hAvgSupp := average_compactSupport hSuppH e
  have hFTC (x : E3) (r : ℝ) : difference x r = r • average e H (x, r) :=
    horizontal_FTC J F e hF x r
  have hNorm (x : E3) (r : ℝ) (hr : 0 ≤ r) :
      ‖difference x r‖ ^ 3 = r ^ 3 * ‖average e H (x, r)‖ ^ 3 := by
    rw [hFTC, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow]
  have hRadial (x : E3) (r : ℝ) (hr : 0 < r) : radial x r = ‖average e H (x, r)‖ ^ 3 := by
    change ‖difference x r‖ ^ 3 / r ^ 3 = _
    rw [hNorm x r hr.le]
    field_simp [ne_of_gt hr]
  have hHorizInt (r : ℝ) : Integrable (fun x : E3 => ‖horizontal x r‖ ^ 3) volume :=
    ((hContH.comp (continuous_id.prodMk continuous_const)).norm.pow 3).integrable_of_hasCompactSupport
      (compactSupport_norm_cube (slice_compactSupport hSuppH r))
  have hAvgInt (r : ℝ) : Integrable (fun x : E3 => ‖average e H (x, r)‖ ^ 3) volume :=
    ((hAvg.comp (continuous_id.prodMk continuous_const)).norm.pow 3).integrable_of_hasCompactSupport
      (compactSupport_norm_cube (slice_compactSupport hAvgSupp r))
  have hSlice (r : ℝ) :
      (∫ x : E3, ‖average e H (x, r)‖ ^ 3) ≤ ∫ x : E3, ‖horizontal x r‖ ^ 3 :=
    average_slice_bound hContH hSuppH e r
  refine ⟨?_, ?_⟩
  · intro r hr
    have hRW : (fun x : E3 => ‖difference x r‖ ^ 3) =
        (fun x : E3 => r ^ 3 * ‖average e H (x, r)‖ ^ 3) := funext fun x => hNorm x r hr.1.le
    rw [hRW]
    refine ⟨(hAvgInt r).const_mul _, hHorizInt r, ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hSlice r) (pow_nonneg hr.1.le _)
  · let μ : Measure E3 := volume
    let m := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
    have hrAE : ∀ᵐ r ∂m, r ∈ Set.Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    have hrProd : ∀ᵐ z : E3 × ℝ ∂(μ.prod m), z.2 ∈ Set.Ioo (0 : ℝ) 1 :=
      (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := m)
        (measurable_snd measurableSet_Ioo)).2 (Eventually.of_forall fun _ => hrAE)
    have hProdMono : μ.prod m ≤ μ.prod (volume : Measure ℝ) :=
      Measure.prod_mono le_rfl Measure.restrict_le_self
    have hAvgFull : Integrable (fun z : E3 × ℝ => ‖average e H z‖ ^ 3)
        (μ.prod (volume : Measure ℝ)) :=
      (hAvg.norm.pow 3).integrable_of_hasCompactSupport (compactSupport_norm_cube hAvgSupp)
    have hHorizFull : Integrable (fun z : E3 × ℝ => ‖H z‖ ^ 3)
        (μ.prod (volume : Measure ℝ)) :=
      (hContH.norm.pow 3).integrable_of_hasCompactSupport (compactSupport_norm_cube hSuppH)
    have hRadProd : Integrable (fun z : E3 × ℝ => radial z.1 z.2) (μ.prod m) :=
      (hAvgFull.mono_measure hProdMono).congr
        (hrProd.mono fun z hz => (hRadial z.1 z.2 hz.1).symm)
    refine ⟨hRadProd, ?_⟩
    refine integral_mono_ae hRadProd.integral_prod_right (hHorizFull.mono_measure hProdMono).integral_prod_right ?_
    apply hrAE.mono
    intro r hr
    change (∫ x : E3, radial x r) ≤ ∫ x : E3, ‖horizontal x r‖ ^ 3
    rw [show (fun x : E3 => radial x r) = fun x => ‖average e H (x, r)‖ ^ 3
      from funext fun x => hRadial x r hr.1]
    exact hSlice r

#print axioms the_same_unit_ball_p3_flat_collar_has_its_actual_horizontal_trace_bound

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FlatCollarHasItsActualHorizontalTraceBound
