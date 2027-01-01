import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
A local primitive of one smooth closed REAL scalar one-form on a ball in
the fixed three-dimensional coordinate space. The formula is the literal
radial interval integral. The derivative bound needed for differentiation
under the integral is supplied from the same compact closed ball.

This is only the local scalar connection edge needed by the actual
boundary caller. It is not a de Rham, Hodge, global potential or period
theory. SOURCE_ONLY until matching kernel-on and recursive-axiom receipts.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Metric
open scoped Topology ContDiff Interval

namespace KnotHolonomy.ContractRevision20261031.FixedLocalClosedScalarPrimitive

abbrev Coordinates := EuclideanSpace ℝ (Fin 3)

def radialPoint (c x : Coordinates) (t : ℝ) : Coordinates :=
  c + t • (x-c)

def radialScalarPrimitive (beta : Coordinates → Coordinates →L[ℝ] ℝ)
    (c x : Coordinates) : ℝ :=
  ∫ t in (0 : ℝ)..1, beta (radialPoint c x t) (x-c)

private def radialDerivative (beta : Coordinates → Coordinates →L[ℝ] ℝ)
    (c x : Coordinates) (t : ℝ) : Coordinates →L[ℝ] ℝ :=
  t • (fderiv ℝ beta (radialPoint c x t) (x-c)) + beta (radialPoint c x t)

private theorem radialPoint_mem_closedBall (c x : Coordinates) (R t : ℝ)
    (hx : x ∈ Metric.closedBall c R) (ht : t ∈ Icc (0 : ℝ) 1) :
    radialPoint c x t ∈ Metric.closedBall c R := by
  have hx' : ‖x-c‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  rw [Metric.mem_closedBall, dist_eq_norm, radialPoint, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  calc
    t * ‖x-c‖ ≤ 1 * ‖x-c‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    _ = ‖x-c‖ := one_mul _
    _ ≤ R := hx'

private theorem radialScalarIntegrand_hasFDerivAt
    (U : Set Coordinates) (hU : IsOpen U)
    (beta : Coordinates → Coordinates →L[ℝ] ℝ) (hb : ContDiffOn ℝ ∞ beta U)
    (hc : ∀ z ∈ U, ∀ v w, fderiv ℝ beta z v w = fderiv ℝ beta z w v)
    (c x : Coordinates) (t : ℝ) (hxt : radialPoint c x t ∈ U) :
    HasFDerivAt (fun y => beta (radialPoint c y t) (y-c))
      (radialDerivative beta c x t) x := by
  have hb' : HasFDerivAt beta (fderiv ℝ beta (radialPoint c x t))
      (radialPoint c x t) :=
    ((hb.contDiffAt (hU.mem_nhds hxt)).differentiableAt (by simp)).hasFDerivAt
  have hp : HasFDerivAt (fun y : Coordinates => radialPoint c y t)
      (t • ContinuousLinearMap.id ℝ Coordinates) x := by
    simpa only [radialPoint,Pi.smul_apply,id_eq] using (((hasFDerivAt_id x).sub_const c).const_smul t).const_add c
  have hv := (hb'.comp x hp).clm_apply ((hasFDerivAt_id x).sub_const c)
  refine hv.congr_fderiv ?_
  ext v
  simp only [radialDerivative, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul,Function.comp_apply,id_eq]
  rw [hc _ hxt v (x-c)]
  ring

/-- The local radial integral differentiates to the same closed one-form.
Both uniform bounds are constructed on the original compact closed ball;
no bound or differentiability of an unknown field is added as input. -/
theorem radialScalarPrimitive_hasFDerivAt
    (U : Set Coordinates) (hU : IsOpen U)
    (beta : Coordinates → Coordinates →L[ℝ] ℝ) (hb : ContDiffOn ℝ ∞ beta U)
    (hc : ∀ z ∈ U, ∀ v w, fderiv ℝ beta z v w = fderiv ℝ beta z w v)
    (c : Coordinates) (R : ℝ) (hR : 0 < R) (hRU : Metric.closedBall c R ⊆ U)
    (x : Coordinates) (hx : x ∈ Metric.ball c R) :
    HasFDerivAt (radialScalarPrimitive beta c) (beta x) x := by
  let F : Coordinates → ℝ → ℝ := fun y t => beta (radialPoint c y t) (y-c)
  let D : Coordinates → ℝ → Coordinates →L[ℝ] ℝ := radialDerivative beta c
  have hbc : ContinuousOn beta U := hb.continuousOn
  have hdc : ContinuousOn (fderiv ℝ beta) U := hb.continuousOn_fderiv_of_isOpen hU (by simp)
  have hcompact : IsCompact (Metric.closedBall c R) := isCompact_closedBall c R
  obtain ⟨B0,hB0,hbound0⟩ :=
    (hcompact.image_of_continuousOn (hbc.mono hRU)).isBounded.exists_pos_norm_le
  have hcompactDerivative : IsCompact ((fderiv ℝ beta) '' Metric.closedBall c R) :=
    hcompact.image_of_continuousOn (hdc.mono hRU)
  have hboundedDerivative : Bornology.IsBounded ((fderiv ℝ beta) '' Metric.closedBall c R) :=
    IsCompact.isBounded (α := Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ) hcompactDerivative
  obtain ⟨B1,hB1,hbound1⟩ := hboundedDerivative.exists_pos_norm_le
  have hpath (y : Coordinates) (hy : y ∈ Metric.closedBall c R) (t : ℝ)
      (ht : t ∈ Icc (0 : ℝ) 1) : radialPoint c y t ∈ U :=
    hRU (radialPoint_mem_closedBall c y R t hy ht)
  have hFc (y : Coordinates) (hy : y ∈ Metric.closedBall c R) :
      ContinuousOn (F y) (Icc (0 : ℝ) 1) := by
    exact (hbc.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      (fun t ht => hpath y hy t ht)).clm_apply continuousOn_const
  have hDc (y : Coordinates) (hy : y ∈ Metric.closedBall c R) :
      ContinuousOn (D y) (Icc (0 : ℝ) 1) := by
    have hbpath := hbc.comp
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      (fun t ht => hpath y hy t ht)
    have hdpath := hdc.comp
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      (fun t ht => hpath y hy t ht)
    exact (continuousOn_id.smul (hdpath.clm_apply continuousOn_const)).add hbpath
  have hbound (y : Coordinates) (hy : y ∈ Metric.closedBall c R) (t : ℝ)
      (ht : t ∈ Icc (0 : ℝ) 1) : ‖D y t‖ ≤ B1*R+B0 := by
    have hq := radialPoint_mem_closedBall c y R t hy ht
    have hb0 : ‖beta (radialPoint c y t)‖ ≤ B0 := hbound0 _ (mem_image_of_mem beta hq)
    have hb1 : ‖fderiv ℝ beta (radialPoint c y t)‖ ≤ B1 :=
      hbound1 _ (mem_image_of_mem (fderiv ℝ beta) hq)
    have hy' : ‖y-c‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
    have he : ‖fderiv ℝ beta (radialPoint c y t) (y-c)‖ ≤ B1*R :=
      ((fderiv ℝ beta (radialPoint c y t)).le_opNorm (y-c)).trans
        (mul_le_mul hb1 hy' (norm_nonneg _) hB1.le)
    calc
      ‖D y t‖ ≤ ‖t • fderiv ℝ beta (radialPoint c y t) (y-c)‖ +
          ‖beta (radialPoint c y t)‖ := norm_add_le _ _
      _ = t*‖fderiv ℝ beta (radialPoint c y t) (y-c)‖ +
          ‖beta (radialPoint c y t)‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      _ ≤ ‖fderiv ℝ beta (radialPoint c y t) (y-c)‖ +
          ‖beta (radialPoint c y t)‖ := by
        exact add_le_add (by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right ht.2 (norm_nonneg
              (fderiv ℝ beta (radialPoint c y t) (y-c)))) le_rfl
      _ ≤ B1*R+B0 := add_le_add he hb0
  have hx' : x ∈ Metric.closedBall c R := Metric.ball_subset_closedBall hx
  have hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y)
      (volume.restrict (Ι (0 : ℝ) 1)) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    simpa only [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using
      ((hFc y (Metric.ball_subset_closedBall hy)).mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc
  have hDmeas : AEStronglyMeasurable (D x) (volume.restrict (Ι (0 : ℝ) 1)) := by
    simpa only [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using
      ((hDc x hx').mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hderiv : HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, F y t)
      (∫ t in (0 : ℝ)..1, D x t) x :=
    intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := Metric.ball c R) (bound := fun _ => B1*R+B0)
      (isOpen_ball.mem_nhds hx) hmeas
      ((hFc x hx').intervalIntegrable_of_Icc (by norm_num)) hDmeas
      (Filter.Eventually.of_forall (fun t ht y hy =>
        hbound y (Metric.ball_subset_closedBall hy) t (by
          have ht' : t ∈ Ioc (0 : ℝ) 1 := by
            simpa only [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
          exact ⟨ht'.1.le,ht'.2⟩)))
      (intervalIntegrable_const)
      (Filter.Eventually.of_forall (fun t ht y hy =>
        radialScalarIntegrand_hasFDerivAt U hU beta hb hc c y t
          (hpath y (Metric.ball_subset_closedBall hy) t (by
            have ht' : t ∈ Ioc (0 : ℝ) 1 := by
              simpa only [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
            exact ⟨ht'.1.le,ht'.2⟩))))
  have htime (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t => t • beta (radialPoint c x t)) (D x t) t := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
    have hb' := ((hb.contDiffAt (hU.mem_nhds (hpath x hx' t ht'))).differentiableAt (by simp)).hasFDerivAt
    have hp : HasDerivAt (radialPoint c x) (x-c) t := by
      change HasDerivAt (fun r : ℝ => c + r • (x-c)) (x-c) t
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id t).smul_const (x-c)).const_add c
    have hd := hb'.comp_hasDerivAt t hp
    simpa only [D,radialDerivative,Function.comp_def,Pi.smul_def',Pi.smul_apply,id_eq,one_smul] using
      (hasDerivAt_id t).smul hd
  have he : (∫ t in (0 : ℝ)..1, D x t) = beta x := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt htime
      ((hDc x hx').intervalIntegrable_of_Icc (by norm_num))
    simpa [radialPoint] using hh
  exact hderiv.congr_fderiv he

/-- Only the chosen three-dimensional ball is used. The primitive is
normalized at the same centre and is smooth there because its derivative
is exactly the original smooth scalar one-form. -/
theorem exists_local_scalar_primitive
    (U : Set Coordinates) (hU : IsOpen U)
    (beta : Coordinates → Coordinates →L[ℝ] ℝ) (hb : ContDiffOn ℝ ∞ beta U)
    (hc : ∀ z ∈ U, ∀ v w, fderiv ℝ beta z v w = fderiv ℝ beta z w v)
    (c : Coordinates) (hcU : c ∈ U) :
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall c R ⊆ U ∧
      ContDiffOn ℝ ∞ (radialScalarPrimitive beta c) (Metric.ball c R) ∧
      radialScalarPrimitive beta c c = 0 ∧
      ∀ x ∈ Metric.ball c R, HasFDerivAt (radialScalarPrimitive beta c) (beta x) x := by
  obtain ⟨R,hR,hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hcU)
  have hd := radialScalarPrimitive_hasFDerivAt U hU beta hb hc c R hR hRU
  refine ⟨R,hR,hRU,?_,?_,hd⟩
  · apply (contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).mpr
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,?_⟩
    exact (hb.mono (Metric.ball_subset_closedBall.trans hRU)).congr
      (fun x hx => (hd x hx).fderiv)
  · simp [radialScalarPrimitive]

#print axioms radialPoint_mem_closedBall
#print axioms radialScalarIntegrand_hasFDerivAt
#print axioms radialScalarPrimitive_hasFDerivAt
#print axioms exists_local_scalar_primitive
end KnotHolonomy.ContractRevision20261031.FixedLocalClosedScalarPrimitive
end
