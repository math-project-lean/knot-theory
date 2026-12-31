import KnotHolonomy.ProofExecution20261113.OriginalWeakEndCellsDetermineTheSameSignedPrimitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ZeroAtInfty ENNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakEndCellsHaveTheirActualSignedTraces

universe u

open KnotHolonomy.ProofExecution20261113

private theorem weighted_CS {ν : Measure ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (pf : ∀ t, 0 ≤ f t) (pg : ∀ t, 0 ≤ g t) :
    (∫ t, f t * g t ∂ν) ≤ Real.sqrt (∫ t, (f t)^2 ∂ν) * Real.sqrt (∫ t, (g t)^2 ∂ν) := by
  have aux := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall pf) (Eventually.of_forall pg)
    (by simpa using hf) (by simpa using hg)
  simpa only [Real.sqrt_eq_rpow,one_div,Real.rpow_two] using aux

section Curve
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem local_integrable (D : Lp H 2 Axial) (a b : ℝ) :
    IntervalIntegrable D Axial a b := by
  exact ⟨integrableOn_Lp_of_measure_ne_top D (by norm_num) measure_Ioc_lt_top.ne,
    integrableOn_Lp_of_measure_ne_top D (by norm_num) measure_Ioc_lt_top.ne⟩

omit [CompleteSpace H] in
private theorem modulus (D : Lp H 2 Axial) (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ‖∫ r in a..b, D r ∂Axial‖ ≤ Real.sqrt |b-a| *
      Real.sqrt (∫ r in Ioc (min a b) (max a b), ‖D r‖ ^ 2 ∂Axial) := by
  let S := Ioc (min a b) (max a b)
  let ν := Axial.restrict S
  have ev : ν = volume.restrict S :=
    Measure.restrict_restrict_of_subset (fun _ h => (le_min ha hb).trans_lt h.1)
  let : IsFiniteMeasure ν := ⟨by rw [ev,Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have len : ν.real univ = |b-a| := by
    rw [measureReal_def,ev,Measure.restrict_apply_univ,Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max))]
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [min_eq_right h,max_eq_left h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  have h := weighted_CS (memLp_const (μ := ν) (p := 2) (1 : ℝ))
    ((Lp.memLp D).restrict S).norm (fun _ => zero_le_one) (fun t => norm_nonneg (D t))
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  change (∫ t, ‖D t‖ ∂ν) ≤ Real.sqrt |b-a| * Real.sqrt (∫ t, ‖D t‖ ^ 2 ∂ν)
  simpa only [one_pow,one_mul,integral_const,smul_eq_mul,mul_one,len] using h

omit [CompleteSpace H] in
private theorem supporting_vector (x : H) :
    ∃ e : H, ‖e‖ ≤ 1 ∧ inner ℝ e x = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨0,by simp,by simp [hx]⟩
  have h := norm_ne_zero_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x,?_,?_⟩
  · simp [norm_smul,h]
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,inv_mul_cancel₀ h,one_mul]


/-- Project the primitive onto a norming direction at the left endpoint.
The real product rule controls the loss in squared norm on the interval. -/
private theorem projected_loss (T : ℝ → H) (D : Lp H 2 Axial)
    (step : ∀ x y : ℝ, T y - T x = ∫ t in x..y, D t ∂Axial)
    (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hi : Integrable (fun t => ‖T t‖ * ‖D t‖) Axial) :
    ‖T a‖^2 - ‖T b‖^2 ≤ 2 * ∫ t in Ioc a b, ‖T t‖ * ‖D t‖ ∂Axial := by
  obtain ⟨e,he,heq⟩ := supporting_vector (T a)
  have bound (x : H) : ‖inner ℝ e x‖ ≤ ‖x‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) he)
  let g := fun t => inner ℝ e (D t)
  let f := fun x : ℝ => ‖T a‖ + ∫ t in a..x, g t
  have cell (x : ℝ) : Axial.restrict (Ioc a x) = volume.restrict (Ioc a x) :=
    Measure.restrict_restrict_of_subset (fun _ h => ha.trans_lt h.1)
  have hax (x : ℝ) : Integrable (fun t => D t) (volume.restrict (Ioc a x)) := by
    rw [← cell x]
    exact (local_integrable D a x).1
  have hf (x : ℝ) (hx : a ≤ x) : f x = inner ℝ e (T x) := by
    dsimp only [f,g]
    rw [intervalIntegral.integral_of_le hx, integral_inner (hax x)]
    have eq := step a x
    rw [intervalIntegral.integral_of_le hx, cell x] at eq
    rw [← eq, inner_sub_right, heq, add_sub_cancel]
  have hg : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 ((hax b).const_inner e)
  have ac : AbsolutelyContinuousOnInterval f a b :=
    (show LipschitzOnWith 0 (fun _ : ℝ => ‖T a‖) (uIcc a b) from fun _ _ _ _ => by simp).absolutelyContinuousOnInterval.add
      (hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have prod := ac.integral_deriv_mul_eq_sub ac
  rw [intervalIntegral.integral_of_le hab] at prod
  have est : ‖f b * f b - f a * f a‖ ≤
      2 * ∫ t in Ioc a b, ‖T t‖ * ‖D t‖ ∂Axial := by
    rw [← prod, ← integral_const_mul, cell b]
    have hi' : Integrable (fun t => 2 * (‖T t‖ * ‖D t‖)) (volume.restrict (Ioc a b)) := by
      rw [← cell b]
      exact (hi.const_mul 2).integrableOn
    apply norm_integral_le_of_norm_le hi'
    filter_upwards [ae_restrict_of_ae hg.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioc] with t ht hmem
    have hmem' : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨hmem.1.le,hmem.2⟩
    have hd : deriv f t = g t :=
      ((ht hmem' a left_mem_uIcc).const_add ‖T a‖).deriv
    rw [hd,hf t hmem.1.le,mul_comm (g t),← two_mul, norm_mul, norm_mul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (bound _) (bound _) (norm_nonneg _) (norm_nonneg _)) (by norm_num)
  have hfb : f b ^ 2 ≤ ‖T b‖ ^ 2 := by
    rw [hf b hab]
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _)
      (bound (T b)) 2
  rw [Real.norm_eq_abs,hf a le_rfl,heq] at est
  linarith only [hfb, (neg_le_abs _).trans est]

private theorem infinite_tail (T : ℝ → H) (D : Lp H 2 Axial)
    (hT : MemLp T 2 Axial)
    (step : ∀ x y : ℝ, T y - T x = ∫ t in x..y, D t ∂Axial)
    (a : ℝ) (ha : 1 ≤ a) :
    ‖T a‖^2 ≤ 2 * ∫ t in Ioi a, ‖T t‖ * ‖D t‖ ∂Axial := by
  have hi := hT.norm.integrable_mul (Lp.memLp D).norm
  by_contra! h
  have hfin := hT.norm.integrable_sq.measure_norm_ge_lt_top (sub_pos.mpr h)
  have inf : Axial (Ioi a) = ∞ := by
    rw [Axial,Measure.restrict_apply measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi ha),Real.volume_Ioi]
  apply hfin.not_ge
  rw [← inf]
  apply measure_mono
  intro b hb
  have hsmall : (∫ t in Ioc a b, ‖T t‖ * ‖D t‖ ∂Axial) ≤
      ∫ t in Ioi a, ‖T t‖ * ‖D t‖ ∂Axial :=
    setIntegral_mono_set hi.integrableOn
      (Eventually.of_forall fun t => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Eventually.of_forall fun _ ht => ht.1)
  change _ ≤ ‖‖T b‖^2‖
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  linarith only [projected_loss T D step a b ha (le_of_lt hb) hi,hsmall]

end Curve

theorem the_same_weak_cells_have_their_signed_traces :
  ∀ {Q : Type u} [MeasurableSpace Q] {μ : Measure Q} (σ : ℝ) (U V : AxialSlice μ),
    (∀ l r : ℝ, 1 < l → l ≤ r → HasActualWeakTimeOnCell l r σ U V) →
    ∃ w : Lp ℝ 2 μ, (∀ᵐ t ∂Axial, U t - w = σ • ∫ s in Ioc 1 t, V s ∂Axial) ∧
      let D := σ • V;
      ∃ Tr : C₀(↥(Ici (1 : ℝ)),Lp ℝ 2 μ),
        Tr ⟨1,mem_Ici.mpr le_rfl⟩ = w ∧
        (∀ᵐ r ∂Axial, ∀ hr : 1 ≤ r, Tr ⟨r,hr⟩ = U r) ∧
        (∀ s t : ↥(Ici (1 : ℝ)),
          IntervalIntegrable (D : ℝ → Lp ℝ 2 μ) Axial s.val t.val ∧
          Tr t - Tr s = (∫ r in s.val..t.val, D r ∂Axial) ∧
          ‖Tr t - Tr s‖ ≤ Real.sqrt |t.val-s.val| *
            Real.sqrt (∫ r in Ioc (min s.val t.val) (max s.val t.val), ‖D r‖ ^ 2 ∂Axial)) ∧
        (∀ s : ↥(Ici (1 : ℝ)), ‖Tr s‖ ^ 2 ≤
          2 * Real.sqrt (∫ r in Ioi s.val, ‖U r‖ ^ 2 ∂Axial) *
            Real.sqrt (∫ r in Ioi s.val, ‖D r‖ ^ 2 ∂Axial)) ∧
        Tendsto (fun s : ↥(Ici (1 : ℝ)) => Tr s) atTop (𝓝 0) := by
  intro Q _ μ σ U V weak
  obtain ⟨w,hw⟩ := OriginalWeakEndCellsDetermineTheSameSignedPrimitive.the_same_weak_end_cells_determine_the_signed_primitive σ U V weak
  refine ⟨w,hw,?_⟩
  let D := σ • V
  let T (r : ℝ) := (∫ t in (1 : ℝ)..r, D t ∂Axial) + w
  have cont : Continuous T :=
    (intervalIntegral.continuous_primitive (local_integrable D) 1).add continuous_const
  have rep : T =ᵐ[Axial] U := by
    filter_upwards [hw,ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with r hr hr'
    have eq : (∫ t in Ioc 1 r, D t ∂Axial) = ∫ t in Ioc 1 r, σ • V t ∂Axial :=
      integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul σ V))
    unfold T
    rw [intervalIntegral.integral_of_le (le_of_lt hr'), eq, integral_smul, ← hr, sub_add_cancel]
  have hT : MemLp T 2 Axial := (Lp.memLp U).ae_eq rep.symm
  have step (x y : ℝ) : T y - T x = ∫ t in x..y, D t ∂Axial := by
    unfold T
    rw [add_sub_add_right_eq_sub,sub_eq_iff_eq_add',intervalIntegral.integral_add_adjacent_intervals
      (local_integrable D 1 x) (local_integrable D x y)]
  have decay : Tendsto (fun a : ↥(Ici (1 : ℝ)) => T a.val) atTop (𝓝 0) := by
    have lim : Tendsto (fun a : ℝ => ∫ t in Ioi a, ‖T t‖ * ‖D t‖ ∂Axial) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero tendsto_id
    have proj : Tendsto (Subtype.val : ↥(Ici (1 : ℝ)) → ℝ) atTop atTop :=
      tendsto_Ici_atTop.mp tendsto_id
    have up : Tendsto (fun a : ↥(Ici (1 : ℝ)) =>
        Real.sqrt (2 * ∫ t in Ioi a.val, ‖T t‖ * ‖D t‖ ∂Axial)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero,Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto _).comp (((lim.comp proj).const_mul (2:ℝ)))
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun a =>
      Real.le_sqrt_of_sq_le (infinite_tail T D hT step a.val a.property)) up
  let Tr : C₀(↥(Ici (1 : ℝ)),Lp ℝ 2 μ) :=
    ⟨⟨fun s => T s.val,cont.comp continuous_subtype_val⟩,by
      let : CompactIccSpace (↥(Ici (1 : ℝ))) := ⟨fun {x y} =>
        (isClosed_Ici (a := (1:ℝ))).isClosedEmbedding_subtypeVal.isCompact_preimage
          (isCompact_Icc (a := x.val) (b := y.val))⟩
      rw [cocompact_eq_atTop]
      exact decay⟩
  refine ⟨Tr,?_,?_,?_,?_,decay⟩
  · change T 1 = w
    simp [T]
  · exact rep.mono fun _ hr _ => hr
  · intro s t
    refine ⟨local_integrable D s.val t.val,step s.val t.val,?_⟩
    change ‖T t.val - T s.val‖ ≤ _
    rw [step]
    exact modulus D s.val t.val s.property t.property
  · intro s
    have bound := infinite_tail T D hT step s.val s.property
    have eq : (∫ t in Ioi s.val, ‖T t‖ * ‖D t‖ ∂Axial) =
        ∫ t in Ioi s.val, ‖U t‖ * ‖D t‖ ∂Axial := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae rep] with t ht
      rw [ht]
    rw [eq] at bound
    refine bound.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (weighted_CS ((Lp.memLp U).restrict (Ioi s.val)).norm ((Lp.memLp D).restrict (Ioi s.val)).norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) (by norm_num)

private theorem checkedExpected :
  ∀ {Q : Type u} [MeasurableSpace Q] {μ : Measure Q} (σ : ℝ) (U V : AxialSlice μ),
    (∀ l r : ℝ, 1 < l → l ≤ r → HasActualWeakTimeOnCell l r σ U V) →
    ∃ w : Lp ℝ 2 μ, (∀ᵐ t ∂Axial, U t - w = σ • ∫ s in Ioc 1 t, V s ∂Axial) ∧
      let D := σ • V;
      ∃ Tr : C₀(↥(Ici (1 : ℝ)),Lp ℝ 2 μ),
        Tr ⟨1,mem_Ici.mpr le_rfl⟩ = w ∧
        (∀ᵐ r ∂Axial, ∀ hr : 1 ≤ r, Tr ⟨r,hr⟩ = U r) ∧
        (∀ s t : ↥(Ici (1 : ℝ)),
          IntervalIntegrable (D : ℝ → Lp ℝ 2 μ) Axial s.val t.val ∧
          Tr t - Tr s = (∫ r in s.val..t.val, D r ∂Axial) ∧
          ‖Tr t - Tr s‖ ≤ Real.sqrt |t.val-s.val| *
            Real.sqrt (∫ r in Ioc (min s.val t.val) (max s.val t.val), ‖D r‖ ^ 2 ∂Axial)) ∧
        (∀ s : ↥(Ici (1 : ℝ)), ‖Tr s‖ ^ 2 ≤
          2 * Real.sqrt (∫ r in Ioi s.val, ‖U r‖ ^ 2 ∂Axial) *
            Real.sqrt (∫ r in Ioi s.val, ‖D r‖ ^ 2 ∂Axial)) ∧
        Tendsto (fun s : ↥(Ici (1 : ℝ)) => Tr s) atTop (𝓝 0) := the_same_weak_cells_have_their_signed_traces.{u}

end KnotHolonomy.ProofExecution20261113.OriginalWeakEndCellsHaveTheirActualSignedTraces
