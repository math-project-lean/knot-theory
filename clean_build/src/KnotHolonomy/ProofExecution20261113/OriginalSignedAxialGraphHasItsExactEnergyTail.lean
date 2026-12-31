import KnotHolonomy.ProofExecution20261113.OriginalWeakEndCellsHaveTheirActualSignedTraces
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff
open KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
open private infinite_tail from KnotHolonomy.ProofExecution20261113.OriginalWeakEndCellsHaveTheirActualSignedTraces

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedAxialGraphHasItsExactEnergyTail

universe u

section Primitive

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private theorem axial_cell (t : ℝ) :
    Axial.restrict (Ioc 1 t) = volume.restrict (Ioc 1 t) :=
  Measure.restrict_restrict_of_subset (fun _ ht => ht.1)

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
private theorem signed_local (D : Lp X 2 Axial) (x y : ℝ) :
    IntervalIntegrable D Axial x y := by
  exact ⟨integrableOn_Lp_of_measure_ne_top D (by norm_num) measure_Ioc_lt_top.ne,
    integrableOn_Lp_of_measure_ne_top D (by norm_num) measure_Ioc_lt_top.ne⟩

omit [CompleteSpace X] in
/-- Even to the left of the base point the given primitive has the correct
oriented increments. The reversed interval there has zero axial measure. -/
private theorem signed_increments (σ : ℝ) (a β : ℝ → X) (ha : MemLp a 2 Axial)
    (hstep : ∀ t, β t - β 1 = σ • ∫ s in Ioc 1 t, a s ∂Axial) :
    let D := (ha.const_smul σ).toLp (σ • a)
    ∀ x y : ℝ, β y - β x = ∫ t in x..y, D t ∂Axial := by
  let D := (ha.const_smul σ).toLp (σ • a)
  have rep (y : ℝ) : β y - β 1 = ∫ t in (1 : ℝ)..y, D t ∂Axial := by
    rw [hstep]
    rcases le_total 1 y with hy|hy
    · have eq : (∫ t in Ioc 1 y, D t ∂Axial) = ∫ t in Ioc 1 y, σ • a t ∂Axial :=
        integral_congr_ae (ae_restrict_of_ae (ha.const_smul σ).coeFn_toLp)
      rw [intervalIntegral.integral_of_le hy, eq, integral_smul]
    · have hz : Axial.restrict (Ioc y 1) = 0 := by
        rw [Axial, Measure.restrict_restrict measurableSet_Ioc]
        have he : Ioc y 1 ∩ Ioi 1 = ∅ := by
          exact eq_empty_of_forall_notMem fun t ht => (not_lt_of_ge ht.1.2) ht.2
        rw [he, Measure.restrict_empty]
      rw [intervalIntegral.integral_of_ge hy, hz, Ioc_eq_empty_of_le hy]
      simp
  intro _ x y
  change β y - β x = ∫ t in x..y, D t ∂Axial
  rw [← intervalIntegral.integral_interval_sub_left (signed_local D 1 y)
    (signed_local D 1 x), ← rep, ← rep, sub_sub_sub_cancel_right]

private theorem signed_decay (σ : ℝ) (a β : ℝ → X) (ha : MemLp a 2 Axial)
    (hβ : MemLp β 2 Axial)
    (hstep : ∀ t, β t - β 1 = σ • ∫ s in Ioc 1 t, a s ∂Axial) :
    Tendsto β atTop (𝓝 0) := by
  let D := (ha.const_smul σ).toLp (σ • a)
  have step : ∀ x y : ℝ, β y - β x = ∫ t in x..y, D t ∂Axial :=
    signed_increments σ a β ha hstep
  have lim : Tendsto (fun x : ℝ => ∫ t in Ioi x, ‖β t‖ * ‖D t‖ ∂Axial)
      atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
  have bound : Tendsto (fun x : ℝ =>
      Real.sqrt (2 * ∫ t in Ioi x, ‖β t‖ * ‖D t‖ ∂Axial)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto _).comp (lim.const_mul (2 : ℝ))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ bound
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact Real.le_sqrt_of_sq_le (infinite_tail β D hβ step t ht)

/- Distance domination transfers absolute continuity directly, using the
same finite disjoint families of subintervals and the same choice of δ. -/
omit [InnerProductSpace ℝ X] [CompleteSpace X] in
private theorem dominated_variation (β : ℝ → X) (g : ℝ → ℝ) {T : ℝ}
    (hg : AbsolutelyContinuousOnInterval g 1 T)
    (hdom : ∀ x ∈ uIcc (1 : ℝ) T, ∀ y ∈ uIcc (1 : ℝ) T,
      dist (β x) (β y) ≤ dist (g x) (g y)) :
    AbsolutelyContinuousOnInterval β 1 T := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hg ε hε
  refine ⟨δ, hδ, ?_⟩
  intro family hfamily hlen
  apply lt_of_le_of_lt _ (hd family hfamily hlen)
  exact Finset.sum_le_sum fun i hi =>
    hdom _ (hfamily.1 i hi).1 _ (hfamily.1 i hi).2

/-- Use the real primitive of the speed to control all increments of
the vector-valued primitive. For differentiability on the open ray only
a local identification with the Lebesgue primitive is needed. -/
private theorem primitive_regular (v β : ℝ → X) {T : ℝ} (hT : 1 ≤ T)
    (hv : IntervalIntegrable v volume 1 T)
    (hrep : ∀ t ≥ (1 : ℝ), β t = (∫ s in (1 : ℝ)..t, v s) + β 1) :
    AbsolutelyContinuousOnInterval β 1 T ∧
    (∀ᵐ t ∂volume.restrict (Ioc 1 T), HasDerivAt β (v t) t) := by
  let g := fun t => ∫ s in (1 : ℝ)..t, ‖v s‖
  have hpart (x : ℝ) (hx : x ∈ uIcc (1 : ℝ) T) :
      IntervalIntegrable v volume 1 x := by
    rw [uIcc_of_le hT] at hx
    apply hv.mono_set'
    rw [uIoc_of_le hx.1, uIoc_of_le hT]
    exact Ioc_subset_Ioc_right hx.2
  constructor
  · have hg : AbsolutelyContinuousOnInterval g 1 T :=
      hv.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    apply dominated_variation β g hg
    intro x hx y hy
    have hix := hpart x hx
    have hiy := hpart y hy
    rw [uIcc_of_le hT] at hx hy
    unfold g
    rw [dist_eq_norm, hrep x hx.1, hrep y hy.1, add_sub_add_right_eq_sub,
      intervalIntegral.integral_interval_sub_left hix hiy, Real.dist_eq,
      intervalIntegral.integral_interval_sub_left hix.norm hiy.norm,
      intervalIntegral.abs_intervalIntegral_eq]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans (le_abs_self _)
  · filter_upwards [ae_restrict_of_ae hv.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioc] with t hd ht
    have ht' : t ∈ uIcc (1 : ℝ) T := by
      rw [uIcc_of_le hT]
      exact ⟨ht.1.le, ht.2⟩
    apply ((hd ht' 1 left_mem_uIcc).add_const (β 1)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht.1] with s hs
    exact hrep s (le_of_lt hs)

/-- The L² representative chosen for the signed velocity must now be
removed from the pointwise derivative, on precisely the finite cell
used in the fundamental theorem of calculus. -/
private theorem signed_regular (σ : ℝ) (a β : ℝ → X) (ha : MemLp a 2 Axial)
    (hstep : ∀ t, β t - β 1 = σ • ∫ s in Ioc 1 t, a s ∂Axial)
    (T : ℝ) (hT : 1 ≤ T) :
    AbsolutelyContinuousOnInterval β 1 T ∧
    (∀ᵐ t ∂volume.restrict (Ioc 1 T), HasDerivAt β (σ • a t) t) := by
  let D := (ha.const_smul σ).toLp (σ • a)
  have hv : IntervalIntegrable D volume 1 T := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
    unfold IntegrableOn
    rw [← axial_cell]
    exact (signed_local D 1 T).1
  have hrep (t : ℝ) (ht : 1 ≤ t) : β t = (∫ s in (1 : ℝ)..t, D s) + β 1 := by
    have h := signed_increments σ a β ha hstep 1 t
    rw [intervalIntegral.integral_of_le ht, axial_cell] at h
    rw [intervalIntegral.integral_of_le ht]
    exact sub_eq_iff_eq_add.mp h
  obtain ⟨hac, hd⟩ := primitive_regular D β hT hv hrep
  refine ⟨hac, ?_⟩
  have he : D =ᵐ[volume.restrict (Ioc 1 T)] σ • a := by
    rw [← axial_cell]
    exact ae_restrict_of_ae (ha.const_smul σ).coeFn_toLp
  filter_upwards [hd, he] with t hdt het
  rw [het] at hdt
  exact hdt

end Primitive


section Energy

variable {X H : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Polarization on a bounded ball gives a Lipschitz constant even for
infinite-dimensional graph and target Hilbert spaces. -/
private theorem quadratic_on_ball (R C : X →L[ℝ] H) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K, LipschitzOnWith K (fun x => inner ℝ (R x) (C x))
      (Metric.closedBall (0 : X) B) := by
  let k := 2 * ‖R‖ * ‖C‖ * B
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨⟨k, hk⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hx' : ‖x‖ ≤ B := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hy' : ‖y‖ ≤ B := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  rw [dist_eq_norm, dist_eq_norm]
  have decomp : inner ℝ (R x) (C x) - inner ℝ (R y) (C y) =
      inner ℝ (R (x - y)) (C x) + inner ℝ (R y) (C (x - y)) := by
    rw [map_sub, map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [decomp]
  calc
    _ ≤ ‖R (x - y)‖ * ‖C x‖ + ‖R y‖ * ‖C (x - y)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ ‖R‖ * ‖x - y‖ * (‖C‖ * B) + ‖R‖ * B * (‖C‖ * ‖x - y‖) := by
      have hr := (R.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy' (norm_nonneg R))
      have hc := (C.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx' (norm_nonneg C))
      exact add_le_add
        (mul_le_mul (R.le_opNorm _) hc (norm_nonneg _) (by positivity))
        (mul_le_mul hr (C.le_opNorm _) (norm_nonneg _) (by positivity))
    _ = k * ‖x - y‖ := by unfold k; ring

private theorem energy_ac (R C : X →L[ℝ] H) (σ : ℝ) {β : ℝ → X} {T : ℝ}
    (hac : AbsolutelyContinuousOnInterval β 1 T) :
    AbsolutelyContinuousOnInterval (fun t => σ * inner ℝ (R (β t)) (C (β t))) 1 T := by
  obtain ⟨B, hB⟩ := hac.exists_bound
  have hb := (norm_nonneg _).trans (hB 1 left_mem_uIcc)
  obtain ⟨K, hK⟩ := quadratic_on_ball R C B hb
  have hmap : MapsTo β (uIcc (1 : ℝ) T) (Metric.closedBall 0 B) := by
    intro t ht
    simpa only [Metric.mem_closedBall, dist_zero_right] using hB t ht
  exact (hK.comp_absolutelyContinuousOnInterval hmap hac).const_mul σ

/-- Symmetry makes the two terms in the product rule coincide before
the graph equation is used. This leaves the square of the orientation. -/
private theorem energy_derivative (R C : X →L[ℝ] H)
    (hsym : ∀ x y, inner ℝ (R x) (C y) = inner ℝ (R y) (C x))
    (σ : ℝ) (hσ : σ ^ 2 = 1) {β : ℝ → X} {t : ℝ} {v : X}
    (hd : HasDerivAt β (σ • v) t) (hcv : C (β t) = R v) :
    HasDerivAt (fun s => σ * inner ℝ (R (β s)) (C (β s))) (2 * ‖R v‖ ^ 2) t := by
  have hr : HasDerivAt (fun s => R (β s)) (R (σ • v)) t :=
    R.hasFDerivAt.comp_hasDerivAt t hd
  have hc : HasDerivAt (fun s => C (β s)) (C (σ • v)) t :=
    C.hasFDerivAt.comp_hasDerivAt t hd
  have key : σ * (inner ℝ (R (β t)) (C (σ • v)) + inner ℝ (R (σ • v)) (C (β t))) =
      2 * ‖R v‖ ^ 2 := by
    rw [hsym (β t) (σ • v), hcv, map_smul, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    calc
      _ = σ ^ 2 * (2 * ‖R v‖ ^ 2) := by ring
      _ = _ := by rw [hσ, one_mul]
  rw [← key]
  exact (HasDerivAt.inner ℝ hr hc).const_mul σ

private theorem energy_limit (R C : X →L[ℝ] H) (σ : ℝ) {β : ℝ → X}
    (hβ : Tendsto β atTop (𝓝 0)) :
    Tendsto (fun t => σ * inner ℝ (R (β t)) (C (β t))) atTop (𝓝 0) := by
  have hr := (R.continuous.tendsto _).comp hβ
  have hc := (C.continuous.tendsto _).comp hβ
  simpa only [Function.comp_apply, map_zero, inner_zero_left, mul_zero] using
    (hr.inner (𝕜 := ℝ) hc).const_mul σ

end Energy

/-- The finite-interval identity first gives the whole mass at the base
point. Subtracting a second finite integral gives the tail at every t. -/
private theorem exact_tail (E m : ℝ → ℝ) (hE : Tendsto E atTop (𝓝 0))
    (hm : Integrable m Axial)
    (hcell : ∀ T ≥ (1 : ℝ), AbsolutelyContinuousOnInterval E 1 T ∧
      (∀ᵐ t ∂volume.restrict (Ioc 1 T), HasDerivAt E (m t) t)) :
    ∀ t ≥ (1 : ℝ), E t = -(∫ s in Ioi t, m s) := by
  have finite (T : ℝ) (hT : 1 ≤ T) :
      (∫ s in (1 : ℝ)..T, m s) = E T - E 1 := by
    obtain ⟨hac, hd⟩ := hcell T hT
    rw [← hac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_of_le hT]
    exact integral_congr_ae (hd.mono fun t ht => ht.deriv.symm)
  have hi : IntegrableOn m (Ioi 1) volume := hm
  have hlim : Tendsto (fun T => ∫ s in (1 : ℝ)..T, m s) atTop
      (𝓝 (∫ s in Ioi 1, m s)) := intervalIntegral_tendsto_integral_Ioi 1 hi tendsto_id
  have hbase : (∫ s in Ioi 1, m s) = 0 - E 1 := by
    apply tendsto_nhds_unique hlim
    apply (hE.sub_const (E 1)).congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact (finite T hT).symm
  intro t ht
  have split := intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi ht))
  rw [finite t ht, hbase] at split
  linarith only [split]

/-- Energy balance for either orientation of a symmetric graph on the
axial ray. The representative of the primitive is fixed at every time,
whereas the graph equation is used only almost everywhere. -/
theorem the_signed_axial_graph_has_its_exact_energy_tail :
  ∀ {X H : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (R C : X →L[ℝ] H),
    (∀ x y, inner ℝ (R x) (C y) = inner ℝ (R y) (C x)) →
    ∀ σ : ℝ, σ ^ 2 = 1 → ∀ a β : ℝ → X,
    MemLp a 2 Axial → MemLp β 2 Axial →
    (∀ t, β t - β 1 = σ • ∫ s in Ioc 1 t, a s ∂Axial) →
    (∀ᵐ t ∂Axial, C (β t) = R (a t)) →
    let E := fun t => σ * inner ℝ (R (β t)) (C (β t))
    Tendsto β atTop (𝓝 0) ∧ Tendsto E atTop (𝓝 0) ∧
    (∀ T ≥ (1 : ℝ), AbsolutelyContinuousOnInterval E 1 T ∧
      (∀ᵐ t ∂volume.restrict (Ioc 1 T), HasDerivAt E (2 * ‖R (a t)‖ ^ 2) t)) ∧
    ∀ t ≥ (1 : ℝ), E t = -(∫ s in Ioi t, 2 * ‖R (a s)‖ ^ 2) := by
  intro X H _ _ _ _ _ _ R C hsym σ hσ a β ha hβ hstep hgraph
  let E := fun t => σ * inner ℝ (R (β t)) (C (β t))
  let m := fun t => 2 * ‖R (a t)‖ ^ 2
  have hzero := signed_decay σ a β ha hβ hstep
  have hE : Tendsto E atTop (𝓝 0) := energy_limit R C σ hzero
  have hm : Integrable m Axial :=
    ((R.lipschitzWith.comp_memLp (map_zero R) ha).norm.integrable_sq).const_mul 2
  have hcell (T : ℝ) (hT : 1 ≤ T) :
      AbsolutelyContinuousOnInterval E 1 T ∧
      (∀ᵐ t ∂volume.restrict (Ioc 1 T), HasDerivAt E (m t) t) := by
    obtain ⟨hac, hd⟩ := signed_regular σ a β ha hstep T hT
    refine ⟨energy_ac R C σ hac, ?_⟩
    have hg : ∀ᵐ t ∂volume.restrict (Ioc 1 T), C (β t) = R (a t) := by
      rw [← axial_cell]
      exact ae_restrict_of_ae hgraph
    filter_upwards [hd, hg] with t hdt hgt
    exact energy_derivative R C hsym σ hσ hdt hgt
  exact ⟨hzero, hE, hcell, exact_tail E m hE hm hcell⟩

private theorem checkedExpected :
  ∀ {X H : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (R C : X →L[ℝ] H),
    (∀ x y, inner ℝ (R x) (C y) = inner ℝ (R y) (C x)) →
    ∀ σ : ℝ, σ ^ 2 = 1 → ∀ a β : ℝ → X,
    MemLp a 2 Axial → MemLp β 2 Axial →
    (∀ t, β t - β 1 = σ • ∫ s in Ioc 1 t, a s ∂Axial) →
    (∀ᵐ t ∂Axial, C (β t) = R (a t)) →
    let E := fun t => σ * inner ℝ (R (β t)) (C (β t))
    Tendsto β atTop (𝓝 0) ∧ Tendsto E atTop (𝓝 0) ∧
    (∀ T ≥ (1 : ℝ), AbsolutelyContinuousOnInterval E 1 T ∧
      (∀ᵐ t ∂volume.restrict (Ioc 1 T), HasDerivAt E (2 * ‖R (a t)‖ ^ 2) t)) ∧
    ∀ t ≥ (1 : ℝ), E t = -(∫ s in Ioi t, 2 * ‖R (a s)‖ ^ 2) := the_signed_axial_graph_has_its_exact_energy_tail.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSignedAxialGraphHasItsExactEnergyTail
