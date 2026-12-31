import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal NNReal BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13700000
set_option synthInstance.maxHeartbeats 510000
set_option maxRecDepth 10000
open scoped Matrix
set_option maxHeartbeats 26300000
set_option maxRecDepth 14000

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoSlitTargetHasTheExactVolumeAndEveryInteriorTestVanishesAtItsCuts

private theorem polar_slit {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff_arg.mpr
  constructor
  · rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
    have he : toIocMod Real.two_pi_pos (-Real.pi) θ = θ := by
      rw [toIocMod_eq_self]
      exact ⟨hθ.1, by linarith [hθ.2]⟩
    rw [he]
    exact hθ.2.ne
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)

private theorem slit_angle {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z.arg ∈ Ioo (-Real.pi) Real.pi :=
  ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hz)⟩

theorem the_true_open_angle_box_has_volume_four_pi_squared_and_each_compact_interior_test_vanishes_locally_across_the_actual_slits :
  let E := Fin 3 → ℝ
    let V : Set E := {y | y 0 ∈ Ioo (0 : ℝ) 1 ∧
      y 1 ∈ Ioo (-Real.pi) Real.pi ∧ y 2 ∈ Ioo (-Real.pi) Real.pi}
    IsOpen V ∧ Convex ℝ V ∧ V.Nonempty ∧ volume V ≠ ⊤ ∧
    (volume V).toReal = 4 * Real.pi ^ 2 ∧
    ∀ (ν : ℕ) (U : Set E) (a b h : E → ℂ) (κ η : ℂ), 0 < ν → IsOpen U →
      ContinuousOn a U → ContinuousOn b U → ContinuousOn h U →
      ‖κ‖ = 1 → ‖η‖ = 1 →
      (∀ x ∈ U, Complex.normSq (a x) + Complex.normSq (b x) = 1 ∧ ‖h x‖ = 1) →
      let F : E → E := fun y =>
        ![Complex.normSq (a y), Complex.arg (κ * a y), Complex.arg (η * h y * b y ^ ν)]
      let W : Set E := {x | x ∈ U ∧ κ * a x ∈ Complex.slitPlane ∧
        η * h x * b x ^ ν ∈ Complex.slitPlane}
      IsOpen W ∧ W ⊆ U ∧ MapsTo F W V ∧
      ∀ φ : E → ℝ, HasCompactSupport φ → tsupport φ ⊆ V →
        (∀ x ∈ U, x ∉ W → ∀ᶠ y in 𝓝 x, y ∈ W → φ (F y) = 0) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ W, φ (F x) ≠ 0 →
          δ ≤ Complex.normSq (a x) ∧ Complex.normSq (a x) ≤ 1 - δ := by
  intro E V
  let lo : E := ![0, -Real.pi, -Real.pi]
  let hi : E := ![1, Real.pi, Real.pi]
  have hp := Real.pi_pos
  have hle : lo ≤ hi := by
    intro i
    fin_cases i
    · exact zero_le_one
    · exact (neg_nonpos.mpr hp.le).trans hp.le
    · exact (neg_nonpos.mpr hp.le).trans hp.le
  have hbox : V = Set.pi univ (fun i => Ioo (lo i) (hi i)) := by
    ext y
    constructor
    · intro hy i _
      fin_cases i
      · exact hy.1
      · exact hy.2.1
      · exact hy.2.2
    · exact fun hy => ⟨hy 0 (mem_univ _), hy 1 (mem_univ _), hy 2 (mem_univ _)⟩
  have hv : (volume V).toReal = 4 * Real.pi ^ 2 := by
    rw [hbox, Real.volume_pi_Ioo_toReal hle, Fin.prod_univ_three]
    change (1 - 0) * (Real.pi - -Real.pi) * (Real.pi - -Real.pi) = _
    ring
  refine ⟨?_, ?_, ?_, ?_, hv, ?_⟩
  · rw [hbox]
    exact isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  · rw [hbox]
    exact convex_pi (fun _ _ => convex_Ioo _ _)
  · refine ⟨![1 / 2, 0, 0], ?_⟩
    have h0 : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := ⟨neg_lt_zero.mpr hp, hp⟩
    exact ⟨show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num [Set.mem_Ioo], h0, h0⟩
  · intro htop
    rw [htop, ENNReal.toReal_top] at hv
    exact (show 0 < 4 * Real.pi ^ 2 by positivity).ne hv
  intro ν U a b h κ η hν hU ha hb hh hκ hη hn F W
  let Q : E → ℂ × ℂ := fun x => (κ * a x, η * h x * b x ^ ν)
  have hQ : ContinuousOn Q U := by
    have hc₁ : ContinuousOn (fun _ : E => κ) U := continuousOn_const
    have hc₂ : ContinuousOn (fun _ : E => η) U := continuousOn_const
    exact (hc₁.mul ha).prodMk ((hc₂.mul hh).mul (hb.pow ν))
  have hopen : IsOpen W :=
    hQ.isOpen_inter_preimage hU (Complex.isOpen_slitPlane.prod Complex.isOpen_slitPlane)
  have hmaps : MapsTo F W V := by
    intro x hx
    have ha₀ : a x ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hx.2.1)
    have hb₀ : b x ≠ 0 :=
      (pow_ne_zero_iff hν.ne').mp (right_ne_zero_of_mul (Complex.slitPlane_ne_zero hx.2.2))
    have ha' := Complex.normSq_pos.mpr ha₀
    have hb' := Complex.normSq_pos.mpr hb₀
    have ht : Complex.normSq (a x) < 1 := by linarith [(hn x hx.1).1]
    exact ⟨⟨ha', ht⟩, slit_angle hx.2.1, slit_angle hx.2.2⟩
  refine ⟨hopen, fun _ hx => hx.1, hmaps, ?_⟩
  intro φ hφ hsub
  have hc : IsCompact (tsupport φ) := hφ
  constructor
  · let R : E → ℂ × ℂ := fun y =>
      ((Real.sqrt (y 0) : ℂ) * Complex.exp ((y 1 : ℂ) * Complex.I),
       ((Real.sqrt (1 - y 0) ^ ν : ℝ) : ℂ) * Complex.exp ((y 2 : ℂ) * Complex.I))
    have hR : Continuous R := by
      unfold R
      fun_prop
    have hre : ∀ y ∈ U, R (F y) = Q y := by
      intro y hy
      have hr₁ : Real.sqrt (Complex.normSq (a y)) = ‖κ * a y‖ := by
        rw [← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _), norm_mul, hκ, one_mul]
      have hr₂ : Real.sqrt (1 - Complex.normSq (a y)) ^ ν = ‖η * h y * b y ^ ν‖ := by
        have he : 1 - Complex.normSq (a y) = Complex.normSq (b y) := by
          linarith [(hn y hy).1]
        rw [he, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _), norm_mul, norm_mul,
          hη, (hn y hy).2, norm_pow, one_mul, one_mul]
      apply Prod.ext
      · change (Real.sqrt (Complex.normSq (a y)) : ℂ) *
          Complex.exp ((Complex.arg (κ * a y) : ℂ) * Complex.I) = κ * a y
        rw [hr₁, Complex.norm_mul_exp_arg_mul_I]
      · change ((Real.sqrt (1 - Complex.normSq (a y)) ^ ν : ℝ) : ℂ) *
          Complex.exp ((Complex.arg (η * h y * b y ^ ν) : ℂ) * Complex.I) = η * h y * b y ^ ν
        rw [hr₂, Complex.norm_mul_exp_arg_mul_I]
    intro x hx hxW
    have hout : Q x ∈ (R '' tsupport φ)ᶜ := by
      rintro ⟨y, hy, he⟩
      have hyV := hsub hy
      have hs : Q x ∈ Complex.slitPlane ×ˢ Complex.slitPlane := by
        rw [← he]
        exact ⟨polar_slit (Real.sqrt_pos.mpr hyV.1.1) hyV.2.1,
          polar_slit (pow_pos (Real.sqrt_pos.mpr (sub_pos.mpr hyV.1.2)) ν) hyV.2.2⟩
      exact hxW ⟨hx, hs.1, hs.2⟩
    have hev : ∀ᶠ y in 𝓝 x, Q y ∈ (R '' tsupport φ)ᶜ :=
      (hQ.continuousAt (hU.mem_nhds hx)) ((hc.image hR).isClosed.isOpen_compl.mem_nhds hout)
    filter_upwards [hev] with y hy hyW
    by_contra hne
    exact hy ⟨F y, subset_tsupport φ hne, hre y hyW.1⟩
  · by_cases hs : (tsupport φ).Nonempty
    · let d : E → ℝ := fun y => min (y 0) (1 - y 0)
      have hd : Continuous d := (continuous_apply 0).min (continuous_const.sub (continuous_apply 0))
      obtain ⟨y, hy, hmin⟩ := hc.exists_isMinOn hs hd.continuousOn
      have hyV := hsub hy
      refine ⟨d y, lt_min hyV.1.1 (sub_pos.mpr hyV.1.2), ?_⟩
      intro x _ hx
      have hm : ∀ z ∈ tsupport φ, d y ≤ d z := hmin
      have hle' : d y ≤ min (Complex.normSq (a x)) (1 - Complex.normSq (a x)) :=
        hm (F x) (subset_tsupport φ hx)
      obtain ⟨h₁, h₂⟩ := le_min_iff.mp hle'
      exact ⟨h₁, by linarith⟩
    · exact ⟨1, one_pos, fun x _ hx => (hs ⟨F x, subset_tsupport φ hx⟩).elim⟩

end KnotHolonomy.ProofExecution20261113.OriginalTwoSlitTargetHasTheExactVolumeAndEveryInteriorTestVanishesAtItsCuts
