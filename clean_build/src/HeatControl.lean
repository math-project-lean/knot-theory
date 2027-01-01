import ApproximateIndex

/-! A compact approximation at one small positive time estimates the
identity modulo the first derivative. No spectral resolution is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1150000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
open Filter Topology Set
open scoped RealInnerProductSpace BigOperators InnerProductSpace
namespace Knot036.ShortIndex
open ContinuousLinearMap
variable {ι κ H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {T M t : ℝ}

theorem choose_time (hT : 0 < T) (hM : 0 ≤ M) :
    ∃ t ∈ Ioc 0 T, t ≤ 1 ∧ 4*M*Real.sqrt t ≤ 1/2 := by
  let r := (8*(M+1))⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨min T (min 1 (r^2)),⟨by positivity,min_le_left _ _⟩,
    (min_le_right _ _).trans (min_le_left _ _),?_⟩
  have hh := Real.sqrt_le_sqrt (show min T (min 1 (r^2)) ≤ r^2 from
    (min_le_right _ _).trans (min_le_right _ _))
  rw [Real.sqrt_sq hr.le] at hh
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*M)).trans
  unfold r
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith

theorem heat_control {A : Approximation H} {e : HilbertBasis ι ℝ H}
    (h : Bounds A e T M) (ht : t ∈ Ioc 0 T) (h1 : t ≤ 1)
    (hsmall : 4*M*Real.sqrt t ≤ 1/2) (x : H) (a : ℝ) (ha : 0 ≤ a)
    (hL : ∀ s ∈ Ioc 0 t, |⟪A.L s x,x⟫_ℝ| ≤ M / Real.sqrt s * ‖x‖ * a) :
    ‖x‖ ≤ 2*‖A.U t x‖ + a := by
  have hM := h.nonneg
  let F : ℝ → ℝ := fun s => ⟪A.U s x,x⟫_ℝ
  let c := M * ‖x‖ * (‖x‖+a)
  have hc : 0 ≤ c := by unfold c; positivity
  have hcont : ContinuousOn F (Icc 0 t) :=
    ((A.continuous x).mono (Icc_subset_Ici_self)).inner continuousOn_const
  have he : |F t - F 0| ≤ 4 * c * Real.sqrt t := by
    refine endpoint_bound ht.1 hc F hcont ?_
    intro s hs
    have hp := hs.1
    have hs1 := hs.2.le.trans h1
    have hsp : 0 < Real.sqrt s := Real.sqrt_pos.mpr hp
    have ht' : 0 < t-s := sub_pos.mpr hs.2
    have hu : s ≤ 1 / Real.sqrt s :=
      hs1.trans (one_le_div hsp |>.mpr (Real.sqrt_le_one.mpr hs1))
    have hr : ‖A.R s x‖ ≤ M * (1 / Real.sqrt s) * ‖x‖ :=
      ((A.R s).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((h.residual s ⟨hp,hs.2.le.trans ht.2⟩).opNorm.trans
          (mul_le_mul_of_nonneg_left hu hM)) (norm_nonneg _))
    have hv : HasDerivAt F ⟪A.R s x - A.L s x,x⟫_ℝ s := by
      simpa only [F,inner_zero_right,zero_add] using
        (A.derivative s hp x).inner ℝ (hasDerivAt_const s x)
    refine ⟨_,hv,?_⟩
    rw [inner_sub_left]
    calc
      _ ≤ |⟪A.R s x,x⟫_ℝ| + |⟪A.L s x,x⟫_ℝ| := abs_sub _ _
      _ ≤ M * (1 / Real.sqrt s) * ‖x‖ * ‖x‖ + M / Real.sqrt s * ‖x‖ * a :=
        add_le_add ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hr (norm_nonneg _))) (hL s ⟨hp,hs.2.le⟩)
      _ = c * (1/Real.sqrt s) := by unfold c; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hc
  have he' : 4 * c * Real.sqrt t ≤ (1/2:ℝ) * (‖x‖+a) * ‖x‖ := by
    calc
      _ = 4*M*Real.sqrt t * (‖x‖+a) * ‖x‖ := by unfold c; ring
      _ ≤ _ := by gcongr
  have h0 : F 0 = ‖x‖^2 := by simp only [F,A.initial,real_inner_self_eq_norm_sq]
  have hf : F t ≤ ‖A.U t x‖ * ‖x‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  rw [h0] at he
  by_cases hx : ‖x‖ = 0
  · rw [hx]; positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne' (norm_nonneg _) hx)
  nlinarith only [(abs_le.mp (he.trans he')).1,hf]

#print axioms choose_time
#print axioms heat_control
end Knot036.ShortIndex
end
