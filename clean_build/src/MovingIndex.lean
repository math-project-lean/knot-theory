import ShiftIndex

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1350000

open Set Function Filter Topology
open scoped Topology RealInnerProductSpace InnerProductSpace

namespace Knot036.Excision

private theorem finite_invariant_eq_bot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Submodule ℝ H) [FiniteDimensional ℝ P] (A : ℕ → H →L[ℝ] H) (M : ℝ)
    (hP : ∀ n x, x ∈ P → A n x ∈ P)
    (hUpper : ∀ n x, ‖A n x‖ ≤ M*‖x‖) (hLower : ∀ n x, ‖x‖ ≤ M*‖A n x‖)
    (hWeak : ∀ x y, Tendsto (fun n : ℕ => ⟪A n x,y⟫_ℝ) atTop (𝓝 0)) :
    P = ⊥ := by
  apply (Submodule.eq_bot_iff P).mpr
  intro x hx
  let u (n : ℕ) : P := ⟨A n x,hP n x hx⟩
  letI : ProperSpace P := FiniteDimensional.proper ℝ P
  have hBall (n : ℕ) : u n ∈ Metric.closedBall (0 : P) (M*‖x‖) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hUpper n x
  obtain ⟨z,_,φ,hφ,hLim⟩ := (isCompact_closedBall (0 : P) (M*‖x‖)).tendsto_subseq hBall
  have hAmbient : Tendsto (fun n => (u (φ n) : H)) atTop (𝓝 (z : H)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hLim
  have hInner : Tendsto (fun n => ⟪(u (φ n) : H),(z : H)⟫_ℝ)
      atTop (𝓝 ⟪(z : H),(z : H)⟫_ℝ) :=
    hAmbient.inner tendsto_const_nhds
  have hZeroInner : Tendsto (fun n => ⟪(u (φ n) : H),(z : H)⟫_ℝ) atTop (𝓝 0) :=
    (hWeak x (z : H)).comp hφ.tendsto_atTop
  have hSq : ‖(z : H)‖ ^ 2 = 0 :=
    (real_inner_self_eq_norm_sq (z : H)).symm.trans (tendsto_nhds_unique hInner hZeroInner)
  have hZero : ‖(z : H)‖ = 0 := by
    by_contra hz
    exact (mul_ne_zero hz hz) (by simpa only [pow_two] using hSq)
  have hNormLim : Tendsto (fun n : ℕ => M*‖(u (φ n) : H)‖) atTop (𝓝 0) := by
    simpa only [hZero, mul_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => M) atTop (𝓝 M)).mul hAmbient.norm)
  have hNonpos : ‖x‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hNormLim
      (Eventually.of_forall (fun n => hLower (φ n) x))
  exact norm_eq_zero.mp (le_antisymm hNonpos (norm_nonneg x))

private theorem adjoint_lower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : H →L[ℝ] H) (M : ℝ)
    (hRight : ∀ y, ∃ z, A z = y ∧ ‖z‖ ≤ M*‖y‖) (y : H) :
    ‖y‖ ≤ M*‖A.adjoint y‖ := by
  by_cases hy : y=0
  · simp [hy]
  obtain ⟨z,hz,hNorm⟩ := hRight y
  have hIneq : ‖y‖*‖y‖ ≤ ‖y‖*(M*‖A.adjoint y‖) := by
    calc
      ‖y‖*‖y‖ = ⟪y,y⟫_ℝ := by rw [real_inner_self_eq_norm_sq, pow_two]
      _ = ⟪A z,y⟫_ℝ := by rw [hz]
      _ = ⟪z,A.adjoint y⟫_ℝ := (A.adjoint_inner_right z y).symm
      _ ≤ ‖z‖*‖A.adjoint y‖ := real_inner_le_norm _ _
      _ ≤ (M*‖y‖)*‖A.adjoint y‖ :=
        mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)
      _ = _ := by ring
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hy)).mp hIneq

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem moving_shift_bijective (D : X →L[ℝ] Y) (hD : D.IsFredholm)
    (U : ℕ → X →L[ℝ] X) (V : ℕ → Y →L[ℝ] Y) (hd : ∀ n x, D (U n x) = V n (D x))
    (M : ℝ) (hM : 0 ≤ M) (hU : ∀ n x, ‖U n x‖ ≤ M*‖x‖)
    (hUinv : ∀ n x, ‖x‖ ≤ M*‖U n x‖) (hV : ∀ n y, ‖V n y‖ ≤ M*‖y‖)
    (hVinv : ∀ n y, ∃ z, V n z = y ∧ ‖z‖ ≤ M*‖y‖)
    (hu : ∀ x y, Tendsto (fun n : ℕ => ⟪U n x,y⟫_ℝ) atTop (𝓝 0))
    (hv : ∀ x y, Tendsto (fun n : ℕ => ⟪V n x,y⟫_ℝ) atTop (𝓝 0)) :
    Function.Bijective D ∧ D.toLinearMap.index = 0 := by
  letI : FiniteDimensional ℝ D.ker := hD.finite_ker
  have hKer : D.ker = ⊥ := finite_invariant_eq_bot D.ker U M (by
    intro n x hx
    change D (U n x) = 0
    rw [hd, show D x = 0 from hx, map_zero]) hU hUinv hu
  let R := D.range
  letI : CompleteSpace R := hD.isClosed_range.completeSpace_coe
  letI : FiniteDimensional ℝ (Y ⧸ R) := hD.finite_coker
  let E := R.quotientEquivOfIsCompl Rᗮ R.isCompl_orthogonal
  letI : FiniteDimensional ℝ Rᗮ :=
    FiniteDimensional.of_injective E.symm.toLinearMap E.symm.injective
  let A (n : ℕ) := (V n).adjoint
  have hAdUpper (n : ℕ) (y : Y) : ‖A n y‖ ≤ M*‖y‖ := by
    have hNorm : ‖A n‖ ≤ M := by
      change ‖ContinuousLinearMap.adjoint (V n)‖ ≤ M
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact (V n).opNorm_le_bound hM (hV n)
    exact ((A n).le_opNorm y).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg y))
  have hAdLower (n : ℕ) (y : Y) : ‖y‖ ≤ M*‖A n y‖ :=
    adjoint_lower (V n) M (hVinv n) y
  have hAdWeak (x y : Y) : Tendsto (fun n : ℕ => ⟪A n x,y⟫_ℝ) atTop (𝓝 0) := by
    have he : (fun n : ℕ => ⟪A n x,y⟫_ℝ) = fun n : ℕ => ⟪V n y,x⟫_ℝ := by
      funext n
      exact ((V n).adjoint_inner_left y x).trans (real_inner_comm _ _)
    rw [he]
    exact hv y x
  have hAdInvariant (n : ℕ) (y : Y) (hy : y ∈ Rᗮ) : A n y ∈ Rᗮ := by
    apply (R.mem_orthogonal (A n y)).mpr
    intro r hr
    have hVrange : V n r ∈ R := by
      obtain ⟨x,hx⟩ := hr
      exact ⟨U n x, (hd n x).trans (congrArg (V n) hx)⟩
    exact ((V n).adjoint_inner_right r y).trans ((R.mem_orthogonal y).mp hy _ hVrange)
  have hPerp : Rᗮ = ⊥ :=
    finite_invariant_eq_bot Rᗮ A M hAdInvariant hAdUpper hAdLower hAdWeak
  have hRange : R = ⊤ := by
    simpa only [hPerp, sup_bot_eq] using R.isCompl_orthogonal.sup_eq_top
  have hBij : Function.Bijective D :=
    ⟨LinearMap.ker_eq_bot.mp hKer, LinearMap.range_eq_top.mp hRange⟩
  exact ⟨hBij,LinearMap.index_of_bijective hBij⟩

private theorem approximation_half {M r δ ε : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hNear : δ < ε/(2*((M+1)*(r+1)))) : M*δ*r < ε/2 := by
  have hK : 0 < (M+1)*(r+1) := by positivity
  have hCross : δ*(2*((M+1)*(r+1))) < ε := (lt_div_iff₀ (by positivity)).mp hNear
  calc
    M*δ*r = (M*r)*δ := by ring
    _ ≤ ((M+1)*(r+1))*δ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)
          hr (by positivity)) hδ
    _ < ε/2 := by nlinarith only [hCross]

theorem weak_of_dense_eventually_zero {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (U : ℕ → H →L[ℝ] H)
    (M : ℝ) (hM : 0 ≤ M) (hU : ∀ n x, ‖U n x‖ ≤ M*‖x‖)
    (f : ι → H) (hf : DenseRange f)
    (hZero : ∀ i j, ∀ᶠ n : ℕ in atTop, ⟪U n (f i),f j⟫_ℝ = 0) :
    ∀ x y, Tendsto (fun n : ℕ => ⟪U n x,y⟫_ℝ) atTop (𝓝 0) := by
  intro x y
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨i,hi⟩ := (Metric.denseRange_iff.mp hf) x (ε/(2*((M+1)*(‖y‖+1)))) (by positivity)
  obtain ⟨j,hj⟩ := (Metric.denseRange_iff.mp hf) y (ε/(2*((M+1)*(‖f i‖+1)))) (by positivity)
  rw [dist_eq_norm_sub] at hi hj
  filter_upwards [hZero i j] with n hn
  have hEq : ⟪U n x,y⟫_ℝ = ⟪U n (x-f i),y⟫_ℝ + ⟪U n (f i),y-f j⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, hn]
    ring
  have h₁ : |⟪U n (x-f i),y⟫_ℝ| < ε/2 :=
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hU n (x-f i)) (norm_nonneg y))).trans_lt
        (approximation_half hM (norm_nonneg y) (norm_nonneg _) hi)
  have h₂ : |⟪U n (f i),y-f j⟫_ℝ| < ε/2 := by
    calc
      _ ≤ (M*‖f i‖)*‖y-f j‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hU n (f i)) (norm_nonneg _))
      _ = M*‖y-f j‖*‖f i‖ := by ring
      _ < _ := approximation_half hM (norm_nonneg _) (norm_nonneg _) hj
  rw [Real.dist_eq, sub_zero, hEq]
  exact (abs_add_le _ _).trans_lt (by linarith only [h₁,h₂])

#print axioms moving_shift_bijective
#print axioms weak_of_dense_eventually_zero

end Knot036.Excision
end
