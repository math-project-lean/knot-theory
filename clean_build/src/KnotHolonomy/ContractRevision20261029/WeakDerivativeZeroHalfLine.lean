import KnotHolonomy.ContractRevision20261029.ContinuousWeakFTC

/-! A genuinely locally integrable function with zero distributional
derivative on a half-line is constant there almost everywhere. Only
its mollifications are differentiated; no continuous representative is
an input. This is the missing weak-input step for actual kernel tails. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Convolution

namespace KnotHolonomy.ContractRevision20261029.WeakDerivativeZeroHalfLine

private def tailBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

theorem locallyIntegrable_ae_eq_const_of_weak_deriv_zero_Ioi
    (a : ℝ) (f : ℝ → ℝ) (hf : LocallyIntegrable f)
    (hweak : ∀ phi : ℝ → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi ⊆ Ioi a → (∫ t, f t * deriv phi t) = 0) :
    ∃ C : ℝ, ∀ᵐ t, a < t → f t = C := by
  let M (n : ℕ) : ℝ → ℝ := (tailBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hd (n : ℕ) (z : ℝ) (hz : a+(tailBump n).rOut < z) : HasDerivAt (M n) 0 z := by
    let rho := (tailBump n).normed volume
    have hrho : ContDiff ℝ ∞ rho := (tailBump n).contDiff_normed
    have hrhoc : HasCompactSupport rho := (tailBump n).hasCompactSupport_normed
    have hphi : ContDiff ℝ ∞ (fun t : ℝ => rho (z-t)) :=
      hrho.comp (contDiff_const.sub contDiff_id)
    have hphic : HasCompactSupport (fun t : ℝ => rho (z-t)) :=
      hrhoc.comp_homeomorph (Homeomorph.subLeft z)
    have hs : tsupport (fun t : ℝ => rho (z-t)) ⊆ Ici (z-(tailBump n).rOut) := by
      apply closure_minimal ?_ isClosed_Ici
      intro t ht
      have hmem : z-t ∈ support ((tailBump n).normed volume) := ht
      rw [(tailBump n).support_normed_eq] at hmem
      have habs : |z-t| < (tailBump n).rOut := by
        simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hmem
      have hupper := (abs_lt.mp habs).2
      change z-(tailBump n).rOut ≤ t
      linarith
    have hphit : tsupport (fun t : ℝ => rho (z-t)) ⊆ Ioi a := by
      intro t ht
      have hlow := hs ht
      change z-(tailBump n).rOut ≤ t at hlow
      change a < t
      linarith
    have hphid (t : ℝ) : deriv (fun t : ℝ => rho (z-t)) t = -deriv rho (z-t) := by
      have h := ((hrho.differentiable (by simp)).differentiableAt.hasDerivAt.comp t
        ((hasDerivAt_const t z).sub (hasDerivAt_id t))).deriv
      simpa only [Function.comp_def,Pi.sub_apply,id_eq,zero_sub,mul_neg_one] using h
    have hw := hweak (fun t : ℝ => rho (z-t)) hphi hphic hphit
    have hm := hrhoc.hasDerivAt_convolution_left (μ := volume) (lsmul ℝ ℝ)
      (hrho.of_le (by simp)) hf z
    have hc : (deriv rho ⋆[lsmul ℝ ℝ,volume] f) z = 0 := by
      rw [convolution_eq_swap]
      simp only [lsmul_apply,smul_eq_mul]
      simp_rw [hphid,mul_neg,integral_neg] at hw
      have hzero : (∫ t, f t * deriv rho (z-t)) = 0 := neg_eq_zero.mp hw
      simpa only [mul_comm] using hzero
    rw [hc] at hm
    exact hm
  have hconst (n : ℕ) {x y : ℝ}
      (hx : a+(tailBump n).rOut < x) (hy : a+(tailBump n).rOut < y) : M n x = M n y :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi _).isPreconnected
      (fun z hz => (hd n z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd n z hz).deriv) hx hy
  have hsmall : Tendsto (fun n => (tailBump n).rOut) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : ∀ᶠ n in atTop, (tailBump n).rOut ≤ 2*(tailBump n).rIn := by
    apply Filter.Eventually.of_forall
    intro n
    change 1/((n : ℝ)+1) ≤ 2*((1/((n : ℝ)+1))/2)
    linarith
  have hconv : ∀ᵐ t, Tendsto (fun n => M n t) atTop (𝓝 (f t)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hsmall hratio hf
  obtain ⟨y,hy,hyc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (by simp : volume (Ioi a) ≠ 0) (ae_restrict_of_ae hconv)
  refine ⟨f y,?_⟩
  filter_upwards [hconv] with x hxc
  intro hx
  have he : ∀ᶠ n in atTop, M n x = M n y := by
    filter_upwards [(tendsto_order.mp hsmall).2 (x-a) (sub_pos.mpr hx),
      (tendsto_order.mp hsmall).2 (y-a) (sub_pos.mpr hy)] with n hn hm
    exact hconst n (by linarith) (by linarith)
  exact tendsto_nhds_unique hxc (hyc.congr' (he.mono (fun _ hn => hn.symm)))

#print axioms locallyIntegrable_ae_eq_const_of_weak_deriv_zero_Ioi
end KnotHolonomy.ContractRevision20261029.WeakDerivativeZeroHalfLine
end
