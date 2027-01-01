import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! SOURCE-ONLY E21 DRAFT. The product may depend on the actual base point.
Only continuity in the two fiber coefficient variables at each fixed point is
used. No measurable or smooth dependence of a selected Borel frame is assumed.
Three actual L2 limits share one subsequence. A pointwise continuous
operation therefore identifies the SAME output limit with that operation
on the SAME two input limits. No stronger convergence premise is needed. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261021.FiberwiseContinuousProductLimit

variable {X A B C : Type*} [MeasurableSpace X]
  [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedAddCommGroup C]

theorem fiberwiseContinuousProduct_of_L2_limits
    (mu : Measure X) (product : X → A → B → C)
    (hproduct : ∀ x, Continuous (fun p : A × B => product x p.1 p.2))
    (a : ℕ → X → A) (b : ℕ → X → B) (c : ℕ → X → C)
    (aLim : X → A) (bLim : X → B) (cLim : X → C)
    (ha : Tendsto (fun n => eLpNorm (a n-aLim) 2 mu) atTop (𝓝 0))
    (hb : Tendsto (fun n => eLpNorm (b n-bLim) 2 mu) atTop (𝓝 0))
    (hc : Tendsto (fun n => eLpNorm (c n-cLim) 2 mu) atTop (𝓝 0))
    (heq : ∀ n, ∀ᵐ x ∂mu, c n x = product x (a n x) (b n x)) :
    ∀ᵐ x ∂mu, cLim x = product x (aLim x) (bLim x) := by
  have haM := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ha
  have hbM := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hb
  have hcM := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hc
  obtain ⟨na,hna,hap⟩ := haM.exists_seq_tendsto_ae
  obtain ⟨nb,hnb,hbp⟩ := (hbM.comp hna.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨nc,hnc,hcp⟩ :=
    (hcM.comp (hna.tendsto_atTop.comp hnb.tendsto_atTop)).exists_seq_tendsto_ae
  have heqAll : ∀ᵐ x ∂mu, ∀ n, c n x = product x (a n x) (b n x) := ae_all_iff.mpr heq
  filter_upwards [hap,hbp,hcp,heqAll] with x hax hbx hcx hx
  let s : ℕ → ℕ := fun n => na (nb (nc n))
  have has : Tendsto (fun n => a (s n) x) atTop (𝓝 (aLim x)) :=
    hax.comp (hnb.tendsto_atTop.comp hnc.tendsto_atTop)
  have hbs : Tendsto (fun n => b (s n) x) atTop (𝓝 (bLim x)) :=
    hbx.comp hnc.tendsto_atTop
  have hcs : Tendsto (fun n => c (s n) x) atTop (𝓝 (cLim x)) := hcx
  have hpair : Tendsto (fun n => (a (s n) x,b (s n) x))
      atTop (𝓝 (aLim x,bLim x)) := by
    rw [nhds_prod_eq]
    exact has.prodMk hbs
  have hp : Tendsto (fun n => product x (a (s n) x) (b (s n) x))
      atTop (𝓝 (product x (aLim x) (bLim x))) := by
    simpa only [Function.comp_def] using
      ((hproduct x).tendsto (aLim x,bLim x)).comp hpair
  have hs : (fun n => c (s n) x) = fun n => product x (a (s n) x) (b (s n) x) :=
    funext (fun n => hx (s n))
  rw [hs] at hcs
  exact tendsto_nhds_unique hcs hp

#print axioms fiberwiseContinuousProduct_of_L2_limits

end KnotHolonomy.ContractRevision20261021.FiberwiseContinuousProductLimit
