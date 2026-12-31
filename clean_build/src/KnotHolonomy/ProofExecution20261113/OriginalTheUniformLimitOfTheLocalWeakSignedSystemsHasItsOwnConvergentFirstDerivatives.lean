import KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedWeakRowsImproveTheLocalHolderExponentAndSupplyTheFirstDerivativeOnInnerBalls
import KnotHolonomy.ProofExecution20261113.OriginalTheSameLocalMixedIncrementsGiveActualUniformConvergenceOfTheFrechetDerivatives

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
open MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped ENNReal ContDiff BigOperators
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet coordinateDerivative)
open OriginalGoodBallCoulombHasItsSameHolderFields
set_option maxHeartbeats 54000000
set_option maxRecDepth 28000
open OriginalTheActualSignedWeakRowsImproveTheLocalHolderExponentAndSupplyTheFirstDerivativeOnInnerBalls
open OriginalTheSameLocalMixedIncrementsGiveActualUniformConvergenceOfTheFrechetDerivatives
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (G4 signedRaw)
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 105000000
set_option maxRecDepth 42000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalTheUniformLimitOfTheLocalWeakSignedSystemsHasItsOwnConvergentFirstDerivatives

private theorem buffer_contained
    (a : E4) (d : ℝ) (hd : 0 < d) :
    {y : E4 | ∃ x ∈ Metric.ball a d, ∃ h : E4, ‖h‖ ≤ 2*d ∧ y = x + h}
      ⊆ Metric.ball a (5*d) := by
  rintro _ ⟨x, hx, h, hh, rfl⟩
  have hdist : dist (x + h) x = ‖h‖ := by
    rw [dist_eq_norm, add_sub_cancel_left]
  apply Metric.mem_ball.mpr
  calc
    dist (x + h) a ≤ dist (x + h) x + dist x a := dist_triangle _ _ _
    _ < 2*d + d := add_lt_add_of_le_of_lt (hdist.le.trans hh) (Metric.mem_ball.mp hx)
    _ ≤ 5*d := by linarith

private theorem holder_limit
    {U Ω : Set E4} (hU : U ⊆ Ω)
    {A C r : ℝ} (hAC : A ≤ C)
    {v : ℕ → E4 → ℝ} {w : E4 → ℝ}
    (hlim : TendstoUniformlyOn v w atTop Ω)
    (hseq : ∀ n, ∀ x ∈ U, ∀ y ∈ U,
      ‖v n x - v n y‖ ≤ A * dist x y ^ r) :
    (∀ n, ∀ x ∈ U, ∀ y ∈ U,
      ‖v n x - v n y‖ ≤ C * dist x y ^ r) ∧
    ∀ x ∈ U, ∀ y ∈ U,
      ‖w x - w y‖ ≤ C * dist x y ^ r := by
  have hseq' : ∀ n, ∀ x ∈ U, ∀ y ∈ U,
      ‖v n x - v n y‖ ≤ C * dist x y ^ r := by
    intro n x hx y hy
    exact (hseq n x hx y hy).trans
      (mul_le_mul_of_nonneg_right hAC (Real.rpow_nonneg dist_nonneg _))
  refine ⟨hseq', ?_⟩
  intro x hx y hy
  have hxlim := hlim.tendsto_at (hU hx)
  have hylim := hlim.tendsto_at (hU hy)
  exact le_of_tendsto' (hxlim.sub hylim).norm (fun n => hseq' n x hx y hy)

private theorem regular_at_larger_constant
    {U : Set E4} {B C p d : ℝ} (hBC : B ≤ C) (v : E4 → ℝ)
    (hreg :
      (∀ x ∈ U, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ B ∧
        ∀ h : E4, ‖h‖ ≤ d →
          ‖v (x + h) - v x - (fderiv ℝ v x) h‖ ≤ B * ‖h‖ ^ (p + 1/3)) ∧
      ∀ x ∈ U, ∀ y ∈ U,
        ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ B * dist x y ^ (p + 1/3 - 1)) :
    (∀ x ∈ U, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ C) ∧
    ∀ x ∈ U, ∀ y ∈ U,
      ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ C * dist x y ^ (p + 1/3 - 1) := by
  constructor
  · intro x hx
    obtain ⟨hderiv, hbound, _⟩ := hreg.1 x hx
    exact ⟨hderiv, hbound.trans hBC⟩
  · intro x hx y hy
    exact (hreg.2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right hBC (Real.rpow_nonneg dist_nonneg _))

private theorem derivative_constant_for_sequences
    (a : E4) {d p L A : ℝ} (hd : 0 < d) (hp : 0 < p)
    (hL : 0 ≤ L) (hA : 0 < A) :
    let U := Metric.ball a d
    let Ω := Metric.ball a (5*d)
    ∃ C : ℝ, A ≤ C ∧
      (1 < p + 1/3 →
        ∀ (v : ℕ → E4 → ℝ) (w : E4 → ℝ),
        (∀ n, ∀ x ∈ Ω, ‖v n x‖ ≤ L) →
        (∀ n, ∀ x ∈ U, ∀ h k : E4, ‖h‖ ≤ d → ‖k‖ ≤ d →
          ‖(v n ((x + k) + h) - v n (x + k)) - (v n (x + h) - v n x)‖ ≤
            A * ‖h‖ ^ p * ‖k‖ ^ (1/3 : ℝ)) →
        TendstoUniformlyOn v w atTop Ω →
        let regular := fun f : E4 → ℝ =>
          (∀ x ∈ U, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ C) ∧
          (∀ x ∈ U, ∀ y ∈ U,
            ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * dist x y ^ (p + 1/3 - 1))
        (∀ n, regular (v n)) ∧ regular w ∧
          TendstoUniformlyOn (fun n => fderiv ℝ (v n)) (fderiv ℝ w) atTop U) := by
  intro U Ω
  by_cases hs : 1 < p + 1/3
  · obtain ⟨B, _, hB⟩ :=
      uniform_convergence_on_the_buffer_and_superlinear_mixed_increments_control_the_actual_limit_derivative
        (E := E4) (F := ℝ) p (1/3) d L A hp (by norm_num) hs hd hL hA.le
    let C := max A B
    have hBC : B ≤ C := le_max_right A B
    refine ⟨C, le_max_left A B, ?_⟩
    intro _ v w hval hmix hlim
    let V := {y : E4 | ∃ x ∈ U, ∃ h : E4, ‖h‖ ≤ 2*d ∧ y = x + h}
    have hV : V ⊆ Ω := buffer_contained a d hd
    have hval' : ∀ n, ∀ x ∈ U, ∀ h : E4, ‖h‖ ≤ 2*d → ‖v n (x + h)‖ ≤ L := by
      intro n x hx h hh
      exact hval n _ (hV ⟨x, hx, h, hh, rfl⟩)
    have hlim' : TendstoUniformlyOn v w atTop V := hlim.mono hV
    obtain ⟨hseq, hw, hconv, _⟩ := hB U v w hval' hmix hlim'
    exact ⟨fun n => regular_at_larger_constant (p := p) (d := d) hBC (v n) (hseq n),
      regular_at_larger_constant (p := p) (d := d) hBC w hw, hconv⟩
  · exact ⟨A, le_rfl, fun h => (hs h).elim⟩

theorem the_same_local_signed_system_improves_every_member_and_gives_uniform_convergence_of_the_first_derivatives :
  ∀ (ε : ℝ), (ε = 1 ∨ ε = -1) → ∃ η : ℝ, 0 < η ∧
    ∀ (a : E4) (d p L : ℝ), 0 < d → d ≤ 1 → 0 < p → p ≤ 1 → 0 ≤ L →
      let Ω := Metric.ball a (5*d)
      let Q := Metric.closedBall a (5*d)
      let U := Metric.ball a d
      let μ : Measure E4 := volume
      ∀ g : E4 → G4, ContDiffOn ℝ ∞ g Q → (∀ x ∈ Q, (g x).PosDef) →
        (∀ x ∈ Ω, ‖g x - 1‖ ≤ η) →
      ∃ C : ℝ, 0 < C ∧
      ∀ (u f : ℕ → Fin 4 → E4 → ℝ) (J : ℕ → Fin 4 → Fin 4 → E4 → ℝ)
        (w : Fin 4 → E4 → ℝ),
        (∀ n i, MemLp (u n i) 6 (μ.restrict Ω)) →
        (∀ n j i, MemLp (J n j i) 6 (μ.restrict Ω) ∧
          (eLpNorm (J n j i) 6 (μ.restrict Ω)).toReal ≤ L ∧
          lebesgueWeakJet Ω (u n i) (J n j i) j) →
        (∀ n, ∀ᵐ x ∂μ.restrict Ω, ∀ k,
          (∑ j, ∑ i, signedRaw (g x) ε k j i * J n j i x) = f n k x) →
        (∀ n i, ContinuousOn (u n i) Ω ∧ (∀ x ∈ Ω, ‖u n i x‖ ≤ L) ∧
          ∀ x ∈ Ω, ∀ y ∈ Ω, ‖u n i x - u n i y‖ ≤ L * dist x y ^ p ∧
            ‖f n i x - f n i y‖ ≤ L * dist x y ^ p) →
        (∀ i, TendstoUniformlyOn (fun n => u n i) (w i) atTop Ω) →
        ∀ i : Fin 4,
        let D := fun n => fderiv ℝ (u n i)
        let R := fderiv ℝ (w i)
        (p + 1/3 < 1 →
          (∀ n, ∀ x ∈ U, ∀ y ∈ U, ‖u n i x - u n i y‖ ≤ C * dist x y ^ (p + 1/3)) ∧
            ∀ x ∈ U, ∀ y ∈ U, ‖w i x - w i y‖ ≤ C * dist x y ^ (p + 1/3)) ∧
        (1 < p + 1/3 →
          let regular := fun v : E4 → ℝ =>
            (∀ x ∈ U, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ C) ∧
            (∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ C * dist x y ^ (p + 1/3 - 1))
          (∀ n, regular (u n i)) ∧ regular (w i) ∧ TendstoUniformlyOn D R atTop U) ∧
        (p = 1 → ∀ n, ∀ h : E4, ‖h‖ ≤ d →
          let K := fun (j : Fin 4) (x : E4) => ‖h‖⁻¹ * (J n j i (x + h) - J n j i x)
          let v := fun x => ‖h‖⁻¹ * (u n i (x + h) - u n i x)
          MemLp v 6 (μ.restrict U) ∧ ∀ j, MemLp (K j) 6 (μ.restrict U) ∧
            (eLpNorm (K j) 6 (μ.restrict U)).toReal ≤ C ∧ lebesgueWeakJet U v (K j) j) := by
  intro ε hε
  obtain ⟨η, hη, hsystem⟩ :=
    the_actual_signed_weak_equation_gives_the_mixed_increment_the_local_holder_gain_and_the_derivative
      ε hε
  refine ⟨η, hη, ?_⟩
  intro a d p L hd hd1 hp hp1 hL Ω Q U μ g hg hpos hsmall
  obtain ⟨A, hA, hmember⟩ := hsystem a d p L hd hd1 hp hp1 hL g hg hpos hsmall
  obtain ⟨C, hAC, hsuper⟩ :=
    derivative_constant_for_sequences a hd hp hL hA
  refine ⟨C, hA.trans_le hAC, ?_⟩
  intro u f J w hu hJ heq hreg hlim i D R
  have hrow (n : ℕ) :=
    hmember (u n) (f n) (J n) (hu n) (hJ n) (heq n) (hreg n) i
  refine ⟨?_, ?_, ?_⟩
  · intro hs
    have hU : U ⊆ Ω := Metric.ball_subset_ball (show d ≤ 5*d by linarith)
    exact holder_limit (r := p + 1/3) hU hAC (hlim i)
      (fun n => (hrow n).2.1 hs)
  · intro hs
    have hval : ∀ n, ∀ x ∈ Ω, ‖u n i x‖ ≤ L := fun n => (hreg n i).2.1
    exact hsuper hs (fun n => u n i) (w i) hval (fun n => (hrow n).1) (hlim i)
  · intro hpEq n h hh
    obtain ⟨hv, hK⟩ := (hrow n).2.2.2 hpEq h hh
    refine ⟨hv, ?_⟩
    intro j
    obtain ⟨hmem, hbound, hweak⟩ := hK j
    exact ⟨hmem, hbound.trans hAC, hweak⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheUniformLimitOfTheLocalWeakSignedSystemsHasItsOwnConvergentFirstDerivatives
