import KnotHolonomy.ProofExecution20261113.OriginalTheSignedWeakPhysicalSystemGivesAllLocalizedSixthPowerDifferencesWithOneUniformConstant
import KnotHolonomy.ProofExecution20261113.OriginalLocalizedSixthPowerRowsGiveTheActualMixedDifferencesAndTheFirstHolderImprovements
import KnotHolonomy.ProofExecution20261113.OriginalTheMixedInteriorIncrementsGiveAnActualHolderDerivativeWithOneUniformRemainder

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
open OriginalTheSignedWeakPhysicalSystemGivesAllLocalizedSixthPowerDifferencesWithOneUniformConstant
open OriginalLocalizedSixthPowerRowsGiveTheActualMixedDifferencesAndTheFirstHolderImprovements
open OriginalTheMixedInteriorIncrementsGiveAnActualHolderDerivativeWithOneUniformRemainder
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (G4 signedRaw)
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 85000000
set_option maxRecDepth 35000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedWeakRowsImproveTheLocalHolderExponentAndSupplyTheFirstDerivativeOnInnerBalls

private theorem shift_inside
    {a x h : E4} {r t R : ℝ} (hx : x ∈ Metric.ball a r)
    (hh : ‖h‖ ≤ t) (hr : r + t ≤ R) :
    x + h ∈ Metric.ball a R := by
  have hdist : dist (x + h) x = ‖h‖ := by
    rw [dist_eq_norm, add_sub_cancel_left]
  apply Metric.mem_ball.mpr
  calc
    dist (x + h) a ≤ dist (x + h) x + dist x a := dist_triangle _ _ _
    _ < t + r := add_lt_add_of_le_of_lt (hdist.le.trans hh) (Metric.mem_ball.mp hx)
    _ ≤ R := by rw [add_comm]; exact hr

private theorem weak_row_on_open_subset
    {U : Set E4} (hU : IsOpen U) (j : Fin 4)
    {v w K D : E4 → ℝ}
    (hw : lebesgueWeakJet Set.univ v K j)
    (hv : v =ᵐ[volume.restrict U] w)
    (hK : K =ᵐ[volume.restrict U] D) :
    lebesgueWeakJet U w D j := by
  have hall : WholeWeakRow Set.univ j v K :=
    (the_actual_local_tests_are_the_same_whole_supported_tests
      Set.univ isOpen_univ j v K).mp hw
  have hloc : lebesgueWeakJet U v K j := by
    apply (the_actual_local_tests_are_the_same_whole_supported_tests U hU j v K).mpr
    intro φ hφ hc _
    exact hall φ hφ hc (Set.subset_univ _)
  intro φ hφ hc hs
  obtain ⟨hleft, hright, heq⟩ := hloc φ hφ hc hs
  have h₁ : (fun x => K x * φ x) =ᵐ[volume.restrict U] fun x => D x * φ x :=
    hK.mul (Filter.EventuallyEq.rfl)
  have h₂ : (fun x => v x * coordinateDerivative φ j x) =ᵐ[volume.restrict U]
      fun x => w x * coordinateDerivative φ j x :=
    hv.mul (Filter.EventuallyEq.rfl)
  refine ⟨hleft.congr h₁, hright.congr h₂, ?_⟩
  exact (integral_congr_ae h₁).symm.trans
    (heq.trans (congrArg Neg.neg (integral_congr_ae h₂)))

private theorem normalized_row
    {U : Set E4} (hU : IsOpen U)
    {w v : E4 → ℝ} {D K : Fin 4 → E4 → ℝ}
    {h : E4} {A C : ℝ} (hA : 0 ≤ A) (hAC : A ≤ C)
    (hv : MemLp v 6 volume)
    (hK : ∀ j, MemLp (K j) 6 volume ∧ lebesgueWeakJet Set.univ v (K j) j)
    (heq : ∀ x ∈ U, v x = w x ∧ ∀ j, K j x = D j x)
    (hb : (eLpNorm v 6 volume).toReal + (∑ j, (eLpNorm (K j) 6 volume).toReal)
      ≤ A * (|‖h‖⁻¹| * ‖h‖)) :
    MemLp w 6 (volume.restrict U) ∧ ∀ j, MemLp (D j) 6 (volume.restrict U) ∧
      (eLpNorm (D j) 6 (volume.restrict U)).toReal ≤ C ∧ lebesgueWeakJet U w (D j) j := by
  have hscale : |‖h‖⁻¹| * ‖h‖ ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr (norm_nonneg h))]
    by_cases hz : ‖h‖ = 0
    · simp [hz]
    · exact (inv_mul_cancel₀ hz).le
  have hbound : A * (|‖h‖⁻¹| * ‖h‖) ≤ C := by
    calc
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left hscale hA
      _ ≤ C := by simpa only [mul_one] using hAC
  have hvw : v =ᵐ[volume.restrict U] w := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact (heq x hx).1
  refine ⟨(memLp_congr_ae hvw).mp (hv.restrict U), ?_⟩
  intro j
  have hj : K j =ᵐ[volume.restrict U] D j := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact (heq x hx).2 j
  obtain ⟨hm, hw⟩ := hK j
  refine ⟨(memLp_congr_ae hj).mp (hm.restrict U), ?_, weak_row_on_open_subset hU j hw hvw hj⟩
  rw [← eLpNorm_congr_ae hj]
  calc
    _ ≤ (eLpNorm (K j) 6 volume).toReal :=
      ENNReal.toReal_mono hm.eLpNorm_ne_top
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
    _ ≤ ∑ l, (eLpNorm (K l) 6 volume).toReal :=
      Finset.single_le_sum (f := fun l => (eLpNorm (K l) 6 volume).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
    _ ≤ _ := (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (hb.trans hbound)

private theorem uniform_derivative
    (a : E4) {p d L A B : ℝ} (hp : 0 < p) (hd : 0 < d)
    (hL : 0 ≤ L) (hB : 0 < B) :
    ∃ C : ℝ, A ≤ C ∧ B ≤ C ∧
      (1 < p + 1/3 → ∀ u : E4 → ℝ,
        (∀ x ∈ Metric.ball a (5*d), ‖u x‖ ≤ L) →
        (∀ x ∈ Metric.ball a d, ∀ h k : E4, ‖h‖ ≤ d → ‖k‖ ≤ d →
          ‖(u ((x + k) + h) - u (x + k)) - (u (x + h) - u x)‖ ≤
            B * ‖h‖ ^ p * ‖k‖ ^ (1/3 : ℝ)) →
        (∀ x ∈ Metric.ball a d, HasFDerivAt u (fderiv ℝ u x) x ∧ ‖fderiv ℝ u x‖ ≤ C ∧
          ∀ h : E4, ‖h‖ ≤ d →
            ‖u (x + h) - u x - (fderiv ℝ u x) h‖ ≤ C * ‖h‖ ^ (p + 1/3)) ∧
        ∀ x ∈ Metric.ball a d, ∀ y ∈ Metric.ball a d,
          ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ C * dist x y ^ (p + 1/3 - 1)) := by
  by_cases hs : 1 < p + 1/3
  · obtain ⟨R, _, hR⟩ :=
      the_superlinear_mixed_increments_give_one_actual_derivative_with_a_uniform_holder_bound
        (E := E4) (F := ℝ) p (1/3) d L B hp (by norm_num) hs hd hL hB.le
    let C := max (max A B) R
    have hAC : A ≤ C := (le_max_left A B).trans (le_max_left _ R)
    have hBC : B ≤ C := (le_max_right A B).trans (le_max_left _ R)
    have hRC : R ≤ C := le_max_right _ _
    refine ⟨C, hAC, hBC, ?_⟩
    intro _ u hu hm
    have hu' : ∀ x ∈ Metric.ball a d, ∀ h : E4, ‖h‖ ≤ 2*d → ‖u (x + h)‖ ≤ L := by
      intro x hx h hh
      exact hu _ (shift_inside hx hh (by linarith))
    obtain ⟨hfirst, hsecond⟩ := hR (Metric.ball a d) u hu' hm
    constructor
    · intro x hx
      obtain ⟨hdiff, hn, hrem⟩ := hfirst x hx
      refine ⟨hdiff, hn.trans hRC, ?_⟩
      intro h hh
      exact (hrem h hh).trans
        (mul_le_mul_of_nonneg_right hRC (Real.rpow_nonneg (norm_nonneg h) _))
    · intro x hx y hy
      exact (hsecond x hx y hy).trans
        (mul_le_mul_of_nonneg_right hRC (Real.rpow_nonneg dist_nonneg _))
  · exact ⟨max A B, le_max_left _ _, le_max_right _ _, fun h => (hs h).elim⟩

theorem the_actual_signed_weak_equation_gives_the_mixed_increment_the_local_holder_gain_and_the_derivative :
  ∀ (ε : ℝ), (ε = 1 ∨ ε = -1) → ∃ η : ℝ, 0 < η ∧
    ∀ (a : E4) (d p L : ℝ), 0 < d → d ≤ 1 → 0 < p → p ≤ 1 → 0 ≤ L →
      let Ω := Metric.ball a (5*d)
      let Q := Metric.closedBall a (5*d)
      let U := Metric.ball a d
      let μ : Measure E4 := volume
      ∀ g : E4 → G4, ContDiffOn ℝ ∞ g Q → (∀ x ∈ Q, (g x).PosDef) →
        (∀ x ∈ Ω, ‖g x - 1‖ ≤ η) →
      ∃ C : ℝ, 0 < C ∧
      ∀ (u f : Fin 4 → E4 → ℝ) (J : Fin 4 → Fin 4 → E4 → ℝ),
        (∀ i, MemLp (u i) 6 (μ.restrict Ω)) →
        (∀ j i, MemLp (J j i) 6 (μ.restrict Ω) ∧
          (eLpNorm (J j i) 6 (μ.restrict Ω)).toReal ≤ L ∧
          lebesgueWeakJet Ω (u i) (J j i) j) →
        (∀ᵐ x ∂μ.restrict Ω, ∀ k,
          (∑ j, ∑ i, signedRaw (g x) ε k j i * J j i x) = f k x) →
        (∀ i, ContinuousOn (u i) Ω ∧ (∀ x ∈ Ω, ‖u i x‖ ≤ L) ∧
          ∀ x ∈ Ω, ∀ y ∈ Ω, ‖u i x - u i y‖ ≤ L * dist x y ^ p ∧
            ‖f i x - f i y‖ ≤ L * dist x y ^ p) →
        ∀ i : Fin 4,
        (∀ x ∈ U, ∀ h k : E4, ‖h‖ ≤ d → ‖k‖ ≤ d →
          ‖(u i ((x + k) + h) - u i (x + k)) - (u i (x + h) - u i x)‖ ≤
            C * ‖h‖ ^ p * ‖k‖ ^ (1/3 : ℝ)) ∧
        (p + 1/3 < 1 → ∀ x ∈ U, ∀ y ∈ U,
          ‖u i x - u i y‖ ≤ C * dist x y ^ (p + 1/3)) ∧
        (1 < p + 1/3 →
          (∀ x ∈ U, HasFDerivAt (u i) (fderiv ℝ (u i) x) x ∧ ‖fderiv ℝ (u i) x‖ ≤ C ∧
            ∀ h : E4, ‖h‖ ≤ d →
              ‖u i (x + h) - u i x - (fderiv ℝ (u i) x) h‖ ≤ C * ‖h‖ ^ (p + 1/3)) ∧
          ∀ x ∈ U, ∀ y ∈ U,
            ‖fderiv ℝ (u i) x - fderiv ℝ (u i) y‖ ≤ C * dist x y ^ (p + 1/3 - 1)) ∧
        (p = 1 → ∀ h : E4, ‖h‖ ≤ d →
          let D := fun (j : Fin 4) (x : E4) => ‖h‖⁻¹ * (J j i (x + h) - J j i x)
          let v := fun x => ‖h‖⁻¹ * (u i (x + h) - u i x)
          MemLp v 6 (μ.restrict U) ∧ ∀ j, MemLp (D j) 6 (μ.restrict U) ∧
            (eLpNorm (D j) 6 (μ.restrict U)).toReal ≤ C ∧ lebesgueWeakJet U v (D j) j) := by
  intro ε hε
  obtain ⟨η, hη, hsystem⟩ :=
    the_same_actual_signed_equation_supplies_the_global_sixth_power_bound_for_all_localized_differences
      ε hε
  refine ⟨η, hη, ?_⟩
  intro a d p L hd hd1 hp hp1 hL Ω Q U μ g hg hpos hsmall
  obtain ⟨A, hA, hrows⟩ := hsystem a d L hd hL g hg hpos hsmall
  obtain ⟨B, hB, hgain⟩ :=
    translated_weak_sixth_power_rows_give_pointwise_mixed_increments_and_the_sublinear_holder_gain
      a d p L A hd hp hL hA.le
  obtain ⟨C, hAC, hBC, hderiv⟩ :=
    uniform_derivative a (A := A) hp hd hL hB
  refine ⟨C, hB.trans_le hBC, ?_⟩
  intro u f J hu hJ heq hreg i
  let W := Metric.ball a (4*d)
  let O := Metric.ball a (3*d)
  have hW : W ⊆ Ω := Metric.ball_subset_ball (show 4*d ≤ 5*d by linarith)
  have hU : U ⊆ O := Metric.ball_subset_ball (show d ≤ 3*d by linarith)
  have hshift (h : E4) (hh : ‖h‖ ≤ d) :
      ∀ x ∈ W, ∀ l,
        |u l (x + h) - u l x| ≤ L * ‖h‖ ^ p ∧ |f l (x + h) - f l x| ≤ L * ‖h‖ ^ p := by
    intro x hx l
    have hx' : x + h ∈ Ω :=
      shift_inside (r := 4*d) (R := 5*d) hx hh (by linarith)
    have he := (hreg l).2.2 (x + h) hx' x (hW hx)
    have he' : dist (x + h) x = ‖h‖ := by
      rw [dist_eq_norm, add_sub_cancel_left]
    simpa only [he', Real.norm_eq_abs] using he
  have hscale (h : E4) (hh : ‖h‖ ≤ d) : ‖h‖ ≤ ‖h‖ ^ p := by
    calc
      ‖h‖ = ‖h‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ‖h‖ ^ p := Real.rpow_le_rpow_of_exponent_ge'
        (norm_nonneg _) (hh.trans hd1) hp.le hp1
  have hlocal (h : E4) (hh : ‖h‖ ≤ d) :=
    hrows u f J hu hJ heq h (‖h‖ ^ p) hh (hscale h hh) (hshift h hh)
  have hcont : ContinuousOn (u i) W := (hreg i).1.mono hW
  have hsup : ∀ x ∈ W, ‖u i x‖ ≤ L := fun x hx => (hreg i).2.1 x (hW hx)
  have hraw : ∀ h : E4, ‖h‖ ≤ d →
      ∃ (v : E4 → ℝ) (K : Fin 4 → E4 → ℝ),
        v =ᵐ[μ.restrict O] (fun x => u i (x + h) - u i x) ∧ MemLp v 6 μ ∧
        (∀ j, MemLp (K j) 6 μ ∧ lebesgueWeakJet Set.univ v (K j) j) ∧
        (eLpNorm v 6 μ).toReal + (∑ j, (eLpNorm (K j) 6 μ).toReal) ≤ A * ‖h‖ ^ p := by
    intro h hh
    obtain ⟨v, K, hv, hK, hsame, hb⟩ := hlocal h hh 1 i
    refine ⟨v, K, ?_, hv, hK, ?_⟩
    · have ho : IsOpen O := Metric.isOpen_ball
      filter_upwards [ae_restrict_mem (μ := μ) ho.measurableSet] with x hx
      simpa only [one_mul] using (hsame x hx).1
    · simpa only [abs_one, one_mul] using hb
  obtain ⟨hmix, hsub⟩ := hgain (u i) hcont hsup hraw
  refine ⟨?_, ?_, fun hs => hderiv hs (u i) (hreg i).2.1 hmix, ?_⟩
  · intro x hx h k hh hk
    exact (hmix x hx h k hh hk).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBC (Real.rpow_nonneg (norm_nonneg h) _))
        (Real.rpow_nonneg (norm_nonneg k) _))
  · intro hs x hx y hy
    exact (hsub hs x hx y hy).trans
      (mul_le_mul_of_nonneg_right hBC (Real.rpow_nonneg dist_nonneg _))
  · intro hpEq h hh
    obtain ⟨v, K, hv, hK, hsame, hb⟩ := hlocal h hh ‖h‖⁻¹ i
    rw [hpEq, Real.rpow_one] at hb
    intro D w
    exact normalized_row (U := U) (w := w) (D := D) (h := h)
      Metric.isOpen_ball hA.le hAC hv hK (fun x hx => hsame x (hU hx)) hb

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedWeakRowsImproveTheLocalHolderExponentAndSupplyTheFirstDerivativeOnInnerBalls
