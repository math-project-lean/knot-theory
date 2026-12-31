import KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedWeakRowsImproveTheLocalHolderExponentAndSupplyTheFirstDerivativeOnInnerBalls
import KnotHolonomy.ProofExecution20261113.OriginalTheNormalizedSignedEquationHasTheSameUniformHolderControlOfTheActualLowerOrderCorrection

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
open OriginalTheNormalizedSignedEquationHasTheSameUniformHolderControlOfTheActualLowerOrderCorrection
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (G4 signedRaw)
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 130000000
set_option maxRecDepth 40000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalMixedIncrementsForAllNormalizedFirstDifferencesOfTheActualSignedRows

private theorem classical_to_exponent_one
    {Ω : Set E4} (hc : Convex ℝ Ω) {L : ℝ}
    {v : E4 → ℝ}
    (hv : ∀ x ∈ Ω, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ L) :
    ContinuousOn v Ω ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω, ‖v x - v y‖ ≤ L * dist x y ^ (1 : ℝ) := by
  have hd : ∀ x ∈ Ω, DifferentiableAt ℝ v x :=
    fun x hx => (hv x hx).1.differentiableAt
  have hb : ∀ x ∈ Ω, ‖fderiv ℝ v x‖ ≤ L :=
    fun x hx => (hv x hx).2
  constructor
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx y hy
    rw [Real.rpow_one, dist_eq_norm]
    exact hc.norm_image_sub_le_of_norm_fderiv_le hd hb hy hx

private theorem restrict_classical_data
    {Ω T : Set E4} (hT : T ⊆ Ω) {L p : ℝ}
    (v : E4 → ℝ)
    (hv :
      (∀ x ∈ Ω, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ L) ∧
      ContinuousOn (fderiv ℝ v) Ω ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ L * dist x y ^ p) :
    (∀ x ∈ T, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ L) ∧
    ContinuousOn (fderiv ℝ v) T ∧
    ∀ x ∈ T, ∀ y ∈ T, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ L * dist x y ^ p := by
  refine ⟨?_, hv.2.1.mono hT, ?_⟩
  · intro x hx
    exact hv.1 x (hT hx)
  · intro x hx y hy
    exact hv.2.2 x (hT hx) y (hT hy)

private theorem restrict_sixth_power_jet
    {Ω T : Set E4} (ho : IsOpen Ω) (ht : IsOpen T) (hT : T ⊆ Ω)
    {v K : E4 → ℝ} {j : Fin 4}
    (hm : MemLp K 6 (volume.restrict Ω))
    (hw : lebesgueWeakJet Ω v K j) :
    MemLp K 6 (volume.restrict T) ∧ lebesgueWeakJet T v K j := by
  have hμ : (volume : Measure E4).restrict T ≤ volume.restrict Ω :=
    Measure.restrict_mono hT le_rfl
  have hall : WholeWeakRow Ω j v K :=
    (the_actual_local_tests_are_the_same_whole_supported_tests Ω ho j v K).mp hw
  refine ⟨hm.mono_measure hμ, ?_⟩
  apply (the_actual_local_tests_are_the_same_whole_supported_tests T ht j v K).mpr
  intro φ hφ hc hs
  exact hall φ hφ hc (hs.trans hT)

private theorem normalized_jet_data
    {S : Set E4} {A H : ℝ} (hAH : A ≤ H)
    (w : Fin 4 → E4 → ℝ) (K : Fin 4 → Fin 4 → E4 → ℝ)
    (hk : ∀ i, MemLp (w i) 6 (volume.restrict S) ∧
      ∀ j, MemLp (K j i) 6 (volume.restrict S) ∧
        (eLpNorm (K j i) 6 (volume.restrict S)).toReal ≤ A ∧
        lebesgueWeakJet S (w i) (K j i) j) :
    (∀ i, MemLp (w i) 6 (volume.restrict S)) ∧
    ∀ j i, MemLp (K j i) 6 (volume.restrict S) ∧
      (eLpNorm (K j i) 6 (volume.restrict S)).toReal ≤ H ∧
      lebesgueWeakJet S (w i) (K j i) j := by
  refine ⟨fun i => (hk i).1, ?_⟩
  intro j i
  obtain ⟨hm, hn, hw⟩ := (hk i).2 j
  exact ⟨hm, hn.trans hAH, hw⟩

private theorem normalized_holder_data
    {S : Set E4} {B H p : ℝ} (hBH : B ≤ H)
    (w F : Fin 4 → E4 → ℝ)
    (h : ∀ i, ContinuousOn (w i) S ∧
      (∀ x ∈ S, ‖w i x‖ ≤ B ∧ ‖F i x‖ ≤ B) ∧
      ∀ x ∈ S, ∀ y ∈ S, ‖w i x - w i y‖ ≤ B * dist x y ^ p ∧
        ‖F i x - F i y‖ ≤ B * dist x y ^ p) :
    ∀ i, ContinuousOn (w i) S ∧ (∀ x ∈ S, ‖w i x‖ ≤ H) ∧
      ∀ x ∈ S, ∀ y ∈ S, ‖w i x - w i y‖ ≤ H * dist x y ^ p ∧
        ‖F i x - F i y‖ ≤ H * dist x y ^ p := by
  intro i
  obtain ⟨hc, hb, hinc⟩ := h i
  refine ⟨hc, ?_, ?_⟩
  · intro x hx
    exact (hb x hx).1.trans hBH
  · intro x hx y hy
    have hpow : 0 ≤ dist x y ^ p :=
      Real.rpow_nonneg dist_nonneg _
    have hscale := mul_le_mul_of_nonneg_right hBH hpow
    obtain ⟨hw, hF⟩ := hinc x hx y hy
    exact ⟨hw.trans hscale, hF.trans hscale⟩


theorem every_normalized_difference_of_the_same_signed_system_has_the_mixed_and_subcritical_gain :
  ∀ (ε : ℝ), (ε = 1 ∨ ε = -1) → ∃ η : ℝ, 0 < η ∧
    ∀ (a : E4) (d p L : ℝ), 0 < d → 5*d ≤ 1 → 0 < p → p ≤ 1 → 0 ≤ L →
      let Ω := Metric.ball a (5*(5*d))
      let Q := Metric.closedBall a (5*(5*d))
      let U := Metric.ball a d
      let μ : Measure E4 := volume
      ∀ g : E4 → G4, ContDiffOn ℝ ∞ g Q → (∀ x ∈ Q, (g x).PosDef) →
        (∀ x ∈ Ω, ‖g x - 1‖ ≤ η) →
      let good := fun v : E4 → ℝ =>
        (∀ x ∈ Ω, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ L) ∧
        ContinuousOn (fderiv ℝ v) Ω ∧
        ∀ x ∈ Ω, ∀ y ∈ Ω, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ L * dist x y ^ p
      (∀ k j i, good (fun x => signedRaw (g x) ε k j i)) →
      ∃ C : ℝ, 0 < C ∧
      ∀ (u f : Fin 4 → E4 → ℝ) (J : Fin 4 → Fin 4 → E4 → ℝ),
        (∀ i, MemLp (u i) 6 (μ.restrict Ω)) →
        (∀ j i, MemLp (J j i) 6 (μ.restrict Ω) ∧
          (eLpNorm (J j i) 6 (μ.restrict Ω)).toReal ≤ L ∧
          lebesgueWeakJet Ω (u i) (J j i) j) →
        (∀ᵐ x ∂μ.restrict Ω, ∀ k,
          (∑ j, ∑ i, signedRaw (g x) ε k j i * J j i x) = f k x) →
        (∀ i, (∀ x ∈ Ω, ‖u i x‖ ≤ L) ∧ good (u i) ∧ good (f i)) →
        ∀ i : Fin 4, ∀ v : E4, ‖v‖ ≤ d →
        let W := fun x => ‖v‖⁻¹ * (u i (x + v) - u i x)
        (∀ x ∈ U, ∀ h k : E4, ‖h‖ ≤ d → ‖k‖ ≤ d →
          ‖(W ((x + k) + h) - W (x + k)) - (W (x + h) - W x)‖ ≤
            C * ‖h‖ ^ p * ‖k‖ ^ (1/3 : ℝ)) ∧
        (p + 1/3 < 1 → ∀ x ∈ U, ∀ y ∈ U,
          ‖W x - W y‖ ≤ C * dist x y ^ (p + 1/3)) := by
  intro ε hε
  obtain ⟨η, hη, hgain⟩ :=
    the_actual_signed_weak_equation_gives_the_mixed_increment_the_local_holder_gain_and_the_derivative
      ε hε
  refine ⟨η, hη, ?_⟩
  intro a d p L hd hd5 hp hp1 hL Ω Q U μ g hg hpos hsmall good hcoeff
  let r := 5*d
  let T := Metric.ball a (3*r)
  let S := Metric.ball a r
  let P := Metric.closedBall a r
  have hr : 0 < r := mul_pos (by norm_num) hd
  have hdR : d ≤ r := by
    change d ≤ 5*d
    linarith
  have hd1 : d ≤ 1 := hdR.trans hd5
  have hT : T ⊆ Ω :=
    Metric.ball_subset_ball (show 3*r ≤ 5*r by linarith only [hr])
  have hS : S ⊆ Ω :=
    Metric.ball_subset_ball (show r ≤ 5*r by linarith only [hr])
  have hP : P ⊆ Q :=
    Metric.closedBall_subset_closedBall (show r ≤ 5*r by linarith only [hr])
  have ho : IsOpen Ω := Metric.isOpen_ball
  have ht : IsOpen T := Metric.isOpen_ball
  have hc : Convex ℝ Ω := convex_ball a _
  have hμ : μ.restrict T ≤ μ.restrict Ω :=
    Measure.restrict_mono hT le_rfl
  -- Both estimates are fixed before choosing the solution or its increment.
  obtain ⟨A, hA, houter⟩ :=
    hgain a r 1 L hr hd5 zero_lt_one le_rfl hL g hg hpos hsmall
  obtain ⟨B, hB, hcorrect⟩ :=
    the_normalized_system_has_the_same_coefficient_matrix_and_a_uniform_holder_bound_for_its_rhs
      p L hp hL
  let H := max A B
  have hAH : A ≤ H := le_max_left _ _
  have hBH : B ≤ H := le_max_right _ _
  have hH : 0 ≤ H := hB.le.trans hBH
  have hgP : ContDiffOn ℝ ∞ g P := hg.mono hP
  have hposP : ∀ x ∈ P, (g x).PosDef :=
    fun x hx => hpos x (hP hx)
  have hsmallS : ∀ x ∈ S, ‖g x - 1‖ ≤ η :=
    fun x hx => hsmall x (hS hx)
  obtain ⟨C, hC, hinner⟩ :=
    hgain a d p H hd hd1 hp hp1 hH g hgP hposP hsmallS
  refine ⟨C, hC, ?_⟩
  intro u f J hu hJ heq hreg
  have hfirst (i : Fin 4) :
      ContinuousOn (u i) Ω ∧ (∀ x ∈ Ω, ‖u i x‖ ≤ L) ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        ‖u i x - u i y‖ ≤ L * dist x y ^ (1 : ℝ) ∧
        ‖f i x - f i y‖ ≤ L * dist x y ^ (1 : ℝ) := by
    obtain ⟨hb, hui, hfi⟩ := hreg i
    have huc := classical_to_exponent_one hc hui.1
    have hfc := classical_to_exponent_one hc hfi.1
    refine ⟨huc.1, hb, ?_⟩
    intro x hx y hy
    exact ⟨huc.2 x hx y hy, hfc.2 x hx y hy⟩
  have hrows := houter u f J hu hJ heq hfirst
  let M := fun x : E4 => signedRaw (g x) ε
  let goodT := fun z : E4 → ℝ =>
    (∀ x ∈ T, HasFDerivAt z (fderiv ℝ z x) x ∧ ‖fderiv ℝ z x‖ ≤ L) ∧
    ContinuousOn (fderiv ℝ z) T ∧
    ∀ x ∈ T, ∀ y ∈ T, ‖fderiv ℝ z x - fderiv ℝ z y‖ ≤ L * dist x y ^ p
  have hrestrict (z : E4 → ℝ) (hz : good z) : goodT z :=
    restrict_classical_data hT (L := L) (p := p) z hz
  have hMT (k j i : Fin 4) : goodT (fun x => M x k j i) :=
    hrestrict _ (hcoeff k j i)
  have hufT (i : Fin 4) : goodT (u i) ∧ goodT (f i) :=
    ⟨hrestrict _ (hreg i).2.1, hrestrict _ (hreg i).2.2⟩
  have hJT (j i : Fin 4) :
      MemLp (J j i) 6 (μ.restrict T) ∧
      lebesgueWeakJet T (u i) (J j i) j :=
    restrict_sixth_power_jet ho ht hT (hJ j i).1 (hJ j i).2.2
  have heqT : ∀ᵐ x ∂μ.restrict T, ∀ k,
      (∑ j, ∑ i, M x k j i * J j i x) = f k x :=
    ae_mono hμ heq
  have hsys := hcorrect a r hr M u f J hMT hufT hJT heqT
  intro i v hv W
  have hvr : ‖v‖ ≤ r := hv.trans hdR
  let δ := fun (z : E4 → ℝ) (x : E4) => ‖v‖⁻¹ * (z (x + v) - z x)
  let w := fun l : Fin 4 => δ (u l)
  let K := fun j l : Fin 4 => δ (J j l)
  let F := fun (k : Fin 4) (x : E4) => δ (f k) x -
    ∑ j, ∑ l, δ (fun y => M y k j l) x * coordinateDerivative (u l) j (x + v)
  -- The outer rows already include the zero increment.
  have hjet (l : Fin 4) :
      MemLp (w l) 6 (μ.restrict S) ∧
      ∀ j, MemLp (K j l) 6 (μ.restrict S) ∧
        (eLpNorm (K j l) 6 (μ.restrict S)).toReal ≤ A ∧
        lebesgueWeakJet S (w l) (K j l) j :=
    (hrows l).2.2.2 rfl v hvr
  obtain ⟨hw, hK⟩ := normalized_jet_data (S := S) hAH w K hjet
  have hpair := hsys.2.2 v hvr
  have hF : ∀ᵐ x ∂μ.restrict S, ∀ k,
      (∑ j, ∑ l, M x k j l * K j l x) = F k x :=
    hpair.1
  have hholder := normalized_holder_data (S := S) (p := p) hBH w F hpair.2
  have hresult := hinner w F K hw hK hF hholder i
  exact ⟨hresult.1, hresult.2.1⟩

end KnotHolonomy.ProofExecution20261113.OriginalMixedIncrementsForAllNormalizedFirstDifferencesOfTheActualSignedRows
