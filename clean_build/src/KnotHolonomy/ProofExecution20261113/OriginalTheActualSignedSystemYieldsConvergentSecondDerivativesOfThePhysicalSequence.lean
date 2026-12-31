import KnotHolonomy.ProofExecution20261113.OriginalMixedIncrementsForAllNormalizedFirstDifferencesOfTheActualSignedRows
import KnotHolonomy.ProofExecution20261113.OriginalTheActualSecondDerivativesConvergeLocallyUnderMixedBoundsForTheSameNormalizedDifferences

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
open OriginalMixedIncrementsForAllNormalizedFirstDifferencesOfTheActualSignedRows
open OriginalTheActualSecondDerivativesConvergeLocallyUnderMixedBoundsForTheSameNormalizedDifferences
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (G4 signedRaw)
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 121000000
set_option maxRecDepth 44000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedSystemYieldsConvergentSecondDerivativesOfThePhysicalSequence

private theorem derivative_buffer
    (a : E4) {d : ℝ} (hd : 0 < d) :
    {y : E4 | ∃ x ∈ Metric.ball a d, ∃ h : E4, ‖h‖ ≤ 2*d ∧ y = x + h} ⊆
      Metric.ball a (5*(5*d)) := by
  rintro y ⟨x, hx, h, hh, rfl⟩
  have hx' : dist x a < d := Metric.mem_ball.mp hx
  have hstep : dist (x + h) x = ‖h‖ := by
    rw [dist_eq_norm, add_sub_cancel_left]
  apply Metric.mem_ball.mpr
  calc
    dist (x + h) a ≤ dist (x + h) x + dist x a := dist_triangle _ _ _
    _ = ‖h‖ + dist x a := by rw [hstep]
    _ < 2*d + d := add_lt_add_of_le_of_lt hh hx'
    _ ≤ 5*(5*d) := by linarith only [hd]

private theorem restrict_derivative_sequence
    {V Ω : Set E4} (hV : V ⊆ Ω)
    (u : ℕ → E4 → ℝ) (w : E4 → ℝ) {L : ℝ}
    (hu : ∀ n, ∀ x ∈ Ω,
      HasFDerivAt (u n) (fderiv ℝ (u n) x) x ∧ ‖fderiv ℝ (u n) x‖ ≤ L)
    (hc : TendstoUniformlyOn (fun n => fderiv ℝ (u n)) (fderiv ℝ w) atTop Ω) :
    (∀ n, ∀ x ∈ V,
      HasFDerivAt (u n) (fderiv ℝ (u n) x) x ∧ ‖fderiv ℝ (u n) x‖ ≤ L) ∧
    TendstoUniformlyOn (fun n => fderiv ℝ (u n)) (fderiv ℝ w) atTop V := by
  refine ⟨?_, hc.mono hV⟩
  intro n x hx
  exact hu n x (hV hx)

private theorem mixed_as_scalar_action
    {U : Set E4} {p d A : ℝ} (f : E4 → ℝ) (v : E4)
    (h :
      let W := fun x => ‖v‖⁻¹ * (f (x + v) - f x)
      ∀ x ∈ U, ∀ h k : E4, ‖h‖ ≤ d → ‖k‖ ≤ d →
        ‖(W ((x + k) + h) - W (x + k)) - (W (x + h) - W x)‖ ≤
          A * ‖h‖ ^ p * ‖k‖ ^ (1/3 : ℝ)) :
    let Z := fun x => ‖v‖⁻¹ • (f (x + v) - f x)
    ∀ x ∈ U, ∀ h k : E4, ‖h‖ ≤ d → ‖k‖ ≤ d →
      ‖(Z ((x + k) + h) - Z (x + k)) - (Z (x + h) - Z x)‖ ≤
        A * ‖h‖ ^ p * ‖k‖ ^ (1/3 : ℝ) := by
  intro Z x hx s t hs ht
  simpa only [Z, smul_eq_mul] using h x hx s t hs ht

private theorem holder_as_scalar_action
    {U : Set E4} {s A C : ℝ} (hAC : A ≤ C)
    (f : E4 → ℝ) (v : E4)
    (h :
      let W := fun x => ‖v‖⁻¹ * (f (x + v) - f x)
      ∀ x ∈ U, ∀ y ∈ U, ‖W x - W y‖ ≤ A * dist x y ^ s) :
    let Z := fun x => ‖v‖⁻¹ • (f (x + v) - f x)
    ∀ x ∈ U, ∀ y ∈ U, ‖Z x - Z y‖ ≤ C * dist x y ^ s := by
  intro Z x hx y hy
  have hscale : A * dist x y ^ s ≤ C * dist x y ^ s :=
    mul_le_mul_of_nonneg_right hAC (Real.rpow_nonneg dist_nonneg _)
  apply le_trans _ hscale
  simpa only [Z, smul_eq_mul] using h x hx y hy

private theorem derivative_bound_of_remainder
    {U : Set E4} {d s B C : ℝ} (hBC : B ≤ C)
    (g : E4 → E4 →L[ℝ] ℝ)
    (hg :
      (∀ x ∈ U, HasFDerivAt g (fderiv ℝ g x) x ∧ ‖fderiv ℝ g x‖ ≤ B ∧
        ∀ h : E4, ‖h‖ ≤ d →
          ‖g (x + h) - g x - fderiv ℝ g x h‖ ≤ B * ‖h‖ ^ s) ∧
      ∀ x ∈ U, ∀ y ∈ U,
        ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ B * dist x y ^ (s - 1)) :
    (∀ x ∈ U, HasFDerivAt g (fderiv ℝ g x) x ∧ ‖fderiv ℝ g x‖ ≤ C) ∧
    ∀ x ∈ U, ∀ y ∈ U,
      ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ C * dist x y ^ (s - 1) := by
  constructor
  · intro x hx
    obtain ⟨hd, hb, _⟩ := hg.1 x hx
    exact ⟨hd, hb.trans hBC⟩
  · intro x hx y hy
    apply (hg.2 x hx y hy).trans
    exact mul_le_mul_of_nonneg_right hBC (Real.rpow_nonneg dist_nonneg _)

theorem the_physical_sequence_has_one_improved_first_derivative_bound_and_convergent_second_derivatives :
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
      ∀ (u f : ℕ → Fin 4 → E4 → ℝ) (J : ℕ → Fin 4 → Fin 4 → E4 → ℝ)
        (w : Fin 4 → E4 → ℝ),
        (∀ n i, MemLp (u n i) 6 (μ.restrict Ω)) →
        (∀ n j i, MemLp (J n j i) 6 (μ.restrict Ω) ∧
          (eLpNorm (J n j i) 6 (μ.restrict Ω)).toReal ≤ L ∧
          lebesgueWeakJet Ω (u n i) (J n j i) j) →
        (∀ n, ∀ᵐ x ∂μ.restrict Ω, ∀ k,
          (∑ j, ∑ i, signedRaw (g x) ε k j i * J n j i x) = f n k x) →
        (∀ n i, (∀ x ∈ Ω, ‖u n i x‖ ≤ L) ∧ good (u n i) ∧ good (f n i)) →
        (∀ i, TendstoUniformlyOn (fun n => fderiv ℝ (u n i)) (fderiv ℝ (w i)) atTop Ω) →
        ∀ i : Fin 4,
        let D := fun n => fderiv ℝ (u n i)
        let R := fderiv ℝ (w i)
        (p + 1/3 < 1 →
          (∀ n, ∀ x ∈ U, ∀ y ∈ U, ‖D n x - D n y‖ ≤ C * dist x y ^ (p + 1/3)) ∧
            ∀ x ∈ U, ∀ y ∈ U, ‖R x - R y‖ ≤ C * dist x y ^ (p + 1/3)) ∧
        (1 < p + 1/3 →
          let regular := fun v : E4 → E4 →L[ℝ] ℝ =>
            (∀ x ∈ U, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ C) ∧
            (∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ C * dist x y ^ (p + 1/3 - 1))
          (∀ n, regular (D n)) ∧ regular R ∧
          TendstoUniformlyOn (fun n => fderiv ℝ (D n)) (fderiv ℝ R) atTop U) := by
  intro ε hε
  obtain ⟨η, hη, hphysical⟩ :=
    every_normalized_difference_of_the_same_signed_system_has_the_mixed_and_subcritical_gain
      ε hε
  refine ⟨η, hη, ?_⟩
  intro a d p L hd hd5 hp hp1 hL Ω Q U μ g hg hpos hsmall good hcoeff
  obtain ⟨A, hA, hrows⟩ :=
    hphysical a d p L hd hd5 hp hp1 hL g hg hpos hsmall hcoeff
  have hq : (0 : ℝ) < 1/3 := by norm_num
  have hs : 0 < p + 1/3 := add_pos hp hq
  let V := {y : E4 | ∃ x ∈ U, ∃ h : E4, ‖h‖ ≤ 2*d ∧ y = x + h}
  have hV : V ⊆ Ω := derivative_buffer a hd
  obtain ⟨B, hB, htransfer⟩ :=
    the_actual_first_derivatives_inherit_the_increment_gain_and_the_second_derivatives_converge_uniformly
      (E := E4) (F := ℝ) U p (1/3) d L A hp hq hd hL hA.le
  let C := max A B
  have hAC : A ≤ C := le_max_left _ _
  have hBC : B ≤ C := le_max_right _ _
  have hC : 0 < C := hB.trans_le hBC
  refine ⟨C, hC, ?_⟩
  intro u f J w hu hJ heq hreg hconv i D R
  let z := fun n : ℕ => u n i
  have hder (n : ℕ) :
      ∀ x ∈ Ω, HasFDerivAt (z n) (D n x) x ∧ ‖D n x‖ ≤ L :=
    (hreg n i).2.1.1
  obtain ⟨hdiff, hlim⟩ :=
    restrict_derivative_sequence hV z (w i) (L := L) hder (hconv i)
  let Z := fun (n : ℕ) (v x : E4) => ‖v‖⁻¹ • (z n (x + v) - z n x)
  have hactual (n : ℕ) (v : E4) (hv : ‖v‖ ≤ d) :=
    hrows (u n) (f n) (J n) (hu n) (hJ n) (heq n) (hreg n) i v hv
  have hmixed :
      ∀ n, ∀ v : E4, ‖v‖ ≤ d → ∀ x ∈ U, ∀ h k : E4, ‖h‖ ≤ d → ‖k‖ ≤ d →
        ‖(Z n v ((x + k) + h) - Z n v (x + k)) - (Z n v (x + h) - Z n v x)‖ ≤
          A * ‖h‖ ^ p * ‖k‖ ^ (1/3 : ℝ) := by
    intro n v hv
    exact mixed_as_scalar_action (U := U) (p := p) (d := d) (A := A)
      (z n) v (hactual n v hv).1
  obtain ⟨hfirst, hsecond⟩ := htransfer z (w i) hdiff hlim hmixed
  constructor
  · intro hsub
    have hholder :
        ∀ n, ∀ v : E4, ‖v‖ ≤ d → ∀ x ∈ U, ∀ y ∈ U,
          ‖Z n v x - Z n v y‖ ≤ C * dist x y ^ (p + 1/3) := by
      intro n v hv
      exact holder_as_scalar_action (U := U) (s := p + 1/3) hAC
        (z n) v ((hactual n v hv).2 hsub)
    exact hfirst (p + 1/3) C hs hC.le hholder
  · intro hsup regular
    obtain ⟨hDn, hR, hsecondLimit⟩ := hsecond hsup
    have hseq : ∀ n, regular (D n) := by
      intro n
      exact derivative_bound_of_remainder (U := U) (d := d) (s := p + 1/3)
        hBC (D n) (hDn n)
    have htarget : regular R :=
      derivative_bound_of_remainder (U := U) (d := d) (s := p + 1/3)
        hBC R hR
    exact ⟨hseq, htarget, hsecondLimit⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSignedSystemYieldsConvergentSecondDerivativesOfThePhysicalSequence
