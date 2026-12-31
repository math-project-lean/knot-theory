import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalScalarEstimatesUseTheTrueSignOnEachOrdinaryAndBranchedWindow
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalVectorFieldImprovesOnEachBallWithItsTrueFirstAndSecondDerivativeLimits
import KnotHolonomy.ProofExecution20261113.OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation
import KnotHolonomy.ProofExecution20261113.OriginalUniformScalarBoundsRecoverTheActualEuclideanFieldAndItsFirstAndSecondFrechetDerivatives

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
open OriginalTheSamePhysicalVectorFieldImprovesOnEachBallWithItsTrueFirstAndSecondDerivativeLimits
open OriginalLocalUniformHolderBoundsAndActualUniformLimitsExtendOverEveryCompactPartOfAnOpenWindow
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (G4 signedRaw C)
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 219000000
set_option maxRecDepth 74000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 2000000
open OriginalTheSamePhysicalScalarEstimatesUseTheTrueSignOnEachOrdinaryAndBranchedWindow
open OriginalUniformScalarBoundsRecoverTheActualEuclideanFieldAndItsFirstAndSecondFrechetDerivatives
open OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation
open private bounded_fields regular_fields bounded_derivatives regular_derivatives from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalVectorFieldImprovesOnEachBallWithItsTrueFirstAndSecondDerivativeLimits
open private small_closed_window improve_on_compacts from
  KnotHolonomy.ProofExecution20261113.OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation
set_option maxHeartbeats 402000000
set_option maxRecDepth 110000
set_option synthInstance.maxHeartbeats 2900000

namespace KnotHolonomy.ProofExecution20261113.OriginalBothActualPhysicalOrientationsGiveTheSameTwoInteriorImprovementsForTheirOwnVectorEquations

private theorem signed_vector_ball (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
  ∃ θ : ℝ, 0 < θ ∧
    ∀ (Ω : Set E4), IsOpen Ω →
    ∀ (g : E4 → G4), ContDiffOn ℝ ∞ g Ω → (∀ x ∈ Ω, (g x).PosDef) →
    (∀ x ∈ Ω, ∀ j k : Fin 4, |(1 : G4) j k - (g x)⁻¹ j k| ≤ θ) →
    ∀ (B : E4 → C →L[ℝ] C) (T : E4 → C →L[ℝ] C →L[ℝ] C),
      ContDiffOn ℝ ∞ B Ω → ContDiffOn ℝ ∞ T Ω →
    ∀ (a : E4) (d p L : ℝ), 0 < d → 5*d ≤ 1 → 0 < p → p ≤ 1 → 0 ≤ L →
    let K := Metric.closedBall a (5*(5*d))
    let O := Metric.ball a (5*(5*d))
    let U := Metric.ball a d
    let m := (volume : Measure E4).restrict O
    K ⊆ Ω →
    let basic := fun (A : ℝ) (v : E4 → C) =>
      (∀ x ∈ K, ‖v x‖ ≤ A) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖v x - v y‖ ≤ A * dist x y ^ p
    let reg := fun (A : ℝ) (v : E4 → C) =>
      (∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ A) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ A * dist x y ^ p
    ∀ (w : ℕ → E4 → C) (z : E4 → C) (S : ℕ → E4 → C)
      (J : ℕ → Fin 3 → Fin 4 → Fin 4 → E4 → ℝ),
    let y := fun (v : E4 → C) (t : Fin 3 × Fin 4) (x : E4) => (v x).ofLp t
    let H := fun (n : ℕ) (x : E4) => S n x + B x (w n x) + T x (w n x) (w n x)
    (∀ n, basic L (w n) ∧ basic L (S n)) →
    (∀ n c, (∀ i, MemLp (y (w n) (c,i)) 6 m) ∧
      (∀ j i, MemLp (J n c j i) 6 m ∧ (eLpNorm (J n c j i) 6 m).toReal ≤ L ∧
        lebesgueWeakJet O (y (w n) (c,i)) (J n c j i) j) ∧
      (∀ᵐ x ∂m, ∀ k, (∑ j, ∑ i, signedRaw (g x) ε k j i * J n c j i x) = y (H n) (c,k) x)) →
    basic L z → TendstoUniformlyOn w z atTop O →
    (
      let u := w
      let v := z
      (p + 1/3 < 1 →
        ∃ A : ℝ, 0 < A ∧
          let bound := fun b : E4 → C =>
            (∀ x ∈ U, ‖b x‖ ≤ A) ∧
            ∀ x ∈ U, ∀ y ∈ U, ‖b x - b y‖ ≤ A * dist x y ^ (p + 1/3)
          (∀ n, bound (u n)) ∧ bound v) ∧
      (1 < p + 1/3 →
        ∃ A : ℝ, 0 < A ∧
          let regular := fun b : E4 → C =>
            (∀ x ∈ U, HasFDerivAt b (fderiv ℝ b x) x ∧ ‖fderiv ℝ b x‖ ≤ A) ∧
            (∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ A * dist x y ^ (p + 1/3 - 1))
          (∀ n, regular (u n)) ∧ regular v ∧
          TendstoUniformlyOn (fun n => fderiv ℝ (u n)) (fderiv ℝ v) atTop U)) ∧
    ((∀ n, reg L (w n) ∧ reg L (S n)) → reg L z →
      TendstoUniformlyOn (fun n => fderiv ℝ (w n)) (fderiv ℝ z) atTop O →
      let u := fun n => fderiv ℝ (w n)
      let v := fderiv ℝ z
      (p + 1/3 < 1 →
        ∃ A : ℝ, 0 < A ∧
          let bound := fun b : E4 → E4 →L[ℝ] C =>
            (∀ x ∈ U, ‖b x‖ ≤ A) ∧
            ∀ x ∈ U, ∀ y ∈ U, ‖b x - b y‖ ≤ A * dist x y ^ (p + 1/3)
          (∀ n, bound (u n)) ∧ bound v) ∧
      (1 < p + 1/3 →
        ∃ A : ℝ, 0 < A ∧
          let regular := fun b : E4 → E4 →L[ℝ] C =>
            (∀ x ∈ U, HasFDerivAt b (fderiv ℝ b x) x ∧ ‖fderiv ℝ b x‖ ≤ A) ∧
            (∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ A * dist x y ^ (p + 1/3 - 1))
          (∀ n, regular (u n)) ∧ regular v ∧
          TendstoUniformlyOn (fun n => fderiv ℝ (u n)) (fderiv ℝ v) atTop U)) := by
  obtain ⟨θ, hθ, rows⟩ :=
    either_fixed_physical_orientation_supplies_the_two_scalar_gains_with_one_inverse_metric_threshold
      ε hε
  refine ⟨θ, hθ, ?_⟩
  intro Ω hΩ g hg hpos hinv B T hB hT a d p L hd hd₁ hp hp₁ hL K O U m hK basic reg w z S J y H hb he hz hc
  have hO : IsOpen O := Metric.isOpen_ball
  have hU : IsOpen U := Metric.isOpen_ball
  have hOK : O ⊆ K := Metric.ball_subset_closedBall
  have hUO : U ⊆ O := by
    apply Metric.ball_subset_ball
    linarith only [hd]
  have hUK : U ⊆ K := hUO.trans hOK
  obtain ⟨M, hM, recover⟩ :=
    the_real_components_recover_the_uniform_limits_and_estimates_through_the_second_derivative
      (E := E4) (ι := Fin 3 × Fin 4) L hL
  have limits := (recover O hO p).2 w z
  have coords : ∀ t, TendstoUniformlyOn (fun n => y (w n) t) (y z t) atTop O :=
    limits.1.mp hc
  obtain ⟨⟨A, hA, values⟩, nextStage⟩ :=
    rows Ω hΩ g hg hpos hinv B T hB hT a d p L hd hd₁ hp hp₁ hL hK
      w z S J hb he coords
  constructor
  · intro u v
    constructor
    · intro low
      refine bounded_fields U hU (p + 1/3) w z L A hA ?_ ?_ ?_
      · intro n x hx
        exact (hb n).1.1 x (hUK hx)
      · intro x hx
        exact hz.1 x (hUK hx)
      · intro t
        exact (values t).1 low
    · intro high
      refine regular_fields U hU (p + 1/3 - 1) w z A hA ?_
      intro t
      exact (values t).2 high
  · intro hr hrz hconv u v
    have dw : ∀ n, ∀ x ∈ O, DifferentiableAt ℝ (w n) x := by
      intro n x hx
      exact ((hr n).1.1 x (hOK hx)).1.differentiableAt
    have dz : ∀ x ∈ O, DifferentiableAt ℝ z x := by
      intro x hx
      exact (hrz.1 x (hOK hx)).1.differentiableAt
    have coordDerivs : ∀ t,
        TendstoUniformlyOn (fun n => fderiv ℝ (y (w n) t))
          (fderiv ℝ (y z t)) atTop O :=
      (limits.2.1 dw dz).mp hconv
    obtain ⟨D, hD, derivs⟩ := nextStage hr coordDerivs
    constructor
    · intro low
      refine bounded_derivatives U hU (p + 1/3) w z L D hD ?_ ?_ ?_
      · intro n x hx
        exact (hr n).1.1 x (hUK hx)
      · intro x hx
        exact hrz.1 x (hUK hx)
      · intro t
        exact (derivs t).1 low
    · intro high
      refine regular_derivatives U hU (p + 1/3 - 1) w z D hD ?_ ?_ ?_
      · intro n x hx
        exact dw n x (hUO hx)
      · intro x hx
        exact dz x (hUO hx)
      · intro t
        exact (derivs t).2 high

theorem either_fixed_orientation_supplies_all_compact_estimates_for_the_actual_vector_field_and_its_derivatives :
  ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
    ∃ θ : ℝ, 0 < θ ∧
    ∀ (Ω : Set E4), IsOpen Ω →
    ∀ (g : E4 → G4), ContDiffOn ℝ ∞ g Ω → (∀ x ∈ Ω, (g x).PosDef) →
    (∀ x ∈ Ω, ∀ j k : Fin 4, |(1 : G4) j k - (g x)⁻¹ j k| ≤ θ) →
    ∀ (B : E4 → C →L[ℝ] C) (T : E4 → C →L[ℝ] C →L[ℝ] C),
      ContDiffOn ℝ ∞ B Ω → ContDiffOn ℝ ∞ T Ω →
    ∀ (w : ℕ → E4 → C) (z : E4 → C) (S : ℕ → E4 → C)
      (J : ℕ → Fin 3 → Fin 4 → Fin 4 → E4 → ℝ),
    let y := fun (v : E4 → C) (t : Fin 3 × Fin 4) (x : E4) => (v x).ofLp t
    let H := fun (n : ℕ) (x : E4) => S n x + B x (w n x) + T x (w n x) (w n x)
    (∃ L : ℝ, 0 < L ∧ ∀ O : Set E4, IsOpen O → O ⊆ Ω →
      let m := (volume : Measure E4).restrict O
    (∀ n c, (∀ i, MemLp (y (w n) (c,i)) 6 m) ∧
      (∀ j i, MemLp (J n c j i) 6 m ∧ (eLpNorm (J n c j i) 6 m).toReal ≤ L ∧
        lebesgueWeakJet O (y (w n) (c,i)) (J n c j i) j) ∧
      (∀ᵐ x ∂m, ∀ k, (∑ j, ∑ i, signedRaw (g x) ε k j i * J n c j i x) = y (H n) (c,k) x))) →
    ∀ p : ℝ, 0 < p → p ≤ 1 →
    SameInteriorHolderLimit Ω p w z → SameInteriorHolderBounds Ω p S →
    let D := fun n => fderiv ℝ (w n)
    let R := fderiv ℝ z
    let diff := fun u : E4 → C => ∀ x ∈ Ω, DifferentiableAt ℝ u x
    let first := (∀ n, diff (w n)) ∧ diff z
    ((p + 1/3 < 1 → SameInteriorHolderLimit Ω (p + 1/3) w z) ∧
      (1 < p + 1/3 → first ∧ SameInteriorHolderLimit Ω (p + 1/3 - 1) D R)) ∧
    (first → (∀ n, diff (S n)) → SameInteriorHolderLimit Ω p D R →
      SameInteriorHolderBounds Ω p (fun n => fderiv ℝ (S n)) →
      (p + 1/3 < 1 → SameInteriorHolderLimit Ω (p + 1/3) D R) ∧
      (1 < p + 1/3 →
        (∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (D n) x) ∧
        (∀ x ∈ Ω, DifferentiableAt ℝ R x) ∧
        SameInteriorHolderLimit Ω (p + 1/3 - 1)
          (fun n => fderiv ℝ (D n)) (fderiv ℝ R))) := by
  intro ε hε
  obtain ⟨θ, hθ, interior⟩ :=
    signed_vector_ball ε hε
  refine ⟨θ, hθ, ?_⟩
  intro Ω hΩ g hg hpos hinv B T hB hT w z S J y H hweak p hp hp₁ hlim hS D R diff first
  obtain ⟨L₀, hL₀, weak⟩ := hweak
  have system := interior Ω hΩ g hg hpos hinv B T hB hT
  let good := fun (K : Set E4) (L : ℝ) (b : E4 → C) =>
    (∀ x ∈ K, ‖b x‖ ≤ L) ∧
    ∀ x ∈ K, ∀ y ∈ K, ‖b x - b y‖ ≤ L * dist x y ^ p
  have run (a : E4) (d L : ℝ) (hd : 0 < d) (hd₁ : 5*d ≤ 1) (hL : L₀ ≤ L)
      (hsub : Metric.closedBall a (5*(5*d)) ⊆ Ω)
      (hw : ∀ n, good (Metric.closedBall a (5*(5*d))) L (w n))
      (hz : good (Metric.closedBall a (5*(5*d))) L z)
      (hs : ∀ n, good (Metric.closedBall a (5*(5*d))) L (S n)) :=
    system a d p L hd hd₁ hp hp₁ (hL₀.le.trans hL) hsub w z S J
      (fun n => ⟨hw n, hs n⟩)
      (by
        intro n c
        have ho : Metric.ball a (5*(5*d)) ⊆ Ω :=
          Metric.ball_subset_closedBall.trans hsub
        obtain ⟨hmem, hjet, heq⟩ :=
          weak (Metric.ball a (5*(5*d))) Metric.isOpen_ball ho n c
        refine ⟨hmem, ?_, heq⟩
        intro j i
        obtain ⟨hji, hnorm, hweakji⟩ := hjet j i
        exact ⟨hji, hnorm.trans hL, hweakji⟩)
      hz ((hlim _ (isCompact_closedBall _ _) hsub).1.mono Metric.ball_subset_closedBall)
  constructor
  · refine improve_on_compacts Ω p hp w z hlim ?_
    intro a ha
    obtain ⟨d, hd, hd₁, hsub⟩ := small_closed_window Ω hΩ a ha
    let K := Metric.closedBall a (5*(5*d))
    have hK : IsCompact K := isCompact_closedBall _ _
    have allBounds := (eventually_ge_atTop L₀).and
      ((hlim K hK hsub).2.and (hS K hK hsub))
    obtain ⟨L, hL, ⟨hw, hz⟩, hs⟩ := allBounds.exists
    exact ⟨d, hd, (run a d L hd hd₁ hL hsub hw hz hs).1⟩
  · intro hfirst hdiffS hD hDS
    have gain : (p + 1/3 < 1 → SameInteriorHolderLimit Ω (p + 1/3) D R) ∧
        (1 < p + 1/3 →
          ((∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (D n) x) ∧
            (∀ x ∈ Ω, DifferentiableAt ℝ R x)) ∧
          SameInteriorHolderLimit Ω (p + 1/3 - 1)
            (fun n => fderiv ℝ (D n)) (fderiv ℝ R)) := by
      refine improve_on_compacts Ω p hp D R hD ?_
      intro a ha
      obtain ⟨d, hd, hd₁, hsub⟩ := small_closed_window Ω hΩ a ha
      let K := Metric.closedBall a (5*(5*d))
      have hK : IsCompact K := isCompact_closedBall _ _
      have base := (hlim K hK hsub).2.and (hS K hK hsub)
      have jets := (hD K hK hsub).2.and (hDS K hK hsub)
      have allBounds := (eventually_ge_atTop L₀).and (base.and jets)
      obtain ⟨L, hL, ⟨⟨hw, hz⟩, hs⟩, ⟨hdw, hdz⟩, hds⟩ := allBounds.exists
      have second := (run a d L hd hd₁ hL hsub hw hz hs).2
      refine ⟨d, hd, second ?_ ?_ ?_⟩
      · intro n
        constructor
        · refine ⟨?_, (hdw n).2⟩
          intro x hx
          exact ⟨(hfirst.1 n x (hsub hx)).hasFDerivAt, (hdw n).1 x hx⟩
        · refine ⟨?_, (hds n).2⟩
          intro x hx
          exact ⟨(hdiffS n x (hsub hx)).hasFDerivAt, (hds n).1 x hx⟩
      · refine ⟨?_, hdz.2⟩
        intro x hx
        exact ⟨(hfirst.2 x (hsub hx)).hasFDerivAt, hdz.1 x hx⟩
      · exact (hD K hK hsub).1.mono Metric.ball_subset_closedBall
    refine ⟨gain.1, ?_⟩
    intro high
    obtain ⟨⟨hw, hz⟩, hconv⟩ := gain.2 high
    exact ⟨hw, hz, hconv⟩

end KnotHolonomy.ProofExecution20261113.OriginalBothActualPhysicalOrientationsGiveTheSameTwoInteriorImprovementsForTheirOwnVectorEquations
