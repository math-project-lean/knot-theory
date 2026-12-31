import KnotHolonomy.ProofExecution20261113.OriginalAllTwelvePhysicalCoordinatesImproveTogetherAtOneFixedInverseMetricThreshold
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
open OriginalAllTwelvePhysicalCoordinatesImproveTogetherAtOneFixedInverseMetricThreshold
open OriginalUniformScalarBoundsRecoverTheActualEuclideanFieldAndItsFirstAndSecondFrechetDerivatives
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (G4 signedRaw C)
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 228000000
set_option maxRecDepth 66000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalVectorFieldImprovesOnEachBallWithItsTrueFirstAndSecondDerivativeLimits

private theorem bounded_fields
    (U : Set E4) (hU : IsOpen U) (q : ℝ)
    (w : ℕ → E4 → C) (z : E4 → C)
    (L : ℝ)
    (A : ℝ) (hA : 0 < A) :
    let y := fun (v : E4 → C) (t : Fin 3 × Fin 4) (x : E4) => (v x).ofLp t
    let inc := fun b : E4 → ℝ =>
      ∀ x ∈ U, ∀ y ∈ U, ‖b x - b y‖ ≤ A * dist x y ^ q
    (∀ n, ∀ x ∈ U, ‖w n x‖ ≤ L) →
    (∀ x ∈ U, ‖z x‖ ≤ L) →
    (∀ t, (∀ n, inc (y (w n) t)) ∧ inc (y z t)) →
    ∃ M : ℝ, 0 < M ∧
      let bound := fun b : E4 → C =>
        (∀ x ∈ U, ‖b x‖ ≤ M) ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖b x - b y‖ ≤ M * dist x y ^ q
      (∀ n, bound (w n)) ∧ bound (z) := by
  intro y inc hw hz hinc
  have hLA : 0 ≤ max L A := hA.le.trans (le_max_right _ _)
  obtain ⟨M, hM, recover⟩ :=
    the_real_components_recover_the_uniform_limits_and_estimates_through_the_second_derivative
      (E := E4) (ι := Fin 3 × Fin 4) (max L A) hLA
  refine ⟨M, hM, ?_⟩
  intro bound
  have lift (v : E4 → C)
      (hv : ∀ x ∈ U, ‖v x‖ ≤ L)
      (hi : ∀ t, inc (y v t)) :
      bound (v) := by
    apply ((recover U hU q).1 v).1
    intro t
    constructor
    · intro x hx
      exact (PiLp.norm_apply_le (v x) t).trans
        ((hv x hx).trans (le_max_left _ _))
    · intro x hx b hb
      exact (hi t x hx b hb).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
  exact ⟨fun n => lift (w n) (hw n) (fun t => (hinc t).1 n),
    lift z hz (fun t => (hinc t).2)⟩

private theorem regular_fields
    (U : Set E4) (hU : IsOpen U) (q : ℝ)
    (w : ℕ → E4 → C) (z : E4 → C)
    (A : ℝ) (hA : 0 < A) :
    let y := fun (v : E4 → C) (t : Fin 3 × Fin 4) (x : E4) => (v x).ofLp t
    let scalar := fun b : E4 → ℝ =>
      (∀ x ∈ U, HasFDerivAt b (fderiv ℝ b x) x ∧ ‖fderiv ℝ b x‖ ≤ A) ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ A * dist x y ^ q
    (∀ t, (∀ n, scalar (y (w n) t)) ∧ scalar (y z t) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (y (w n) t))
        (fderiv ℝ (y z t)) atTop U) →
    ∃ M : ℝ, 0 < M ∧
      let regular := fun b : E4 → C =>
        (∀ x ∈ U, HasFDerivAt b (fderiv ℝ b x) x ∧ ‖fderiv ℝ b x‖ ≤ M) ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ M * dist x y ^ q
      (∀ n, regular (w n)) ∧ regular (z) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (w n))
        (fderiv ℝ (z)) atTop U := by
  intro y scalar h
  obtain ⟨M, hM, recover⟩ :=
    the_real_components_recover_the_uniform_limits_and_estimates_through_the_second_derivative
      (E := E4) (ι := Fin 3 × Fin 4) A hA.le
  refine ⟨M, hM, ?_⟩
  intro regular
  have lift (v : E4 → C)
      (hs : ∀ t, scalar (y v t)) :
      regular (v) := by
    exact ((recover U hU q).1 v).2.1 hs
  have seqReg : ∀ n, regular (w n) := by
    intro n
    exact lift (w n) (fun t => (h t).1 n)
  have limReg : regular (z) :=
    lift z (fun t => (h t).2.1)
  refine ⟨seqReg, limReg, ?_⟩
  have seqDiff : ∀ n, ∀ x ∈ U, DifferentiableAt ℝ (w n) x := by
    intro n x hx
    exact ((seqReg n).1 x hx).1.differentiableAt
  have limDiff : ∀ x ∈ U, DifferentiableAt ℝ (z) x := by
    intro x hx
    exact (limReg.1 x hx).1.differentiableAt
  have conv := ((recover U hU q).2 w z).2.1 seqDiff limDiff
  exact conv.mpr (fun t => (h t).2.2)

private theorem bounded_derivatives
    (U : Set E4) (hU : IsOpen U) (q : ℝ)
    (w : ℕ → E4 → C) (z : E4 → C)
    (L : ℝ)
    (A : ℝ) (hA : 0 < A) :
    let y := fun (v : E4 → C) (t : Fin 3 × Fin 4) (x : E4) => (v x).ofLp t
    let inc := fun b : E4 → E4 →L[ℝ] ℝ =>
      ∀ x ∈ U, ∀ y ∈ U, ‖b x - b y‖ ≤ A * dist x y ^ q
    (∀ n, ∀ x ∈ U, HasFDerivAt (w n) (fderiv ℝ (w n) x) x ∧ ‖fderiv ℝ (w n) x‖ ≤ L) →
    (∀ x ∈ U, HasFDerivAt (z) (fderiv ℝ (z) x) x ∧ ‖fderiv ℝ (z) x‖ ≤ L) →
    (∀ t, (∀ n, inc (fderiv ℝ (y (w n) t))) ∧ inc (fderiv ℝ (y z t))) →
    ∃ M : ℝ, 0 < M ∧
      let bound := fun b : E4 → E4 →L[ℝ] C =>
        (∀ x ∈ U, ‖b x‖ ≤ M) ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖b x - b y‖ ≤ M * dist x y ^ q
      (∀ n, bound (fderiv ℝ (w n))) ∧ bound (fderiv ℝ z) := by
  intro y inc hw hz hinc
  have hLA : 0 ≤ max L A := hA.le.trans (le_max_right _ _)
  obtain ⟨M, hM, recover⟩ :=
    the_real_components_recover_the_uniform_limits_and_estimates_through_the_second_derivative
      (E := E4) (ι := Fin 3 × Fin 4) (max L A) hLA
  refine ⟨M, hM, ?_⟩
  intro bound
  have lift (v : E4 → C)
      (hv : ∀ x ∈ U, HasFDerivAt (v) (fderiv ℝ (v) x) x ∧ ‖fderiv ℝ (v) x‖ ≤ L)
      (hi : ∀ t, inc (fderiv ℝ (y v t))) :
      bound (fderiv ℝ v) := by
    have reg := (recover U hU q).1 v
    have scalar (t : Fin 3 × Fin 4) :
        (∀ x ∈ U, HasFDerivAt (y v t) (fderiv ℝ (y v t) x) x ∧
          ‖fderiv ℝ (y v t) x‖ ≤ max L A) ∧
        ∀ x ∈ U, ∀ b ∈ U,
          ‖fderiv ℝ (y v t) x - fderiv ℝ (y v t) b‖ ≤ max L A * dist x b ^ q := by
      constructor
      · intro x hx
        let P : C →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 × Fin 4 => ℝ) t
        have chain : HasFDerivAt (y v t) (P.comp (fderiv ℝ v x)) x :=
          P.hasFDerivAt.comp x (hv x hx).1
        refine ⟨chain.differentiableAt.hasFDerivAt, ?_⟩
        rw [chain.fderiv]
        apply ContinuousLinearMap.opNorm_le_bound _ hLA
        intro r
        exact (PiLp.norm_apply_le (fderiv ℝ v x r) t).trans
          (((fderiv ℝ v x).le_opNorm r).trans
            (mul_le_mul_of_nonneg_right ((hv x hx).2.trans (le_max_left _ _)) (norm_nonneg r)))
      · intro x hx b hb
        exact (hi t x hx b hb).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
    have improved := reg.2.1 scalar
    exact ⟨fun x hx => (improved.1 x hx).2, improved.2⟩
  exact ⟨fun n => lift (w n) (hw n) (fun t => (hinc t).1 n),
    lift z hz (fun t => (hinc t).2)⟩

private theorem regular_derivatives
    (U : Set E4) (hU : IsOpen U) (q : ℝ)
    (w : ℕ → E4 → C) (z : E4 → C)
    (A : ℝ) (hA : 0 < A) :
    let y := fun (v : E4 → C) (t : Fin 3 × Fin 4) (x : E4) => (v x).ofLp t
    let scalar := fun b : E4 → E4 →L[ℝ] ℝ =>
      (∀ x ∈ U, HasFDerivAt b (fderiv ℝ b x) x ∧ ‖fderiv ℝ b x‖ ≤ A) ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ A * dist x y ^ q
    (∀ n, ∀ x ∈ U, DifferentiableAt ℝ (w n) x) →
    (∀ x ∈ U, DifferentiableAt ℝ (z) x) →
    (∀ t, (∀ n, scalar (fderiv ℝ (y (w n) t))) ∧ scalar (fderiv ℝ (y z t)) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (fderiv ℝ (y (w n) t)))
        (fderiv ℝ (fderiv ℝ (y z t))) atTop U) →
    ∃ M : ℝ, 0 < M ∧
      let regular := fun b : E4 → E4 →L[ℝ] C =>
        (∀ x ∈ U, HasFDerivAt b (fderiv ℝ b x) x ∧ ‖fderiv ℝ b x‖ ≤ M) ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ M * dist x y ^ q
      (∀ n, regular (fderiv ℝ (w n))) ∧ regular (fderiv ℝ z) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (fderiv ℝ (w n)))
        (fderiv ℝ (fderiv ℝ z)) atTop U := by
  intro y scalar hw hz h
  obtain ⟨M, hM, recover⟩ :=
    the_real_components_recover_the_uniform_limits_and_estimates_through_the_second_derivative
      (E := E4) (ι := Fin 3 × Fin 4) A hA.le
  refine ⟨M, hM, ?_⟩
  intro regular
  have lift (v : E4 → C)
      (hv : ∀ x ∈ U, DifferentiableAt ℝ (v) x)
      (hs : ∀ t, scalar (fderiv ℝ (y v t))) :
      regular (fderiv ℝ v) := by
    exact ((recover U hU q).1 v).2.2 hv hs
  have seqReg : ∀ n, regular (fderiv ℝ (w n)) := by
    intro n
    exact lift (w n) (hw n) (fun t => (h t).1 n)
  have limReg : regular (fderiv ℝ z) :=
    lift z hz (fun t => (h t).2.1)
  refine ⟨seqReg, limReg, ?_⟩
  have seqDiff : ∀ n, ∀ x ∈ U, DifferentiableAt ℝ (fderiv ℝ (w n)) x := by
    intro n x hx
    exact ((seqReg n).1 x hx).1.differentiableAt
  have limDiff : ∀ x ∈ U, DifferentiableAt ℝ (fderiv ℝ z) x := by
    intro x hx
    exact (limReg.1 x hx).1.differentiableAt
  have conv := ((recover U hU q).2 w z).2.2
    (fun n => ⟨hw n, seqDiff n⟩) ⟨hz, limDiff⟩
  exact conv.mpr (fun t => (h t).2.2)

theorem one_metric_threshold_gives_both_holder_gains_and_both_derivative_limits_for_the_physical_vector_system :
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
      (∀ᵐ x ∂m, ∀ k, (∑ j, ∑ i, signedRaw (g x) 1 k j i * J n c j i x) = y (H n) (c,k) x)) →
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
    the_corrected_weak_equations_supply_both_scalar_gains_on_every_inner_ball_for_the_same_metric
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

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalVectorFieldImprovesOnEachBallWithItsTrueFirstAndSecondDerivativeLimits
