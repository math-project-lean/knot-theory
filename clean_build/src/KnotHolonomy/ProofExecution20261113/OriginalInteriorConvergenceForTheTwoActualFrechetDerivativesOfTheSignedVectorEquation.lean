import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalVectorFieldImprovesOnEachBallWithItsTrueFirstAndSecondDerivativeLimits
import KnotHolonomy.ProofExecution20261113.OriginalLocalUniformHolderBoundsAndActualUniformLimitsExtendOverEveryCompactPartOfAnOpenWindow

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

def KnotHolonomy.ProofExecution20261113.OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation.SameInteriorHolderBounds
    {F : Type} [NormedAddCommGroup F] (Ω : Set E4) (p : ℝ) (w : ℕ → E4 → F) : Prop :=
  ∀ K : Set E4, IsCompact K → K ⊆ Ω →
  let good := fun (L : ℝ) (b : E4 → F) =>
    (∀ x ∈ K, ‖b x‖ ≤ L) ∧
    ∀ x ∈ K, ∀ y ∈ K, ‖b x - b y‖ ≤ L * dist x y ^ p
  ∀ᶠ L : ℝ in atTop, ∀ n, good L (w n)

def KnotHolonomy.ProofExecution20261113.OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation.SameInteriorHolderLimit
    {F : Type} [NormedAddCommGroup F] (Ω : Set E4) (p : ℝ) (w : ℕ → E4 → F) (z : E4 → F) : Prop :=
  ∀ K : Set E4, IsCompact K → K ⊆ Ω →
  let good := fun (L : ℝ) (b : E4 → F) =>
    (∀ x ∈ K, ‖b x‖ ≤ L) ∧
    ∀ x ∈ K, ∀ y ∈ K, ‖b x - b y‖ ≤ L * dist x y ^ p
  TendstoUniformlyOn w z atTop K ∧
  ∀ᶠ L : ℝ in atTop, (∀ n, good L (w n)) ∧ good L z

namespace KnotHolonomy.ProofExecution20261113.OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation

private theorem small_closed_window
    (Ω : Set E4) (hΩ : IsOpen Ω) (a : E4) (ha : a ∈ Ω) :
    ∃ d : ℝ, 0 < d ∧ 5*d ≤ 1 ∧ Metric.closedBall a (5*(5*d)) ⊆ Ω := by
  obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds ha)
  let d := min (1/5 : ℝ) (r/25)
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have h₁ : d ≤ 1/5 := min_le_left _ _
  have h₂ : d ≤ r/25 := min_le_right _ _
  have hsmall : 5*d ≤ 1 := by linarith only [h₁]
  have hrad : 5*(5*d) ≤ r := by linarith only [h₂]
  exact ⟨d, hd, hsmall, (Metric.closedBall_subset_closedBall hrad).trans hrΩ⟩

private theorem extend_common_estimates
    {F : Type} [NormedAddCommGroup F]
    (Ω : Set E4) (q : ℝ) (hq : 0 < q) (w : ℕ → E4 → F) (z : E4 → F)
    (hc : ∀ K : Set E4, IsCompact K → K ⊆ Ω → TendstoUniformlyOn w z atTop K) :
    let good := fun (U : Set E4) (L : ℝ) (b : E4 → F) =>
      (∀ x ∈ U, ‖b x‖ ≤ L) ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖b x - b y‖ ≤ L * dist x y ^ q
    (∀ a ∈ Ω, ∃ d A : ℝ, 0 < d ∧ 0 < A ∧
      (∀ n, good (Metric.ball a d) A (w n)) ∧ good (Metric.ball a d) A z) →
    SameInteriorHolderLimit Ω q w z := by
  intro good hloc K hK hsub g
  refine ⟨hc K hK hsub, ?_⟩
  have cover :=
    local_common_bounds_and_uniform_limits_pass_to_compact_sets_at_every_lower_positive_exponent
      K hK w z
  obtain ⟨A, _, allExponents⟩ := cover.1 q hq (fun a ha => hloc a (hsub ha))
  have fixed : (∀ n, good K A (w n)) ∧ good K A z :=
    allExponents q hq le_rfl
  filter_upwards [eventually_ge_atTop A] with L hL
  have enlarge (b : E4 → F) (hb : good K A b) : g L b := by
    constructor
    · intro x hx
      exact (hb.1 x hx).trans hL
    · intro x hx y hy
      exact (hb.2 x hx y hy).trans
        (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg dist_nonneg _))
  exact ⟨fun n => enlarge (w n) (fixed.1 n), enlarge z fixed.2⟩

private theorem extend_regular_limits
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Set E4) (q : ℝ) (hq : 0 < q) (w : ℕ → E4 → F) (z : E4 → F) :
    let regular := fun (U : Set E4) (A : ℝ) (b : E4 → F) =>
      (∀ x ∈ U, HasFDerivAt b (fderiv ℝ b x) x ∧ ‖fderiv ℝ b x‖ ≤ A) ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ A * dist x y ^ q
    let D := fun n => fderiv ℝ (w n)
    let R := fderiv ℝ z
    (∀ a ∈ Ω, ∃ d A : ℝ, 0 < d ∧ 0 < A ∧
      (∀ n, regular (Metric.ball a d) A (w n)) ∧ regular (Metric.ball a d) A z ∧
      TendstoUniformlyOn D R atTop (Metric.ball a d)) →
    ((∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (w n) x) ∧
      (∀ x ∈ Ω, DifferentiableAt ℝ z x)) ∧
    SameInteriorHolderLimit Ω q D R := by
  intro regular D R hloc
  have atCenter (a : E4) (ha : a ∈ Ω) :
      (∀ n, DifferentiableAt ℝ (w n) a) ∧ DifferentiableAt ℝ z a := by
    obtain ⟨d, A, hd, _, hw, hz, _⟩ := hloc a ha
    have inside : a ∈ Metric.ball a d := Metric.mem_ball_self hd
    exact ⟨fun n => ((hw n).1 a inside).1.differentiableAt,
      (hz.1 a inside).1.differentiableAt⟩
  refine ⟨⟨fun n x hx => (atCenter x hx).1 n, fun x hx => (atCenter x hx).2⟩, ?_⟩
  have hc (K : Set E4) (hK : IsCompact K) (hsub : K ⊆ Ω) :
      TendstoUniformlyOn D R atTop K := by
    have cover :=
      local_common_bounds_and_uniform_limits_pass_to_compact_sets_at_every_lower_positive_exponent
        K hK D R
    apply cover.2
    intro a ha
    obtain ⟨d, A, hd, _, _, _, hconv⟩ := hloc a (hsub ha)
    exact ⟨d, hd, hconv⟩
  refine extend_common_estimates Ω q hq D R hc ?_
  intro a ha
  obtain ⟨d, A, hd, hA, hw, hz, _⟩ := hloc a ha
  refine ⟨d, A, hd, hA, ?_, ?_⟩
  · intro n
    exact ⟨fun x hx => ((hw n).1 x hx).2, (hw n).2⟩
  · exact ⟨fun x hx => (hz.1 x hx).2, hz.2⟩

private theorem improve_on_compacts
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Set E4) (p : ℝ) (hp : 0 < p) (w : ℕ → E4 → F) (z : E4 → F)
    (hlim : SameInteriorHolderLimit Ω p w z) :
    (∀ a ∈ Ω, ∃ d : ℝ, 0 < d ∧
      let U := Metric.ball a d
      (p + 1/3 < 1 →
        ∃ A : ℝ, 0 < A ∧
          let bound := fun b : E4 → F =>
            (∀ x ∈ U, ‖b x‖ ≤ A) ∧
            ∀ x ∈ U, ∀ y ∈ U, ‖b x - b y‖ ≤ A * dist x y ^ (p + 1/3)
          (∀ n, bound (w n)) ∧ bound z) ∧
      (1 < p + 1/3 →
        ∃ A : ℝ, 0 < A ∧
          let regular := fun b : E4 → F =>
            (∀ x ∈ U, HasFDerivAt b (fderiv ℝ b x) x ∧ ‖fderiv ℝ b x‖ ≤ A) ∧
            ∀ x ∈ U, ∀ y ∈ U,
              ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ A * dist x y ^ (p + 1/3 - 1)
          (∀ n, regular (w n)) ∧ regular z ∧
          TendstoUniformlyOn (fun n => fderiv ℝ (w n)) (fderiv ℝ z) atTop U)) →
    (p + 1/3 < 1 → SameInteriorHolderLimit Ω (p + 1/3) w z) ∧
    (1 < p + 1/3 →
      ((∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (w n) x) ∧
        (∀ x ∈ Ω, DifferentiableAt ℝ z x)) ∧
      SameInteriorHolderLimit Ω (p + 1/3 - 1)
        (fun n => fderiv ℝ (w n)) (fderiv ℝ z)) := by
  intro hloc
  constructor
  · intro low
    have hq : 0 < p + 1/3 := by positivity
    refine extend_common_estimates Ω (p + 1/3) hq w z
      (fun K hK hsub => (hlim K hK hsub).1) ?_
    intro a ha
    obtain ⟨d, hd, hgain⟩ := hloc a ha
    obtain ⟨A, hA, hgood⟩ := hgain.1 low
    exact ⟨d, A, hd, hA, hgood⟩
  · intro high
    refine extend_regular_limits Ω (p + 1/3 - 1) (sub_pos.mpr high) w z ?_
    intro a ha
    obtain ⟨d, hd, hgain⟩ := hloc a ha
    obtain ⟨A, hA, hreg⟩ := hgain.2 high
    exact ⟨d, A, hd, hA, hreg⟩

theorem one_inverse_metric_threshold_improves_both_derivatives_of_the_actual_fields_on_every_compact_interior_set :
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
      (∀ᵐ x ∂m, ∀ k, (∑ j, ∑ i, signedRaw (g x) 1 k j i * J n c j i x) = y (H n) (c,k) x))) →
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
  obtain ⟨θ, hθ, interior⟩ :=
    one_metric_threshold_gives_both_holder_gains_and_both_derivative_limits_for_the_physical_vector_system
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

end KnotHolonomy.ProofExecution20261113.OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation
