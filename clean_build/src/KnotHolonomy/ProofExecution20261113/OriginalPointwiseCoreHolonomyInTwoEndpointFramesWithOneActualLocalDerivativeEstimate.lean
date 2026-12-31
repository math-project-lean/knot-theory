import KnotHolonomy.ProofExecution20261113.OriginalPiecewiseUnitaryTransportForACoreApproximationInTheChosenMovingGauges
import KnotHolonomy.ProofExecution20261113.OriginalActualLimitOfFiniteUnitaryFramePathsHasTheUniformHolderAndFrechetEstimates
import KnotHolonomy.ProofExecution20261113.OriginalRectangularParameterDifferencesOfUnitaryTransportOnOneActualTimeSegment

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option maxRecDepth 30000
set_option maxHeartbeats 53000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.ProofExecution20261113
open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
set_option maxHeartbeats 155000000
set_option maxRecDepth 43000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 181000000
set_option maxRecDepth 59000
open OriginalPiecewiseUnitaryTransportForACoreApproximationInTheChosenMovingGauges OriginalActualLimitOfFiniteUnitaryFramePathsHasTheUniformHolderAndFrechetEstimates OriginalRectangularParameterDifferencesOfUnitaryTransportOnOneActualTimeSegment
set_option maxHeartbeats 248000000
set_option maxRecDepth 68000

namespace KnotHolonomy.ProofExecution20261113.OriginalPointwiseCoreHolonomyInTwoEndpointFramesWithOneActualLocalDerivativeEstimate

/-- Repeat the two original paths on the opposite side of a rectangle.
Only one increment survives. No spatial comparison of R is required. -/
private theorem endpoint_comparison :
    ∃ M : ℝ, 0 < M ∧
      ∀ (U V P Q R : ℝ → Matrix2) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      let I₀ := Icc (0 : ℝ) 1
      (U 0 = 1 ∧ ∀ r ∈ I₀, U r ∈ SU2 ∧
        HasDerivWithinAt U (-(P r * U r)) I₀ r) →
      (V 0 = 1 ∧ ∀ r ∈ I₀, V r ∈ SU2 ∧
        HasDerivWithinAt V (-(Q r * V r)) I₀ r) →
      (∀ r ∈ I₀, ‖P r - R r‖ ≤ a) →
      (∀ r ∈ I₀, ‖Q r - R r‖ ≤ b) →
      ‖U 1 - V 1‖ ≤ M * (a + b) := by
  obtain ⟨M, hM, propagate⟩ :=
    the_same_unitary_equations_propagate_both_first_increments_and_the_mixed_increment_with_the_initial_values
      1 zero_le_one
  refine ⟨M, hM, ?_⟩
  intro U V P Q R a b ha hb I₀ hU hV hP hQ
  have hr := add_nonneg ha hb
  have solU : (∀ r ∈ I₀, U r ∈ SU2) ∧
      ∀ r ∈ I₀, HasDerivWithinAt U (-(P r * U r)) I₀ r :=
    ⟨fun r h => (hU.2 r h).1, fun r h => (hU.2 r h).2⟩
  have solV : (∀ r ∈ I₀, V r ∈ SU2) ∧
      ∀ r ∈ I₀, HasDerivWithinAt V (-(Q r * V r)) I₀ r :=
    ⟨fun r h => (hV.2 r h).1, fun r h => (hV.2 r h).2⟩
  have gap : ∀ r ∈ I₀, ‖Q r - P r‖ ≤ a + b := by
    intro r h
    calc
      ‖Q r - P r‖ = ‖P r - Q r‖ := norm_sub_rev _ _
      _ ≤ ‖P r - R r‖ + ‖R r - Q r‖ := by
        simpa only [dist_eq_norm] using dist_triangle (P r) (R r) (Q r)
      _ = ‖P r - R r‖ + ‖Q r - R r‖ := by rw [norm_sub_rev (R r)]
      _ ≤ a + b := add_le_add (hP r h) (hQ r h)
  have estimate := propagate (a + b) 0 0 hr le_rfl (by simp)
    U V U V P Q P Q solU solV solU solV
  have hi : (1 : ℝ) ∈ I₀ := ⟨zero_le_one, le_rfl⟩
  rw [norm_sub_rev]
  exact (estimate
    (by simp [hU.1, hV.1, hr])
    (by
      intro r h
      simp [gap r h])
    1 hi).1

/-- A single tail controls both indices, with no summability
assumption on the coefficient errors. -/
private theorem endpoint_cauchy
    (u : ℕ → Matrix2) (δ : ℕ → ℝ) (M : ℝ)
    (vanish : Tendsto δ atTop (𝓝 0))
    (bound : ∀ n m, ‖u n - u m‖ ≤ M * (δ n + δ m)) :
    CauchySeq u := by
  have small : Tendsto (fun n => M * δ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using vanish.const_mul M
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have tail : ∀ᶠ n in atTop, M * δ n < ε / 2 :=
    small.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨N, hN⟩ := eventually_atTop.1 tail
  refine ⟨N, ?_⟩
  intro n hn m hm
  calc
    dist (u n) (u m) = ‖u n - u m‖ := dist_eq_norm _ _
    _ ≤ M * (δ n + δ m) := bound n m
    _ = M * δ n + M * δ m := mul_add _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hN n hn) (hN m hm)
    _ = ε := add_halves ε

/-- The endpoint frames are fixed for each x. In particular, continuity
of the frames in x is unnecessary for this passage to the limit. -/
private theorem framed_limit
    (u : ℕ → Matrix2) (D B : Matrix2) (hu : CauchySeq u) :
    ∃ z : Matrix2, Tendsto (fun n => D * u n * star B) atTop (𝓝 z) := by
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hu
  have left : Continuous (fun X : Matrix2 => D * X) := by
    simpa only [matrixLeftMultiplication_apply] using
      (show Continuous (fun X => matrixLeftMultiplication D X) from
        (matrixLeftMultiplication D).continuous)
  have both : Continuous (fun X : Matrix2 => D * X * star B) := by
    have hc : Continuous (fun X : Matrix2 =>
        matrixLeftMultiplication (D * X) (star B)) :=
      (matrixLeftMultiplication.continuous.comp left).clm_apply continuous_const
    simpa only [matrixLeftMultiplication_apply] using hc
  exact ⟨D * l * star B, (both.tendsto l).comp hl⟩

/-- Choose the actual corrected limit on K and extend by zero elsewhere.
The subsequent derivative theorem uses the buffer around J. -/
private theorem choose_limit
    {E : Type} (K : Set E) (B D : E → SU2)
    (R : E → ℝ → Matrix2) (δ : ℕ → ℝ)
    (P U : ℕ → E → ℝ → Matrix2)
    (hδ : ∀ n, 0 ≤ δ n) (vanish : Tendsto δ atTop (𝓝 0))
    (hU : ∀ n, ∀ x ∈ K, U n x 0 = 1 ∧ ∀ r ∈ Icc (0 : ℝ) 1,
      U n x r ∈ SU2 ∧
      HasDerivWithinAt (U n x) (-(P n x r * U n x r)) (Icc (0 : ℝ) 1) r)
    (hP : ∀ n, ∀ x ∈ K, ∀ r ∈ Icc (0 : ℝ) 1, ‖P n x r - R x r‖ ≤ δ n) :
    ∃ f : E → Matrix2, ∀ x ∈ K,
      Tendsto (fun n => (D x : Matrix2) * U n x 1 * star (B x : Matrix2))
        atTop (𝓝 (f x)) := by
  classical
  obtain ⟨M, _, compare⟩ := endpoint_comparison
  have point : ∀ x : K, ∃ z : Matrix2,
      Tendsto (fun n => (D x : Matrix2) * U n x 1 * star (B x : Matrix2))
        atTop (𝓝 z) := by
    intro x
    let u := fun n => U n x 1
    have bound : ∀ n m, ‖u n - u m‖ ≤ M * (δ n + δ m) := by
      intro n m
      exact compare (U n x) (U m x) (P n x) (P m x) (R x)
        (δ n) (δ m) (hδ n) (hδ m) (hU n x x.property) (hU m x x.property)
        (hP n x x.property) (hP m x x.property)
    exact framed_limit u (D x : Matrix2) (B x : Matrix2)
      (endpoint_cauchy u δ M vanish bound)
  choose z hz using point
  refine ⟨fun x => if h : x ∈ K then z ⟨x, h⟩ else 0, ?_⟩
  intro x hx
  simpa only [dite_eq_left hx] using hz ⟨x, hx⟩

theorem each_corrected_core_path_has_a_limit_with_the_true_holder_and_derivative_estimates_on_every_buffer :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (N : ℕ) (L : ℝ), 0 ≤ L →
    ∀ p d : ℝ, 0 < p → 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ (K J : Set E) (nextStep : Prop),
    (∀ x ∈ J, ∀ h : E, ‖h‖ ≤ 2*d → x + h ∈ K) →
    ∀ t : ℕ → ℝ,
    let I₀ := Icc (0 : ℝ) 1
    let speed := fun j => t (j+1) - t j
    let s := fun (j : ℕ) (r : ℝ) => t j + r * speed j
    t 0 = 0 → t (N+1) = 1 →
    (∀ j ≤ N, 0 ≤ speed j ∧ speed j ≤ 1 ∧ s j 0 = t j ∧ s j 1 = t (j+1) ∧
      MapsTo (s j) I₀ I₀ ∧ (∀ r, HasDerivAt (s j) (speed j) r)) →
    ∀ (B D : E → SU2) (F : ℕ → E → ℝ → SU2)
      (R : E → ℝ → Matrix2) (A : ℕ → E → ℝ → Matrix2),
    let g := fun j x r => (F j x r : Matrix2)
    let Q := fun x => g 0 x 0 * star (B x : Matrix2)
    let G := fun j x => (if j < N then g (j+1) x 0 else (D x : Matrix2)) * star (g j x 1)
    (∀ j ≤ N, ∀ x ∈ K, ∀ r ∈ I₀, HasDerivWithinAt (g j x)
      (g j x r * (speed j • R x (s j r)) - A j x r * g j x r) I₀ r) →
    ∀ (δ : ℕ → ℝ) (P U : ℕ → E → ℝ → Matrix2),
    (∀ n, 0 ≤ δ n) → Tendsto δ atTop (𝓝 0) →
    (∀ n, ∀ x ∈ K, U n x 0 = 1 ∧ ∀ r ∈ I₀, U n x r ∈ SU2 ∧
      HasDerivWithinAt (U n x) (-(P n x r * U n x r)) I₀ r) →
    (∀ n, ∀ x ∈ K, ∀ r ∈ I₀, ‖P n x r - R x r‖ ≤ δ n) →
    let Y := fun n x => (D x : Matrix2) * U n x 1 * star (B x : Matrix2)
    let input := fun (ε : ℝ) (f : E → Matrix2) =>
        (∀ x ∈ K, ∀ h : E, x + h ∈ K →
          ‖f (x + h) - f x‖ ≤ L * (‖h‖ ^ p + ε)) ∧
        (nextStep →
          (∀ x ∈ K, ∀ h : E, x + h ∈ K →
            ‖f (x + h) - f x‖ ≤ L * (‖h‖ + ε)) ∧
          ∀ x ∈ K, ∀ h k : E, x + h ∈ K → x + k ∈ K → (x + k) + h ∈ K →
            ‖(f ((x + k) + h) - f (x + k)) - (f (x + h) - f x)‖ ≤
              L * (‖h‖ * ‖k‖ ^ p + ε))
    (∀ ε : ℝ, 0 ≤ ε → input ε Q ∧ (∀ j ≤ N, input ε (G j)) ∧
      ∀ j ≤ N, ∀ r ∈ I₀, ∀ W : E → Matrix2,
        (∀ x ∈ K, ‖W x - A j x r‖ ≤ ε) → input ε W) →
    ∃ f : E → Matrix2,
      (∀ x ∈ K, Tendsto (fun n => Y n x) atTop (𝓝 (f x))) ∧
          (∀ x ∈ K, ‖f x‖ ≤ 1) ∧
          (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * dist x y ^ p) ∧
          (nextStep →
            (∀ x ∈ J, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ C ∧
              ∀ h : E, ‖h‖ ≤ d →
                ‖f (x+h) - f x - (fderiv ℝ f x) h‖ ≤ C * ‖h‖ ^ (1+p)) ∧
            ∀ x ∈ J, ∀ y ∈ J, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * dist x y ^ p) := by
  intro E _ _ N L hL p d hp hd
  obtain ⟨C, hC, limitEstimate⟩ :=
    the_pointwise_limit_of_the_actual_packets_has_the_same_holder_control_and_the_true_derivative_at_the_next_step
      (E := E) N L hL p d hp hd
  obtain ⟨c, hc, transport⟩ :=
    the_true_rescaled_transport_has_the_actual_jumps_and_one_error_bound_for_every_corrected_coefficient
      (E := E) N
  refine ⟨C, hC, ?_⟩
  intro K J nextStep buffer t I₀ speed s hstart hend ht B D F R A g Q G dg
    δ P U hδ vanish hU hP Y input inputs
  obtain ⟨f, conv⟩ := choose_limit K B D R δ P U hδ vanish hU hP
  refine ⟨f, conv, ?_⟩
  let ε := fun n => c * δ n
  have hε : ∀ n, 0 ≤ ε n := fun n => mul_nonneg hc.le (hδ n)
  have small : Tendsto ε atTop (𝓝 0) := by
    simpa only [mul_zero] using vanish.const_mul c
  refine limitEstimate K J nextStep buffer ε Y f hε small ?_ conv
  intro n
  let V := fun j x r => g j x r * U n x (s j r) * star (B x : Matrix2)
  let H := fun j x r => A j x r +
    g j x r * (speed j • (P n x (s j r) - R x (s j r))) * star (g j x r)
  have actual := transport K t hstart hend ht B D F R A dg
    (δ n) (hδ n) (P n) (U n) (hU n) (hP n)
  obtain ⟨qInput, gInput, aInput⟩ := inputs (ε n) (hε n)
  refine ⟨Q, G, V, H, qInput, gInput, ?_, actual.2⟩
  intro j hj r hr
  apply aInput j hj r hr (fun x => H j x r)
  intro x hx
  exact actual.1 j hj x hx r hr

end KnotHolonomy.ProofExecution20261113.OriginalPointwiseCoreHolonomyInTwoEndpointFramesWithOneActualLocalDerivativeEstimate
