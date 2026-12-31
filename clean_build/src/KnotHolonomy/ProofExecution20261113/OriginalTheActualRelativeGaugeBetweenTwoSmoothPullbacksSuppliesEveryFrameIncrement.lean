import KnotHolonomy.ProofExecution20261113.OriginalTwoUnitaryGaugesOfTheSameConnectionHaveAUniformDifferentiatedTransitionInTheCommonFrame
import KnotHolonomy.ProofExecution20261113.OriginalSmoothPathAndFrameEvaluationPreservesTheSameHolderAndDifferentiatedBoundsOnCompactParameters
import KnotHolonomy.ProofExecution20261113.OriginalTheLiftedPathCoefficientHasTheMixedRectangularEstimateEvenForTheActualApproximants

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
open OriginalTwoUnitaryGaugesOfTheSameConnectionHaveAUniformDifferentiatedTransitionInTheCommonFrame OriginalSmoothPathAndFrameEvaluationPreservesTheSameHolderAndDifferentiatedBoundsOnCompactParameters OriginalTheLiftedPathCoefficientHasTheMixedRectangularEstimateEvenForTheActualApproximants
set_option maxHeartbeats 179000000
set_option maxRecDepth 52000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualRelativeGaugeBetweenTwoSmoothPullbacksSuppliesEveryFrameIncrement

/-- The output of a smooth lift is an operator. Apply the estimate for
its norm and its differences to the same direction at both endpoints. -/
private theorem directional_lift
    {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {Ω K : Set E} (ho : IsOpen Ω) (hk : IsCompact K) (hc : Convex ℝ K) (hs : K ⊆ Ω)
    (q : E → F) (P : E × H → E →L[ℝ] Matrix2)
    (hq : ContDiffOn ℝ ∞ q Ω) (hP : ContDiffOn ℝ ∞ P (Ω ×ˢ Set.univ))
    {p L : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hl : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧
    ∀ a : F → H, (∀ x ∈ q '' K, ‖a x‖ ≤ L) →
      (∀ x ∈ q '' K, ∀ y ∈ q '' K, ‖a x - a y‖ ≤ L * dist x y ^ p) →
      let A := fun x => P (x, a (q x))
      (∀ x ∈ K, ∀ w, ‖A x w‖ ≤ C * ‖w‖) ∧
      ∀ x ∈ K, ∀ y ∈ K, ∀ w, ‖A x w - A y w‖ ≤ C * dist x y ^ p * ‖w‖ := by
  obtain ⟨C, hC, read⟩ :=
    the_same_compact_graph_read_after_an_arbitrary_smooth_parameter_map_preserves_both_estimates
      Ω K ho hk hc hs q P hq hP p L hp hp1 hl
  refine ⟨C, hC, ?_⟩
  intro a ha hinc A
  obtain ⟨size, changeA, _⟩ := read a ha hinc
  constructor
  · intro x hx w
    exact ((A x).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (size x hx) (norm_nonneg w))
  · intro x hx y hy w
    change ‖(A x - A y) w‖ ≤ _
    exact ((A x - A y).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (changeA x hx y hy) (norm_nonneg w))

/-- Combine the two unrelated lift constants before fixing the gauges.
The original connection is still arbitrary at this stage. -/
private theorem jump_control
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hc : Convex ℝ K)
    {p S T : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hS : 0 < S) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
    ∀ A B : E → E →L[ℝ] Matrix2,
      (∀ x ∈ K, ∀ w, ‖A x w‖ ≤ S * ‖w‖) →
      (∀ x ∈ K, ∀ y ∈ K, ∀ w, ‖A x w - A y w‖ ≤ S * dist x y ^ p * ‖w‖) →
      (∀ x ∈ K, ∀ w, ‖B x w‖ ≤ T * ‖w‖) →
      (∀ x ∈ K, ∀ y ∈ K, ∀ w, ‖B x w - B y w‖ ≤ T * dist x y ^ p * ‖w‖) →
    ∀ (U V : E → SU2) (R : E → E → Matrix2),
      let u := fun x => (U x : Matrix2)
      let v := fun x => (V x : Matrix2)
      let G := fun x => v x * star (u x)
      (∀ x ∈ K, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ v x ∧
        ∀ w : E, fderiv ℝ u x w = u x * R x w - A x w * u x ∧
          fderiv ℝ v x w = v x * R x w - B x w * v x) →
      (∀ x ∈ K, ‖G x‖ ≤ C) ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ C * dist x y ^ p) ∧
      (∀ x ∈ K, HasFDerivAt G (fderiv ℝ G x) x ∧ ‖fderiv ℝ G x‖ ≤ C) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ C * dist x y ^ p := by
  let D := S + T
  have hD : 0 ≤ D := add_nonneg hS.le hT.le
  have hs : S ≤ D := le_add_of_nonneg_right hT.le
  have ht : T ≤ D := le_add_of_nonneg_left hS.le
  obtain ⟨J, hJ, jump⟩ :=
    the_actual_relative_frame_has_one_holder_derivative_bound_independent_of_the_original_connection
      (E := E) p D hp hp1 hD
  have hj : J ≤ max J 1 := le_max_left _ _
  refine ⟨max J 1, hJ.trans_le hj, ?_⟩
  intro A B hA hiA hB hiB U V R u v G heq
  have size : ∀ x ∈ K, ∀ w, ‖A x w‖ ≤ D * ‖w‖ ∧ ‖B x w‖ ≤ D * ‖w‖ := by
    intro x hx w
    exact ⟨(hA x hx w).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg w)),
      (hB x hx w).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg w))⟩
  have inc : ∀ x ∈ K, ∀ y ∈ K, ∀ w,
      ‖A x w - A y w‖ ≤ D * dist x y ^ p * ‖w‖ ∧
      ‖B x w - B y w‖ ≤ D * dist x y ^ p * ‖w‖ := by
    intro x hx y hy w
    have hd : 0 ≤ dist x y ^ p := Real.rpow_nonneg dist_nonneg p
    refine ⟨(hiA x hx y hy w).trans ?_, (hiB x hx y hy w).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hd) (norm_nonneg w)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hd) (norm_nonneg w)
  obtain ⟨point, pair⟩ :=
    jump K hc U V R (fun x w => A x w) (fun x w => B x w) heq size inc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (point x hx).2.1.trans (le_max_right _ _)
  · intro x hx y hy
    exact (pair x hx y hy).2.1.trans
      (mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg dist_nonneg p))
  · intro x hx
    exact ⟨(point x hx).2.2.1, (point x hx).2.2.2.1.trans hj⟩
  · intro x hx y hy
    exact (pair x hx y hy).2.2.trans
      (mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg dist_nonneg p))

/-- With the identity as parameter and the second projection as read,
the approximants are measured against the given matrix function itself. -/
private theorem approximation_control
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω K : Set E} (ho : IsOpen Ω) (hk : IsCompact K) (hc : Convex ℝ K) (hs : K ⊆ Ω)
    {p C : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hC : 0 < C) :
    ∃ M : ℝ, C ≤ M ∧
    ∀ G : E → Matrix2,
      (∀ x ∈ K, ‖G x‖ ≤ C) →
      (∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ C * dist x y ^ p) →
      (∀ x ∈ K, HasFDerivAt G (fderiv ℝ G x) x ∧ ‖fderiv ℝ G x‖ ≤ C) →
      (∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ C * dist x y ^ p) →
      ∀ ε : ℝ, 0 ≤ ε → ∀ W : E → Matrix2, (∀ x ∈ K, ‖W x - G x‖ ≤ ε) →
        (∀ x ∈ K, ∀ h : E, x + h ∈ K →
          ‖W (x + h) - W x‖ ≤ M * (‖h‖ ^ p + ε)) ∧
        (∀ x ∈ K, ∀ h : E, x + h ∈ K →
          ‖W (x + h) - W x‖ ≤ M * (‖h‖ + ε)) ∧
        ∀ x ∈ K, ∀ h k : E, x + h ∈ K → x + k ∈ K → (x + k) + h ∈ K →
          ‖(W ((x + k) + h) - W (x + k)) - (W (x + h) - W x)‖ ≤
            M * (‖h‖ * ‖k‖ ^ p + ε) := by
  have hid : ContDiffOn ℝ ∞ (id : E → E) Ω := contDiff_id.contDiffOn
  have hread : ContDiffOn ℝ ∞ (Prod.snd : E × Matrix2 → Matrix2)
      (Ω ×ˢ Set.univ) := contDiff_snd.contDiffOn
  obtain ⟨N, _, approx⟩ :=
    uniformly_close_approximations_of_a_smooth_graph_read_have_both_the_first_and_the_rectangular_estimate
      Ω K ho hk hc hs id Prod.snd hid hread p C hp hp1 hC.le
  have hn : N ≤ max C N := le_max_right _ _
  refine ⟨max C N, le_max_left _ _, ?_⟩
  intro G val inc der dinc ε he W hw
  have im : id '' K = K := Set.image_id K
  have vi : ∀ x ∈ id '' K, ‖G x‖ ≤ C := by
    rw [im]
    exact val
  have ii : ∀ x ∈ id '' K, ∀ y ∈ id '' K,
      ‖G x - G y‖ ≤ C * dist x y ^ p := by
    rw [im]
    exact inc
  have di : ∀ x ∈ id '' K, HasFDerivAt G (fderiv ℝ G x) x ∧
      ‖fderiv ℝ G x‖ ≤ C := by
    rw [im]
    exact der
  have ci : ∀ x ∈ id '' K, ∀ y ∈ id '' K,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ C * dist x y ^ p := by
    rw [im]
    exact dinc
  obtain ⟨first, higher⟩ := approx G vi ii ε he W hw
  obtain ⟨linear, mixed⟩ := higher di ci
  refine ⟨?_, ?_, ?_⟩
  · intro x hx h hh
    have hpow : 0 ≤ ‖h‖ ^ p := Real.rpow_nonneg (norm_nonneg h) p
    exact (first x hx h hh).trans
      (mul_le_mul_of_nonneg_right hn (add_nonneg hpow he))
  · intro x hx h hh
    exact (linear x hx h hh).trans
      (mul_le_mul_of_nonneg_right hn (add_nonneg (norm_nonneg h) he))
  · intro x hx h k hh hkk hkh
    have hpow : 0 ≤ ‖k‖ ^ p := Real.rpow_nonneg (norm_nonneg k) p
    have hprod : 0 ≤ ‖h‖ * ‖k‖ ^ p := mul_nonneg (norm_nonneg h) hpow
    exact (mixed x hx h k hh hkk hkh).trans
      (mul_le_mul_of_nonneg_right hn (add_nonneg hprod he))

theorem the_frame_jump_at_a_shared_endpoint_has_the_three_spatial_bounds_for_every_approximation :
  ∀ {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H],
    ∀ (Ω K : Set E), IsOpen Ω → IsCompact K → Convex ℝ K → K ⊆ Ω →
    ∀ (q r : E → F) (P T : E × H → E →L[ℝ] Matrix2),
      ContDiffOn ℝ ∞ q Ω → ContDiffOn ℝ ∞ r Ω →
      ContDiffOn ℝ ∞ P (Ω ×ˢ Set.univ) → ContDiffOn ℝ ∞ T (Ω ×ˢ Set.univ) →
    ∀ p L : ℝ, 0 < p → p ≤ 1 → 0 ≤ L →
      let controlled := fun (Z : Set F) (f : F → H) =>
        (∀ x ∈ Z, ‖f x‖ ≤ L) ∧
        ∀ x ∈ Z, ∀ y ∈ Z, ‖f x - f y‖ ≤ L * dist x y ^ p
      ∃ M : ℝ, 0 < M ∧
      ∀ (a b : F → H), controlled (q '' K) a → controlled (r '' K) b →
      ∀ (U V : E → SU2) (R : E → E → Matrix2),
      let A := fun x => P (x, a (q x))
      let B := fun x => T (x, b (r x))
      let u := fun x => (U x : Matrix2)
      let v := fun x => (V x : Matrix2)
      let G := fun x => v x * star (u x)
      (∀ x ∈ K, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ v x ∧
        ∀ w : E, fderiv ℝ u x w = u x * R x w - A x w * u x ∧
          fderiv ℝ v x w = v x * R x w - B x w * v x) →
      (∀ x ∈ K, HasFDerivAt G (fderiv ℝ G x) x ∧ ‖fderiv ℝ G x‖ ≤ M) ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ M * dist x y ^ p) ∧
      ∀ ε : ℝ, 0 ≤ ε → ∀ W : E → Matrix2, (∀ x ∈ K, ‖W x - G x‖ ≤ ε) →
        (∀ x ∈ K, ∀ h : E, x + h ∈ K →
          ‖W (x + h) - W x‖ ≤ M * (‖h‖ ^ p + ε)) ∧
        (∀ x ∈ K, ∀ h : E, x + h ∈ K →
          ‖W (x + h) - W x‖ ≤ M * (‖h‖ + ε)) ∧
        ∀ x ∈ K, ∀ h k : E, x + h ∈ K → x + k ∈ K → (x + k) + h ∈ K →
          ‖(W ((x + k) + h) - W (x + k)) - (W (x + h) - W x)‖ ≤
            M * (‖h‖ * ‖k‖ ^ p + ε) := by
  intro E F H _ _ _ _ _ _ _ _ Ω K ho hk hc hs q r P T hq hr hP hT p L hp hp1 hl controlled
  obtain ⟨S, hS, left⟩ := directional_lift ho hk hc hs q P hq hP hp hp1 hl
  obtain ⟨D, hD, right⟩ := directional_lift ho hk hc hs r T hr hT hp hp1 hl
  obtain ⟨C, hC, jump⟩ := jump_control hc hp hp1 hS hD
  obtain ⟨M, hM, transfer⟩ := approximation_control ho hk hc hs hp hp1 hC
  refine ⟨M, hC.trans_le hM, ?_⟩
  intro a b ha hb U V R A B u v G heq
  obtain ⟨hA, hiA⟩ := left a ha.1 ha.2
  obtain ⟨hB, hiB⟩ := right b hb.1 hb.2
  obtain ⟨val, inc, der, dinc⟩ := jump A B hA hiA hB hiB U V R heq
  refine ⟨?_, ?_, transfer G val inc der dinc⟩
  · intro x hx
    exact ⟨(der x hx).1, (der x hx).2.trans hM⟩
  · intro x hx y hy
    have hd : 0 ≤ dist x y ^ p := Real.rpow_nonneg dist_nonneg p
    exact (dinc x hx y hy).trans (mul_le_mul_of_nonneg_right hM hd)

end KnotHolonomy.ProofExecution20261113.OriginalTheActualRelativeGaugeBetweenTwoSmoothPullbacksSuppliesEveryFrameIncrement
