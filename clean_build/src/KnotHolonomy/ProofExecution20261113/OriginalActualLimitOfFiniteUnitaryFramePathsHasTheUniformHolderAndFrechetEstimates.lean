import KnotHolonomy.ProofExecution20261113.OriginalSpatialIncrementsForEveryFiniteUnitaryPathWithTheActualFrameAndApproximationErrors
import KnotHolonomy.ProofExecution20261113.OriginalTheMixedInteriorIncrementsGiveAnActualHolderDerivativeWithOneUniformRemainder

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
open OriginalSpatialIncrementsForEveryFiniteUnitaryPathWithTheActualFrameAndApproximationErrors
open OriginalTheMixedInteriorIncrementsGiveAnActualHolderDerivativeWithOneUniformRemainder
set_option maxHeartbeats 165000000
set_option maxRecDepth 47000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 148000000
set_option maxRecDepth 44000

namespace KnotHolonomy.ProofExecution20261113.OriginalActualLimitOfFiniteUnitaryFramePathsHasTheUniformHolderAndFrechetEstimates

-- Only pointwise convergence on K is needed. Each application of the
-- limit comparison uses the same fixed spatial points for every n.
private theorem unit_bound_in_limit
    {E : Type} (K : Set E) (Y : ℕ → E → Matrix2) (f : E → Matrix2)
    (conv : ∀ x ∈ K, Tendsto (fun n => Y n x) atTop (𝓝 (f x)))
    (unitary : ∀ n, ∀ x ∈ K, Y n x ∈ SU2) :
    ∀ x ∈ K, ‖f x‖ ≤ 1 := by
  intro x hx
  refine le_of_tendsto_of_tendsto (conv x hx).norm tendsto_const_nhds ?_
  exact Eventually.of_forall fun n =>
    actual_su2_norm_le_one ⟨Y n x, unitary n x hx⟩

private theorem holder_bound_in_limit
    {E : Type} [NormedAddCommGroup E]
    (K : Set E) (Y : ℕ → E → Matrix2) (f : E → Matrix2)
    (M p : ℝ) (ε : ℕ → ℝ)
    (vanish : Tendsto ε atTop (𝓝 0))
    (conv : ∀ x ∈ K, Tendsto (fun n => Y n x) atTop (𝓝 (f x)))
    (bound : ∀ n, ∀ x ∈ K, ∀ h : E, x + h ∈ K →
      ‖Y n (x + h) - Y n x‖ ≤ M * (‖h‖ ^ p + ε n)) :
    ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ M * dist x y ^ p := by
  intro x hx y hy
  have xy : y + (x - y) = x := by rw [add_comm, sub_add_cancel]
  have left : Tendsto (fun n => ‖Y n x - Y n y‖) atTop (𝓝 ‖f x - f y‖) :=
    ((conv x hx).sub (conv y hy)).norm
  have right : Tendsto (fun n => M * (‖x - y‖ ^ p + ε n)) atTop
      (𝓝 (M * ‖x - y‖ ^ p)) := by
    have radius := (tendsto_const_nhds (x := ‖x - y‖ ^ p)).add vanish
    simpa only [add_zero] using (tendsto_const_nhds (x := M)).mul radius
  rw [dist_eq_norm]
  refine le_of_tendsto_of_tendsto left right (Eventually.of_forall ?_)
  intro n
  have edge := bound n y hy (x - y) (by rw [xy]; exact hx)
  rw [xy] at edge
  exact edge

-- Retain both inflated factors until after taking the limit. Expanding the
-- product and dropping the cross terms would not give an upper bound.
private theorem mixed_bound_in_limit
    {E : Type} [NormedAddCommGroup E]
    (K : Set E) (Y : ℕ → E → Matrix2) (f : E → Matrix2)
    (M p : ℝ) (ε : ℕ → ℝ)
    (vanish : Tendsto ε atTop (𝓝 0))
    (conv : ∀ x ∈ K, Tendsto (fun n => Y n x) atTop (𝓝 (f x)))
    (bound : ∀ n, ∀ x ∈ K, ∀ h k : E, x + h ∈ K → x + k ∈ K → (x + k) + h ∈ K →
      ‖(Y n ((x + k) + h) - Y n (x + k)) - (Y n (x + h) - Y n x)‖ ≤
        M * ((‖h‖ + ε n) * (‖k‖ ^ p + ε n) + ε n)) :
    ∀ x ∈ K, ∀ h k : E, x + h ∈ K → x + k ∈ K → (x + k) + h ∈ K →
      ‖(f ((x + k) + h) - f (x + k)) - (f (x + h) - f x)‖ ≤
        M * (‖h‖ * ‖k‖ ^ p) := by
  intro x hx h k hh hk hkh
  have lower := (conv (x + h) hh).sub (conv x hx)
  have upper := (conv ((x + k) + h) hkh).sub (conv (x + k) hk)
  have left := (upper.sub lower).norm
  have first := (tendsto_const_nhds (x := ‖h‖)).add vanish
  have second := (tendsto_const_nhds (x := ‖k‖ ^ p)).add vanish
  have product := (first.mul second).add vanish
  have right : Tendsto (fun n => M * ((‖h‖ + ε n) * (‖k‖ ^ p + ε n) + ε n))
      atTop (𝓝 (M * (‖h‖ * ‖k‖ ^ p))) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := M)).mul product
  refine le_of_tendsto_of_tendsto left right ?_
  exact Eventually.of_forall fun n => bound n x hx h k hh hk hkh

-- The buffer is centered at x. No shifted point needs to belong to J.
private theorem localize_mixed_bound
    {E : Type} [NormedAddCommGroup E]
    (K J : Set E) (f : E → Matrix2) (M p d : ℝ) (hd : 0 < d)
    (buffer : ∀ x ∈ J, ∀ h : E, ‖h‖ ≤ 2*d → x + h ∈ K)
    (mixed : ∀ x ∈ K, ∀ h k : E, x + h ∈ K → x + k ∈ K → (x + k) + h ∈ K →
      ‖(f ((x + k) + h) - f (x + k)) - (f (x + h) - f x)‖ ≤
        M * (‖h‖ * ‖k‖ ^ p)) :
    ∀ x ∈ J, ∀ h k : E, ‖h‖ ≤ d → ‖k‖ ≤ d →
      ‖(f ((x + k) + h) - f (x + k)) - (f (x + h) - f x)‖ ≤
        M * ‖h‖ ^ (1 : ℝ) * ‖k‖ ^ p := by
  intro x hx h k hh hk
  have twice : d ≤ 2*d := by
    rw [two_mul]
    exact le_add_of_nonneg_right hd.le
  have base : x ∈ K := by
    have hzero : ‖(0 : E)‖ ≤ 2*d := by
      rw [norm_zero]
      exact hd.le.trans twice
    simpa only [add_zero] using buffer x hx 0 hzero
  have horizontal := buffer x hx h (hh.trans twice)
  have vertical := buffer x hx k (hk.trans twice)
  have diagonal : (x + k) + h ∈ K := by
    rw [add_assoc]
    apply buffer x hx
    rw [two_mul]
    exact (norm_add_le k h).trans (add_le_add hk hh)
  rw [Real.rpow_one, mul_assoc]
  exact mixed x base h k horizontal vertical diagonal

-- The mixed increment theorem returns the exponent 1 + p - 1. Normalize
-- it only in the derivative comparison, keeping 1 + p in the remainder.
private theorem common_derivative_constant
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Set E) (f : E → Matrix2) (p d B C : ℝ) (hBC : B ≤ C)
    (pointwise : ∀ x ∈ J, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ B ∧
      ∀ h : E, ‖h‖ ≤ d →
        ‖f (x+h) - f x - (fderiv ℝ f x) h‖ ≤ B * ‖h‖ ^ (1+p))
    (variation : ∀ x ∈ J, ∀ y ∈ J,
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ B * dist x y ^ (1+p-1)) :
    (∀ x ∈ J, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ C ∧
      ∀ h : E, ‖h‖ ≤ d →
        ‖f (x+h) - f x - (fderiv ℝ f x) h‖ ≤ C * ‖h‖ ^ (1+p)) ∧
    ∀ x ∈ J, ∀ y ∈ J,
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * dist x y ^ p := by
  constructor
  · intro x hx
    obtain ⟨deriv, size, remainder⟩ := pointwise x hx
    refine ⟨deriv, size.trans hBC, ?_⟩
    intro h hh
    have nonneg := Real.rpow_nonneg (norm_nonneg h) (1+p)
    exact (remainder h hh).trans (mul_le_mul_of_nonneg_right hBC nonneg)
  · intro x hx y hy
    have bound := variation x hx y hy
    have exponent : 1 + p - 1 = p := by ring
    rw [exponent] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right hBC
      (Real.rpow_nonneg dist_nonneg p))

theorem the_pointwise_limit_of_the_actual_packets_has_the_same_holder_control_and_the_true_derivative_at_the_next_step :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (N : ℕ) (L : ℝ), 0 ≤ L →
    ∀ p d : ℝ, 0 < p → 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ (K J : Set E) (nextStep : Prop),
    (∀ x ∈ J, ∀ h : E, ‖h‖ ≤ 2*d → x + h ∈ K) →
      let I₀ := Icc (0 : ℝ) 1
      let solve := fun (U A : ℝ → Matrix2) =>
        (∀ t ∈ I₀, U t ∈ SU2) ∧
        ∀ t ∈ I₀, HasDerivWithinAt U (-(A t * U t)) I₀ t
      let input := fun (ε : ℝ) (f : E → Matrix2) =>
        (∀ x ∈ K, ∀ h : E, x + h ∈ K →
          ‖f (x + h) - f x‖ ≤ L * (‖h‖ ^ p + ε)) ∧
        (nextStep →
          (∀ x ∈ K, ∀ h : E, x + h ∈ K →
            ‖f (x + h) - f x‖ ≤ L * (‖h‖ + ε)) ∧
          ∀ x ∈ K, ∀ h k : E, x + h ∈ K → x + k ∈ K → (x + k) + h ∈ K →
            ‖(f ((x + k) + h) - f (x + k)) - (f (x + h) - f x)‖ ≤
              L * (‖h‖ * ‖k‖ ^ p + ε))
      let packet := fun (ε : ℝ) (Y : E → Matrix2) =>
        ∃ (Q : E → Matrix2) (G : ℕ → E → Matrix2) (U A : ℕ → E → ℝ → Matrix2),
        input ε Q ∧ (∀ j ≤ N, input ε (G j)) ∧
        (∀ j ≤ N, ∀ t ∈ I₀, input ε (fun x => A j x t)) ∧
        ∀ x ∈ K, (∀ j ≤ N, solve (U j x) (A j x) ∧ G j x ∈ SU2) ∧
          U 0 x 0 = Q x ∧ (∀ j < N, U (j+1) x 0 = G j x * U j x 1) ∧
          Y x = G N x * U N x 1
      ∀ (ε : ℕ → ℝ) (Y : ℕ → E → Matrix2) (f : E → Matrix2),
        (∀ n, 0 ≤ ε n) → Tendsto ε atTop (𝓝 0) →
        (∀ n, packet (ε n) (Y n)) →
        (∀ x ∈ K, Tendsto (fun n => Y n x) atTop (𝓝 (f x))) →
          (∀ x ∈ K, ‖f x‖ ≤ 1) ∧
          (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * dist x y ^ p) ∧
          (nextStep →
            (∀ x ∈ J, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ C ∧
              ∀ h : E, ‖h‖ ≤ d →
                ‖f (x+h) - f x - (fderiv ℝ f x) h‖ ≤ C * ‖h‖ ^ (1+p)) ∧
            ∀ x ∈ J, ∀ y ∈ J, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * dist x y ^ p) := by
  intro E _ _ N L hL p d hp hd
  obtain ⟨M, hM, finiteEstimate⟩ :=
    the_same_spatial_increments_reach_the_actual_final_unitary_frame_with_all_approximation_errors
      (E := E) N L hL
  have superlinear : 1 < 1 + p := by linarith only [hp]
  obtain ⟨B, hB, derivativeEstimate⟩ :=
    the_superlinear_mixed_increments_give_one_actual_derivative_with_a_uniform_holder_bound
      (E := E) (F := Matrix2) 1 p d 1 M
      zero_lt_one hp superlinear hd zero_le_one hM.le
  let C := max M B
  have hMC : M ≤ C := le_max_left _ _
  have hBC : B ≤ C := le_max_right _ _
  refine ⟨C, hB.trans_le hBC, ?_⟩
  intro K J nextStep buffer I₀ solve input packet ε Y f hε vanish packets conv
  have estimates := fun n =>
    finiteEstimate p K nextStep (ε n) (hε n) (Y n) (packets n)
  have bounded := unit_bound_in_limit K Y f conv (fun n => (estimates n).1)
  have holder := holder_bound_in_limit K Y f M p ε vanish conv
    (fun n => (estimates n).2.1)
  refine ⟨bounded, ?_, ?_⟩
  · intro x hx y hy
    have power : 0 ≤ dist x y ^ p := Real.rpow_nonneg dist_nonneg p
    exact (holder x hx y hy).trans (mul_le_mul_of_nonneg_right hMC power)
  intro step
  have mixed := mixed_bound_in_limit K Y f M p ε vanish conv
    (fun n => ((estimates n).2.2 step).2)
  have values : ∀ x ∈ J, ∀ h : E, ‖h‖ ≤ 2*d → ‖f (x + h)‖ ≤ 1 := by
    intro x hx h hh
    exact bounded (x + h) (buffer x hx h hh)
  have localMixed := localize_mixed_bound K J f M p d hd buffer mixed
  obtain ⟨pointwise, variation⟩ := derivativeEstimate J f values localMixed
  exact common_derivative_constant J f p d B C hBC pointwise variation

end KnotHolonomy.ProofExecution20261113.OriginalActualLimitOfFiniteUnitaryFramePathsHasTheUniformHolderAndFrechetEstimates
