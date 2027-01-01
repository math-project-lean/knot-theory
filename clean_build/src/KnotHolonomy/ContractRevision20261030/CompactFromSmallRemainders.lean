import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
Only the compactness direction required by the actual background bracket.
For every eta>0 the same target norm is controlled by a genuine compact
restriction plus eta times the original source norm. A finite cover of the
unit-ball image proves compactness, without introducing an output cutoff,
finite-rank approximation, or a new Fredholm/Atiyah-Singer assumption.
The restriction codomain may depend on N, as the original restricted
measure Sobolev-jet spaces actually do.
SOURCE ONLY until the matching kernel-on receipt exists.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Metric
open scoped Topology

namespace KnotHolonomy.ContractRevision20261030.CompactFromSmallRemainders

universe u v w
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (Z : ℕ → Type w) [∀ n, NormedAddCommGroup (Z n)] [∀ n, NormedSpace ℝ (Z n)]

/-- A one-direction compactness criterion on the unchanged source and
target. The actual caller must prove the displayed small-remainder
estimate; this lemma does not add it to the original contract. -/
theorem isCompactOperator_of_small_compact_remainders
    (T : X →L[ℝ] Y) (K : ∀ n, X →L[ℝ] Z n)
    (hK : ∀ n, IsCompactOperator (K n))
    (hsmall : ∀ eta : ℝ, 0 < eta → ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : X, ‖T x‖ ≤ C * ‖K n x‖ + eta * ‖x‖) :
    IsCompactOperator T := by
  classical
  have htotal : TotallyBounded (T '' closedBall (0 : X) 1) := by
    apply Metric.totallyBounded_iff.mpr
    intro eps heps
    obtain ⟨n,C,hC,hbound⟩ := hsmall (eps/8) (by positivity)
    let rho : ℝ := eps / (4*(C+1))
    have hrho : 0 < rho := by dsimp [rho]; positivity
    have hrho_eq : 4*(C+1)*rho = eps := by
      dsimp [rho]
      field_simp [show C+1 ≠ 0 from ne_of_gt (by linarith)]
    have hKT : TotallyBounded (K n '' closedBall (0 : X) 1) :=
      ((hK n).isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
    obtain ⟨s,hs,hfinite,hcover⟩ := Metric.finite_approx_of_totallyBounded hKT rho hrho
    letI : Fintype s := hfinite.fintype
    have hpre (y : s) : ∃ x ∈ closedBall (0 : X) 1, K n x = y.val := hs y.property
    choose c hc hcK using hpre
    refine ⟨Set.range (fun y : s => T (c y)), Set.finite_range _, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hys,hnear⟩ := Set.mem_iUnion₂.mp
      (hcover (Set.mem_image_of_mem (K n) hx))
    let y' : s := ⟨y,hys⟩
    refine Set.mem_iUnion₂.mpr ⟨T (c y'),⟨y',rfl⟩,?_⟩
    have hKn : ‖K n (x-c y')‖ < rho := by
      rw [map_sub,hcK]
      simpa only [dist_eq_norm] using (Metric.mem_ball.mp hnear)
    have hxnorm : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
    have hynorm : ‖c y'‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hc y'
    have hdiff : ‖x-c y'‖ ≤ 2 := (norm_sub_le x (c y')).trans (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hKn.le hC
    have h2 := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ eps/8 by positivity)
    have h3 := hbound (x-c y')
    rw [Metric.mem_ball,dist_eq_norm,←map_sub]
    nlinarith [hrho_eq]
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (T : X →ₗ[ℝ] Y) zero_lt_one).mpr
  exact htotal.closure.isCompact_of_isClosed isClosed_closure

#print axioms isCompactOperator_of_small_compact_remainders
end KnotHolonomy.ContractRevision20261030.CompactFromSmallRemainders
end
