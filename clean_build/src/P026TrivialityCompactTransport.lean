import P026TrivialityProjectionTransport
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.Order.Archimedean.Basic

/-! A compact base admits one finite time mesh for a continuous family of
projections.  Finite projection transport therefore extends a nonzero section
from the initial range to the terminal range of the given family. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option debug.skipKernelTC false

open Set Function Topology unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality

def projectionMeshTime (N k : ℕ) : I :=
  ⟨((min k (N + 1) : ℕ) : ℝ) / ((N : ℝ) + 1), by
    constructor
    · positivity
    · apply (div_le_one (by positivity : (0 : ℝ) < N + 1)).mpr
      exact_mod_cast Nat.min_le_right k (N + 1)⟩

theorem projectionMeshTime_coe_of_le (N k : ℕ) (hk : k ≤ N + 1) :
    (projectionMeshTime N k : ℝ) = (k : ℝ) / ((N : ℝ) + 1) := by
  simp only [projectionMeshTime, Nat.min_eq_left hk]

@[simp] theorem projectionMeshTime_zero (N : ℕ) : projectionMeshTime N 0 = 0 := by
  apply Subtype.ext
  simp [projectionMeshTime]

@[simp] theorem projectionMeshTime_last (N : ℕ) : projectionMeshTime N (N + 1) = 1 := by
  apply Subtype.ext
  simp [projectionMeshTime, ne_of_gt (by positivity : (0 : ℝ) < N + 1)]

theorem projectionMeshTime_step_dist (N k : ℕ) (hk : k < N + 1) :
    dist (projectionMeshTime N (k + 1)) (projectionMeshTime N k) =
      1 / ((N : ℝ) + 1) := by
  rw [Subtype.dist_eq, Real.dist_eq,
    projectionMeshTime_coe_of_le N (k + 1) (Nat.succ_le_of_lt hk),
    projectionMeshTime_coe_of_le N k (Nat.le_of_lt hk), Nat.cast_add, Nat.cast_one]
  have he : ((k : ℝ) + 1) / ((N : ℝ) + 1) - (k : ℝ) / ((N : ℝ) + 1) =
      1 / ((N : ℝ) + 1) := by ring
  rw [he, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1))]

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Compactness chooses one mesh that works simultaneously at every base
point.  No metric on the base is required. -/
theorem compactProjection_small_mesh (P : C(I × X, W →L[𝕜] W)) :
    ∃ N : ℕ, ∀ k, k < N + 1 → ∀ x,
      ‖P (projectionMeshTime N (k + 1), x) - P (projectionMeshTime N k, x)‖ < 1 := by
  have huc : UniformContinuous P.curry :=
    CompactSpace.uniformContinuous_of_continuous P.curry.continuous
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp huc 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun k hk x => ?_⟩
  have ht : dist (projectionMeshTime N (k + 1)) (projectionMeshTime N k) < δ := by
    rw [projectionMeshTime_step_dist N k hk]
    exact hN
  have hnorm : ‖P.curry (projectionMeshTime N (k + 1)) -
      P.curry (projectionMeshTime N k)‖ < 1 := by
    simpa only [dist_eq_norm] using hclose ht
  exact lt_of_le_of_lt
    ((P.curry (projectionMeshTime N (k + 1)) -
      P.curry (projectionMeshTime N k)).norm_coe_le_norm x) hnorm

/-- A continuous family of idempotents over a compact base transports a
prescribed nonzero initial section to a nonzero terminal section. -/
theorem compactProjectionTransport (P : C(I × X, W →L[𝕜] W))
    (hidem : ∀ t x w, P (t, x) (P (t, x) w) = P (t, x) w)
    (v : C(X, W)) (hstart : ∀ x, P (0, x) (v x) = v x ∧ v x ≠ 0) :
    ∃ w : C(X, W), ∀ x, P (1, x) (w x) = w x ∧ w x ≠ 0 := by
  obtain ⟨N, hN⟩ := compactProjection_small_mesh P
  let Q : ℕ → X → W →L[𝕜] W := fun k x => P (projectionMeshTime N k, x)
  have hQ : ∀ k, Continuous (Q k) := fun k =>
    P.continuous.comp (continuous_const.prodMk continuous_id)
  have hQstart : ∀ x, Q 0 x (v x) = v x ∧ v x ≠ 0 := by
    simpa only [Q, projectionMeshTime_zero] using hstart
  have hQidem : ∀ k, k ≤ N + 1 → ∀ x a, Q k x (Q k x a) = Q k x a :=
    fun k _ x a => hidem (projectionMeshTime N k) x a
  have hQgap : ∀ k, k < N + 1 → ∀ x, ‖Q (k + 1) x - Q k x‖ < 1 := hN
  have htransport := finiteProjectionTransport Q v (N + 1) hQ v.continuous
    hQstart hQidem hQgap
  refine ⟨⟨projectionIterate Q v (N + 1), htransport.1⟩, fun x => ?_⟩
  change P (1, x) (projectionIterate Q v (N + 1) x) =
      projectionIterate Q v (N + 1) x ∧ projectionIterate Q v (N + 1) x ≠ 0
  simpa only [Q, projectionMeshTime_last] using htransport.2 x

#print axioms compactProjection_small_mesh
#print axioms compactProjectionTransport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
