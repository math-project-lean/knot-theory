import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Homotopy.Basic

/-! Finite transport along nearby projections.  This is the elementary analytic
step in transporting a nonzero section along a compact parameter homotopy.
Neither a global bundle frame nor the desired transported section is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option debug.skipKernelTC false

open Set Function Topology unitInterval

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- A projection sufficiently close to the identity on a particular nonzero
vector cannot annihilate that vector.  Orthogonality is not needed. -/
theorem nearProjection_ne_zero (P Q : W →L[𝕜] W) {v : W}
    (hv : v ≠ 0) (hPv : P v = v) (hgap : ‖Q - P‖ < 1) : Q v ≠ 0 := by
  intro hQv
  have hnorm : ‖v‖ ≤ ‖Q - P‖ * ‖v‖ := by
    simpa only [sub_apply, hQv, hPv, zero_sub, norm_neg]
      using (Q - P).le_opNorm v
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hstrict : ‖Q - P‖ * ‖v‖ < ‖v‖ := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hgap hpos
  exact (not_lt_of_ge hnorm) hstrict

variable {X : Type*} [TopologicalSpace X]

/-- Ordered finite product of projections, applied to the prescribed initial
vector field.  The zeroth projection records its initial range. -/
def projectionIterate (P : ℕ → X → W →L[𝕜] W) (v : X → W) : ℕ → X → W
  | 0 => v
  | n + 1 => fun x => P (n + 1) x (projectionIterate P v n x)

omit [TopologicalSpace X] in
@[simp] theorem projectionIterate_zero (P : ℕ → X → W →L[𝕜] W)
    (v : X → W) (x : X) : projectionIterate P v 0 x = v x := rfl

omit [TopologicalSpace X] in
@[simp] theorem projectionIterate_succ (P : ℕ → X → W →L[𝕜] W)
    (v : X → W) (n : ℕ) (x : X) :
    projectionIterate P v (n + 1) x = P (n + 1) x (projectionIterate P v n x) := rfl

theorem projectionIterate_continuous (P : ℕ → X → W →L[𝕜] W)
    (v : X → W) (hP : ∀ n, Continuous (P n)) (hv : Continuous v) (n : ℕ) :
    Continuous (projectionIterate P v n) := by
  induction n with
  | zero => exact hv
  | succ n ih => exact (hP (n + 1)).clm_apply ih

omit [TopologicalSpace X] in
/-- Only the finitely many projections that are actually used enter the range
and nonvanishing proof. -/
theorem projectionIterate_fixed_and_ne_zero (P : ℕ → X → W →L[𝕜] W)
    (v : X → W) (n : ℕ)
    (hstart : ∀ x, P 0 x (v x) = v x ∧ v x ≠ 0)
    (hidem : ∀ k, k ≤ n → ∀ x w, P k x (P k x w) = P k x w)
    (hgap : ∀ k, k < n → ∀ x, ‖P (k + 1) x - P k x‖ < 1) :
    ∀ x, P n x (projectionIterate P v n x) = projectionIterate P v n x ∧
      projectionIterate P v n x ≠ 0 := by
  induction n with
  | zero => exact hstart
  | succ n ih =>
    have hn := ih (fun k hk => hidem k (Nat.le_trans hk (Nat.le_succ n)))
      (fun k hk => hgap k (Nat.lt_trans hk (Nat.lt_succ_self n)))
    intro x
    constructor
    · exact hidem (n + 1) le_rfl x _
    · exact nearProjection_ne_zero (P n x) (P (n + 1) x) (hn x).2 (hn x).1
        (hgap n (Nat.lt_succ_self n) x)

/-- Concrete bounded transport: the output is the displayed finite product,
and is a continuous nonzero field in the last projection range. -/
theorem finiteProjectionTransport (P : ℕ → X → W →L[𝕜] W)
    (v : X → W) (n : ℕ) (hP : ∀ k, Continuous (P k)) (hv : Continuous v)
    (hstart : ∀ x, P 0 x (v x) = v x ∧ v x ≠ 0)
    (hidem : ∀ k, k ≤ n → ∀ x w, P k x (P k x w) = P k x w)
    (hgap : ∀ k, k < n → ∀ x, ‖P (k + 1) x - P k x‖ < 1) :
    Continuous (projectionIterate P v n) ∧
      ∀ x, P n x (projectionIterate P v n x) = projectionIterate P v n x ∧
        projectionIterate P v n x ≠ 0 :=
  ⟨projectionIterate_continuous P v hP hv n,
    projectionIterate_fixed_and_ne_zero P v n hstart hidem hgap⟩

#print axioms nearProjection_ne_zero
#print axioms finiteProjectionTransport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
