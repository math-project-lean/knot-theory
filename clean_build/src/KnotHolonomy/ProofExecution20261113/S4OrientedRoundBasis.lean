import KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction
import KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation
import Mathlib.LinearAlgebra.Orientation

noncomputable section

open Manifold Module
open KnotHolonomy.ProofExecution20261113
open scoped Manifold

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.S4OrientedRoundBasis

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B206:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9c2c8e902898_B206_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B206" then
    IO.FS.withFile "B206_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem roundInner_neg_first (p : S4StereographicMetric.S4)
    (v w : TangentSpace (𝓡 4) p) :
    S4StereographicMetric.roundInner p (-v) w = -(S4StereographicMetric.roundInner p v w) := by
  simp only [S4StereographicMetric.roundInner, map_neg, inner_neg_left]

private theorem roundInner_neg_second (p : S4StereographicMetric.S4)
    (v w : TangentSpace (𝓡 4) p) :
    S4StereographicMetric.roundInner p v (-w) = -(S4StereographicMetric.roundInner p v w) := by
  simp only [S4StereographicMetric.roundInner, map_neg, inner_neg_right]

run_cmd recordBoundary "ROUND_SIGN_LAWS_END"

theorem oriented_round_orthonormal_basis_exists :
  ∀ p : S4StereographicMetric.S4,
    ∃ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p),
      b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p ∧
      ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0 := by
  intro p
  obtain ⟨b, hb⟩ := S4TwistedDiracContraction.round_orthonormal_basis_exists p
  let o := S4OutwardNativeOrientation.nativeOutwardOrientation p
  let c := b.adjustToOrientation o
  refine ⟨c, b.orientation_adjustToOrientation o, ?_⟩
  have hsign (i : Fin 4) : c i = b i ∨ c i = -b i :=
    b.adjustToOrientation_apply_eq_or_eq_neg o i
  intro i j
  by_cases hij : i = j
  · subst j
    rcases hsign i with hi | hi
    · rw [hi]
      exact hb i i
    · rw [hi, roundInner_neg_first, roundInner_neg_second, neg_neg]
      exact hb i i
  · have hzero : S4StereographicMetric.roundInner p (b i) (b j) = 0 := by
      simpa only [ite_eq_right hij] using hb i j
    rw [ite_eq_right hij]
    rcases hsign i with hi | hi <;> rcases hsign j with hj | hj <;>
      simp only [hi, hj, roundInner_neg_first, roundInner_neg_second, hzero, neg_zero]

run_cmd recordBoundary "ORIENTED_ROUND_BASIS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OrientedRoundBasis
