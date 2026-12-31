import KnotHolonomy.ProofExecution20261113.S4ProjectedCoordinateCovariantDerivative
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section

open Manifold Module
open KnotHolonomy.ProofExecution20261113
open scoped Manifold InnerProductSpace BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4RoundJetEnergyTrace

universe u

private abbrev S4 := S4StereographicMetric.S4
private abbrev E5 := S4StereographicMetric.E5
private abbrev Tangent (p : S4) := TangentSpace (𝓡 4) p

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B224:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d524ebb25ac8_B224_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B224" then
    IO.FS.withFile "B224_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def roundCovector (p : S4) (v : Tangent p) : Tangent p →ₗ[ℝ] ℝ :=
  let a : Tangent p →ₗ[ℝ] E5 := (mvfderiv (𝓡 4) ((↑) : S4 → E5) p).toLinearMap
  (innerSL ℝ (a v)).toLinearMap.comp a

private theorem roundCovector_apply (p : S4) (v w : Tangent p) :
    roundCovector p v w = S4StereographicMetric.roundInner p v w := rfl

private theorem round_basis_coordinates (p : S4) (b : Basis (Fin 4) ℝ (Tangent p))
    (hb : ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (v : Tangent p) (j : Fin 4) :
    b.repr v j = S4StereographicMetric.roundInner p (b j) v := by
  calc
    b.repr v j = ∑ k : Fin 4, b.repr v k • roundCovector p (b j) (b k) := by
      simp only [roundCovector_apply, hb, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    _ = roundCovector p (b j) v := by
      simpa only [map_sum, map_smul] using
        congrArg (fun w : Tangent p => roundCovector p (b j) w) (b.sum_repr v)
    _ = _ := roundCovector_apply p (b j) v

private def projectedDirection (p : S4) (i : Fin 5) : Tangent p :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))

private theorem projected_basis_resolution (p : S4) (b : Basis (Fin 4) ℝ (Tangent p))
    (hb : ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (j : Fin 4) :
    (∑ i : Fin 5, b.repr (projectedDirection p i) j • projectedDirection p i) = b j := by
  have hCoord (i : Fin 5) : b.repr (projectedDirection p i) j =
      S4StereographicMetric.roundInner p (projectedDirection p i) (b j) :=
    (round_basis_coordinates p b hb (projectedDirection p i) j).trans
      (real_inner_comm _ _)
  simp_rw [hCoord]
  exact (S4ProjectedCoordinateCovariantDerivative.projectedCoordinates_radial_and_parseval p).2 (b j)

run_cmd recordBoundary "ACTUAL_ROUND_BASIS_RESOLUTION_END"

private def realInnerRow {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] (a : F) : F →ₗ[ℝ] ℝ where
  toFun := fun b => (inner ℂ a b).re
  map_add' x y := by
    change (inner ℂ a (x + y)).re = (inner ℂ a x).re + (inner ℂ a y).re
    have h : inner ℂ a (x + y) = inner ℂ a x + inner ℂ a y :=
      inner_add_right (𝕜 := ℂ) a x y
    exact (congrArg Complex.re h).trans (Complex.add_re _ _)
  map_smul' r x := by
    change (inner ℂ a (r • x)).re = r * (inner ℂ a x).re
    have hScale : (r : ℂ) • x = r • x := algebraMap_smul ℂ r x
    have hInner : inner ℂ a ((r : ℂ) • x) = r • inner ℂ a x :=
      inner_smul_real_right (𝕜 := ℂ) a x r
    rw [← hScale, hInner]
    exact RCLike.smul_re (K := ℂ) r (inner ℂ a x)

run_cmd recordBoundary "REAL_JET_PAIRING_END"

theorem round_jet_energy_trace :
  ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (p : S4StereographicMetric.S4) (L : TangentSpace (𝓡 4) p →L[ℝ] F)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
    (∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) →
    (∑ i : Fin 5, ‖L (S4NativeProjectedConnection.tangentProjection p
      (EuclideanSpace.single i (1 : ℝ)))‖ ^ 2) = ∑ j : Fin 4, ‖L (b j)‖ ^ 2 := by
  intro F _ _ _ _ p L b hb
  let a := projectedDirection p
  let H (v : Tangent p) : Tangent p →ₗ[ℝ] ℝ := (realInnerRow (L v)).comp L.toLinearMap
  have hDiag (v : Tangent p) : H v v = ‖L v‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (L v)
  have hSymm (v w : Tangent p) : H v w = H w v :=
    inner_re_symm (𝕜 := ℂ) (L v) (L w)
  change (∑ i : Fin 5, ‖L (a i)‖ ^ 2) = ∑ j : Fin 4, ‖L (b j)‖ ^ 2
  calc
    _ = ∑ i : Fin 5, H (a i) (a i) :=
      Finset.sum_congr rfl (fun i _ => (hDiag (a i)).symm)
    _ = ∑ i : Fin 5, ∑ j : Fin 4, b.repr (a i) j • H (a i) (b j) := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [map_sum, map_smul] using
        (congrArg (fun v : Tangent p => H (a i) v) (b.sum_repr (a i))).symm
    _ = ∑ j : Fin 4, ∑ i : Fin 5, b.repr (a i) j • H (b j) (a i) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [hSymm (a i) (b j)]
    _ = ∑ j : Fin 4, H (b j) (b j) := by
      apply Finset.sum_congr rfl
      intro j _
      simpa only [map_sum, map_smul] using
        congrArg (fun v : Tangent p => H (b j) v) (projected_basis_resolution p b hb j)
    _ = _ := Finset.sum_congr rfl (fun j _ => hDiag (b j))

run_cmd recordBoundary "ROUND_JET_ENERGY_TRACE_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4RoundJetEnergyTrace
