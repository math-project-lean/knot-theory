import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators Manifold InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4StereographicCotangentFrame

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B288:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_88185386b836_B288_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B288" then
    IO.FS.withFile "B288_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def stereographicDifferential (c : Bool) (x : E4) :
    E4 →L[ℝ] TangentSpace (𝓡 4) (sphereMap c x) :=
  (mfderiv 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) x).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap

private theorem stereographicDifferential_surjective (c : Bool) (x : E4) :
    Function.Surjective (stereographicDifferential c x) := by
  have hFactor : conformalFactor x ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ne_of_gt (conformalFactor_positive x))
  have hInjective : Function.Injective (stereographicDifferential c x) := by
    intro v w h
    change nativeTangent c x v = nativeTangent c x w at h
    have hv := (native_metric c x v (v - w)).2.2
    have hw := (native_metric c x w (v - w)).2.2
    rw [h] at hv
    have hInner : inner ℝ v (v - w) = inner ℝ w (v - w) :=
      mul_left_cancel₀ hFactor (hv.symm.trans hw)
    have hZero : inner ℝ (v - w) (v - w) = 0 := by
      rw [inner_sub_left, hInner, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hZero)
  have hDim : Module.finrank ℝ E4 = Module.finrank ℝ (TangentSpace (𝓡 4) (sphereMap c x)) := by
    change Module.finrank ℝ E4 = Module.finrank ℝ E4
    rfl
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (stereographicDifferential c x).toLinearMap) hDim).mp hInjective

run_cmd recordBoundary "ACTUAL_STEREOGRAPHIC_DIFFERENTIAL_END"

private theorem coordinate_inner (v : E4) (i : Fin 4) : inner ℝ (basis i) v = v i := by
  simpa only [basis, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun_inner (ι := Fin 4) (𝕜 := ℝ) v i)

private theorem coordinate_sum (v : E4) : (∑ i : Fin 4, v i • basis i) = v := by
  simpa only [basis, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v)

theorem actual_stereographic_tangent_reconstruction_and_cotangent_energy :
    ∀ (c : Bool) (x : E4),
      let p := sphereMap c x;
      let Y := fun i : Fin 4 => nativeTangent c x (basis i);
      let q := (conformalFactor x ^ 2)⁻¹;
      (∀ v : TangentSpace (𝓡 4) p,
        (∑ i : Fin 4, (q * roundInner p (Y i) v) • Y i) = v) ∧
      ∀ ξ : E4,
        let S := ∑ i : Fin 4, (q * ξ i) • Y i;
        (∀ j : Fin 4, roundInner p (Y j) S = ξ j) ∧
        roundInner p S S = q * (∑ i : Fin 4, (ξ i) ^ 2) := by
  intro c x p Y q
  let L := stereographicDifferential c x
  have hY (i : Fin 4) : L (basis i) = Y i := rfl
  have hFactor : conformalFactor x ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ne_of_gt (conformalFactor_positive x))
  have hLeft : q * conformalFactor x ^ 2 = 1 := inv_mul_cancel₀ hFactor
  have hRight : conformalFactor x ^ 2 * q = 1 := mul_inv_cancel₀ hFactor
  have hMetric (v w : E4) :
      roundInner p (L v) (L w) = conformalFactor x ^ 2 * inner ℝ v w :=
    (native_metric c x v w).2.2
  have hSum (v : E4) : (∑ i : Fin 4, v i • Y i) = L v := by
    have h := congrArg L (coordinate_sum v)
    simpa only [map_sum, map_smul, hY] using h
  constructor
  · intro v
    obtain ⟨z, rfl⟩ := stereographicDifferential_surjective c x v
    have hWeight (i : Fin 4) : q * roundInner p (Y i) (L z) = z i := by
      rw [← hY i, hMetric, coordinate_inner, ← mul_assoc, hLeft, one_mul]
    change (∑ i : Fin 4, (q * roundInner p (Y i) (L z)) • Y i) = L z
    simpa only [hWeight] using hSum z
  · intro ξ S
    have hCoordinate (j : Fin 4) : (q • ξ : E4) j = q * ξ j := rfl
    have hS : S = L (q • ξ) := by
      change (∑ i : Fin 4, (q * ξ i) • Y i) = _
      simpa only [hCoordinate] using hSum (q • ξ)
    constructor
    · intro j
      rw [hS, ← hY j, hMetric, coordinate_inner, hCoordinate, ← mul_assoc, hRight, one_mul]
    · calc
        roundInner p S S = conformalFactor x ^ 2 * ‖q • ξ‖ ^ 2 := by
          rw [hS, hMetric, real_inner_self_eq_norm_sq]
        _ = conformalFactor x ^ 2 * (q ^ 2 * ‖ξ‖ ^ 2) := by
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        _ = (conformalFactor x ^ 2 * q) * (q * ‖ξ‖ ^ 2) := by ring
        _ = q * ∑ i : Fin 4, (ξ i) ^ 2 := by
          rw [hRight, one_mul, EuclideanSpace.real_norm_sq_eq]

run_cmd recordBoundary "EXACT_NATIVE_TANGENT_RECONSTRUCTION_AND_DUAL_ENERGY_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4StereographicCotangentFrame
