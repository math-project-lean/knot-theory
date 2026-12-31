import KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation
import KnotHolonomy.ProofExecution20261113.S4NativeClifford
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.Topology.Instances.Matrix

noncomputable section

open Manifold Module
open KnotHolonomy.ProofExecution20261113
open scoped Manifold Matrix InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolume

private abbrev S4 := S4StereographicMetric.S4
private abbrev E5 := S4StereographicMetric.E5
private abbrev Tangent (p : S4) := TangentSpace (𝓡 4) p

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B207:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ea2572f61ccf_B207_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B207" then
    IO.FS.withFile "B207_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def tangentAmbient (p : S4) : Tangent p →L[ℝ] E5 :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E5)).toContinuousLinearMap ∘L
    mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) p

private def tangentCoordinates (p : S4) : Tangent p →ₗ[ℝ] (Fin 5 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).toLinearMap.comp (tangentAmbient p).toLinearMap

private def volumeAlternating (p : S4) : Tangent p [⋀^Fin 4]→ₗ[ℝ] ℝ :=
  ((Matrix.detRowAlternating : (Fin 5 → ℝ) [⋀^Fin 5]→ₗ[ℝ] ℝ).curryLeft
    (fun i => (p : E5) i)).compLinearMap (tangentCoordinates p)

private theorem volumeAlternating_apply (p : S4) (v : Fin 4 → Tangent p) :
    volumeAlternating p v = Matrix.det (S4OutwardNativeOrientation.outwardMatrix p v) := by
  rw [volumeAlternating, AlternatingMap.compLinearMap_apply, AlternatingMap.curryLeft_apply_apply]
  change Matrix.det (Matrix.vecCons (fun i => (p : E5) i) (fun j => tangentCoordinates p (v j))) = _
  have hRows :
      (Matrix.vecCons (fun i => (p : E5) i) (fun j => tangentCoordinates p (v j)) :
        Matrix (Fin 5) (Fin 5) ℝ) = (S4OutwardNativeOrientation.outwardMatrix p v)ᵀ := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) i <;> rfl
  rw [hRows, Matrix.det_transpose]

private theorem outwardMatrix_continuous (p : S4) :
    Continuous (S4OutwardNativeOrientation.outwardMatrix p) := by
  apply continuous_matrix
  intro i j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact continuous_const
  · change Continuous (fun v : Fin 4 → Tangent p => tangentAmbient p (v k) i)
    exact (PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) i).comp
      ((tangentAmbient p).continuous.comp (continuous_apply k))

def outwardRoundVolume :
  ∀ p : S4StereographicMetric.S4,
    TangentSpace (𝓡 4) p [⋀^Fin 4]→L[ℝ] ℝ := fun p => by
  refine { volumeAlternating p with cont := ?_ }
  change Continuous (fun v : Fin 4 → Tangent p => volumeAlternating p v)
  simp_rw [volumeAlternating_apply]
  exact (outwardMatrix_continuous p).matrix_det

run_cmd recordBoundary "CONTINUOUS_VOLUME_END"

private def outwardFrame (p : S4) (b : Basis (Fin 4) ℝ (Tangent p)) : Fin 5 → E5 :=
  Fin.cases (p : E5) (fun i => S4OutwardNativeOrientation.ambientColumn p (b i))

private theorem outwardFrame_orthonormal (p : S4) (b : Basis (Fin 4) ℝ (Tangent p))
    (hb : ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) :
    ∀ i j, ⟪outwardFrame p b i, outwardFrame p b j⟫_ℝ = if i = j then 1 else 0 := by
  intro i j
  have hn : ‖(p : E5)‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  have hs : ⟪(p : E5), (p : E5)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  have ht (i : Fin 4) := S4NativeClifford.native_clifford_contract.1 p (b i)
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simpa [outwardFrame] using hs
  · have h0 : (0 : Fin 5) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
    simpa [outwardFrame, h0] using ht j
  · simpa [outwardFrame, real_inner_comm] using ht i
  · simpa [outwardFrame, S4StereographicMetric.roundInner,
      S4OutwardNativeOrientation.ambientColumn] using hb i j

private theorem outward_det_eq_one (p : S4) (b : Basis (Fin 4) ℝ (Tangent p))
    (ho : b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p)
    (hb : ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) :
    Matrix.det (S4OutwardNativeOrientation.outwardMatrix p b) = 1 := by
  let X := S4OutwardNativeOrientation.outwardMatrix p b
  have hcol (i j : Fin 5) : X i j = outwardFrame p b j i := by
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  have horth : Xᵀ * X = 1 := by
    ext i j
    have h := outwardFrame_orthonormal p b hb i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    simp_rw [hcol]
    simpa only [PiLp.inner_apply, Real.inner_apply, mul_comm] using h
  have hdet : Matrix.det X * Matrix.det X = 1 := by
    have h := congrArg Matrix.det horth
    simpa [Matrix.det_mul, Matrix.det_transpose] using h
  have hp : 0 < Matrix.det X :=
    (S4OutwardNativeOrientation.orientation_iff_outward_det_positive p b).1 ho
  change Matrix.det X = 1
  nlinarith

run_cmd recordBoundary "ORTHONORMAL_DETERMINANT_END"

theorem outwardRoundVolume_exact :
  ∀ p : S4StereographicMetric.S4,
    (∀ v : Fin 4 → TangentSpace (𝓡 4) p,
      outwardRoundVolume p v = Matrix.det (S4OutwardNativeOrientation.outwardMatrix p v)) ∧
    (∀ (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
      b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p →
      (∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) →
      (outwardRoundVolume p).toAlternatingMap = b.det) := by
  intro p
  constructor
  · exact volumeAlternating_apply p
  · intro b ho hb
    let f := (outwardRoundVolume p).toAlternatingMap
    have heval : f b = 1 := (volumeAlternating_apply p b).trans (outward_det_eq_one p b ho hb)
    simpa only [heval, one_smul] using f.eq_smul_basis_det b

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolume
