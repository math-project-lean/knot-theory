import KnotHolonomy.ProofExecution20261113.S4ProjectedCoordinateCovariantDerivative
import KnotHolonomy.ProofExecution20261113.S4RoundWedgeMetricVolume
import KnotHolonomy.ProofExecution20261113.S4RoundJetEnergyTrace
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Topology.Algebra.Module.FiniteDimension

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

namespace KnotHolonomy.ProofExecution20261113.S4RoundJetCoordinates

universe u

private abbrev S4 := S4StereographicMetric.S4
private abbrev E5 := S4StereographicMetric.E5
private abbrev Tangent (p : S4) := TangentSpace (𝓡 4) p

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B238:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9c25796ef099_B238_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B238" then
    IO.FS.withFile "B238_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev projectedDirection (p : S4) (i : Fin 5) : Tangent p :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))

private abbrev radialCoordinate (p : S4) (i : Fin 5) : ℝ :=
  inner ℝ (p : E5) (EuclideanSpace.single i (1 : ℝ))

private theorem radialCoordinate_norm_sq (p : S4) :
    (∑ i : Fin 5, (radialCoordinate p i) ^ 2) = 1 := by
  have hCoordinate (i : Fin 5) : radialCoordinate p i = (p : E5) i := by
    simp [radialCoordinate, EuclideanSpace.inner_single_right]
  calc
    _ = ‖(p : E5)‖ ^ 2 := by
      simp_rw [hCoordinate]
      exact (EuclideanSpace.real_norm_sq_eq (p : E5)).symm
    _ = 1 := by simp [norm_eq_of_mem_sphere p]

private theorem projectedDirection_inner (p : S4) (i : Fin 5) (v : Tangent p) :
    S4StereographicMetric.roundInner p (projectedDirection p i) v =
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (S4OutwardNativeOrientation.ambientColumn p v) := by
  change inner ℝ (S4OutwardNativeOrientation.ambientColumn p (projectedDirection p i))
    (S4OutwardNativeOrientation.ambientColumn p v) = _
  rw [S4NativeProjectedConnection.projection_values.1 p (EuclideanSpace.single i (1 : ℝ))]
  have hv : inner ℝ (p : E5) (S4OutwardNativeOrientation.ambientColumn p v) = 0 := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    exact (S4NativeProjectedConnection.ambientTangentEquiv p v).property
  simp [inner_sub_left, inner_smul_left, hv]

private theorem projectedDirection_gram (p : S4) (i j : Fin 5) :
    S4StereographicMetric.roundInner p (projectedDirection p i) (projectedDirection p j) =
      (if i = j then 1 else 0) - radialCoordinate p i * radialCoordinate p j := by
  rw [projectedDirection_inner p i]
  have hProjection : S4OutwardNativeOrientation.ambientColumn p (projectedDirection p j) =
      EuclideanSpace.single j (1 : ℝ) - radialCoordinate p j • (p : E5) :=
    S4NativeProjectedConnection.projection_values.1 p (EuclideanSpace.single j (1 : ℝ))
  have hStandard :
      inner ℝ (EuclideanSpace.single i (1 : ℝ) : E5) (EuclideanSpace.single j (1 : ℝ)) =
        if i = j then 1 else 0 := by
    simp [EuclideanSpace.inner_single_left, PiLp.single_apply]
  rw [hProjection, inner_sub_right, real_inner_smul_right, hStandard,
    real_inner_comm (p : E5) (EuclideanSpace.single i (1 : ℝ))]
  change _ - radialCoordinate p j * radialCoordinate p i = _
  rw [mul_comm (radialCoordinate p j) (radialCoordinate p i)]

run_cmd recordBoundary "ROUND_GRAM_END"

private def projectedCovector (p : S4) (i : Fin 5) : Tangent p →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (S4RoundWedgeMetricVolume.roundTangentBilinForm p (projectedDirection p i))

private theorem projectedCovector_apply (p : S4) (i : Fin 5) (v : Tangent p) :
    projectedCovector p i v = S4StereographicMetric.roundInner p (projectedDirection p i) v :=
  (S4RoundWedgeMetricVolume.roundWedgeMetricVolume_exact p).1 (projectedDirection p i) v

private def jetDecoder (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] (p : S4) :
    (Fin 5 → F) →ₗ[ℝ] (Tangent p →L[ℝ] F) where
  toFun y := ∑ i : Fin 5, (projectedCovector p i).smulRight (y i)
  map_add' y z := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [add_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' a y := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [RingHom.id_apply, smul_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => smul_comm (projectedCovector p i v) a (y i))

private theorem jetDecoder_apply (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : S4) (y : Fin 5 → F) (v : Tangent p) :
    jetDecoder F p y v =
      ∑ i : Fin 5, S4StereographicMetric.roundInner p (projectedDirection p i) v • y i := by
  change (∑ i : Fin 5, (projectedCovector p i).smulRight (y i)) v = _
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    projectedCovector_apply]

run_cmd recordBoundary "DECODER_CONSTRUCTION_END"


theorem round_projected_jet_coordinates :
    ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
      (p : S4StereographicMetric.S4),
      let tangent := TangentSpace (𝓡 4) p;
      let X := fun j : Fin 5 =>
        S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single j (1 : ℝ));
      let c := fun j : Fin 5 =>
        inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single j (1 : ℝ));
      (∑ j : Fin 5, (c j) ^ 2) = 1 ∧
      (∀ i j : Fin 5,
        S4StereographicMetric.roundInner p (X i) (X j) =
          (if i = j then 1 else 0) - c i * c j) ∧
      ∃ decode : (Fin 5 → F) →ₗ[ℝ] (tangent →L[ℝ] F),
        (∀ (y : Fin 5 → F) (u : tangent),
          decode y u = ∑ j : Fin 5, S4StereographicMetric.roundInner p (X j) u • y j) ∧
        (∀ L : tangent →L[ℝ] F,
          (∑ j : Fin 5, c j • L (X j)) = 0 ∧
          decode (fun j : Fin 5 => L (X j)) = L) ∧
        (∀ (y : Fin 5 → F) (j : Fin 5),
          decode y (X j) = y j - c j • (∑ i : Fin 5, c i • y i)) ∧
        (∀ y : Fin 5 → F,
          (∀ j : Fin 5, decode y (X j) = y j) ↔ (∑ i : Fin 5, c i • y i) = 0) ∧
        (∀ (L : tangent →L[ℝ] F)
          (b : Basis (Fin 4) ℝ tangent),
          (∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) =
            if i = j then 1 else 0) →
          (∑ i : Fin 5, ‖L (X i)‖ ^ 2) = ∑ j : Fin 4, ‖L (b j)‖ ^ 2) := by
  intro F _ _ _ _ p
  have hFrame := S4ProjectedCoordinateCovariantDerivative.projectedCoordinates_radial_and_parseval p
  have hRadial : (∑ i : Fin 5, radialCoordinate p i • projectedDirection p i) = 0 := hFrame.1
  have hEncodeRadial (L : Tangent p →L[ℝ] F) :
      (∑ i : Fin 5, radialCoordinate p i • L (projectedDirection p i)) = 0 := by
    simpa only [map_sum, map_smul, map_zero] using congrArg (fun v : Tangent p => L v) hRadial
  have hReconstruct (L : Tangent p →L[ℝ] F) :
      jetDecoder F p (fun i => L (projectedDirection p i)) = L := by
    apply ContinuousLinearMap.ext
    intro v
    rw [jetDecoder_apply]
    simpa only [map_sum, map_smul] using congrArg (fun w : Tangent p => L w) (hFrame.2 v)
  have hEvaluate (y : Fin 5 → F) (j : Fin 5) :
      jetDecoder F p y (projectedDirection p j) =
        y j - radialCoordinate p j • (∑ i : Fin 5, radialCoordinate p i • y i) := by
    rw [jetDecoder_apply]
    simp_rw [projectedDirection_gram, sub_smul, mul_smul]
    rw [Finset.sum_sub_distrib]
    have hDiagonal : (∑ i : Fin 5, (if i = j then (1 : ℝ) else 0) • y i) = y j := by
      simp [ite_smul]
    have hCross :
        (∑ i : Fin 5, radialCoordinate p i • radialCoordinate p j • y i) =
          radialCoordinate p j • (∑ i : Fin 5, radialCoordinate p i • y i) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl (fun i _ => smul_comm _ _ _)
    rw [hDiagonal, hCross]
  refine ⟨radialCoordinate_norm_sq p, projectedDirection_gram p, jetDecoder F p,
    jetDecoder_apply F p, fun L => ⟨hEncodeRadial L, hReconstruct L⟩, hEvaluate, ?_, ?_⟩
  · intro y
    constructor
    · intro h
      simpa only [h] using hEncodeRadial (jetDecoder F p y)
    · intro h j
      rw [hEvaluate, h, smul_zero, sub_zero]
  · intro L b hb
    exact S4RoundJetEnergyTrace.round_jet_energy_trace F p L b hb

run_cmd recordBoundary "JET_COORDINATE_GEOMETRY_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4RoundJetCoordinates

