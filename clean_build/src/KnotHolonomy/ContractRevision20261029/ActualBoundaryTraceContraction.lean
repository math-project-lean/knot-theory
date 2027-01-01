import KnotHolonomy.ContractRevision20261029.ActualBoundaryRaisedCoordinates
import KnotHolonomy.ContractRevision20261020.NativeMetricTraceBasis

/-! Trace in the SAME original patched-cone orthonormal frame equals
contraction by the SAME original inverse coordinate Gram. This only uses
actual frame expansion and original sharp; no tensor derivative or new
operator is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualBoundaryTraceContraction
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualBoundaryCoordinateConnection ActualBoundaryRaisedCoordinates

variable (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)

include hnu in
theorem actualBoundaryRaisedGram_frame_sum (p : Complement K) (i j : Fin 3) :
    actualBoundaryRaisedGram K nu z₀ p i j = ∑ s : Fin 3,
      nativeCoordinateCovector K z₀ p i (patchedConeFrame K nu z₀ p s) *
      nativeCoordinateCovector K z₀ p j (patchedConeFrame K nu z₀ p s) := by
  change nativeCoordinateCovector K z₀ p i (nativeConeRaisedCoordinate K nu z₀ p j) = _
  rw [nativeConeRaisedCoordinate_eq_frameSum K hnu z₀ p j]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro s _
  ring

include hnu in
/-- Applies to the original physical first tensor after the actual spatial
pullback, with its original ordered tensor convention unchanged. -/
theorem actualBoundaryTwoTensor_trace_coordinate
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (p : Complement K)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 3) p) W) :
    (∑ s : Fin 3, T ![patchedConeFrame K nu z₀ p s,patchedConeFrame K nu z₀ p s]) =
      ∑ i : Fin 3, ∑ j : Fin 3, actualBoundaryRaisedGram K nu z₀ p i j •
        T ![actualBoundaryCoordinateField K z₀ i p,actualBoundaryCoordinateField K z₀ j p] := by
  let P : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i s => nativeCoordinateCovector K z₀ p i (patchedConeFrame K nu z₀ p s)
  have hframe (s : Fin 3) : patchedConeFrame K nu z₀ p s =
      ∑ i : Fin 3, P i s • actualBoundaryCoordinateField K z₀ i p :=
    (actualBoundaryCoordinate_expansion K z₀ p _).symm
  have hP (i j : Fin 3) : (∑ s : Fin 3, P i s * P j s) = actualBoundaryRaisedGram K nu z₀ p i j :=
    (actualBoundaryRaisedGram_frame_sum K hnu z₀ p i j).symm
  calc
    _ = ∑ s : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        (P i s * P j s) • T ![actualBoundaryCoordinateField K z₀ i p,actualBoundaryCoordinateField K z₀ j p] := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hframe]
      simp only [actualTwoTensor_sum_left,actualTwoTensor_sum_right,
        actualTwoTensor_smul_left,actualTwoTensor_smul_right,Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm]
    _ = ∑ i : Fin 3, ∑ j : Fin 3, (∑ s : Fin 3, P i s * P j s) •
        T ![actualBoundaryCoordinateField K z₀ i p,actualBoundaryCoordinateField K z₀ j p] := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    _ = _ := by simp only [hP]

#print axioms actualBoundaryTwoTensor_trace_coordinate
end KnotHolonomy.ContractRevision20261029.ActualBoundaryTraceContraction
end
