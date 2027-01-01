import EndFrameNorm
import AntiDualRows
import TimeBandMeasure
import KnotHolonomy.ContractRevision20261021.ActualProductEndTargetNormalization
import KnotHolonomy.ContractRevision20261021.ActualRegularCurvatureEnergy
import KnotHolonomy.ContractRevision20261029.ActualWeakEndElectricL2

/-! The full ordered tensor norm on each physical end is exactly twice
the electric norm, for the *same* value of the regular curvature. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Set Function MeasureTheory Manifold Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace Knot036.Bands
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261020
open NativeEndPhysicalInverse NativeProductEndSmoothOneForm NativeProductEndElectricForm
open NativeProductEndTangentBasis NativeOriginalProductEndASDRows
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualProductEndTargetNormalization
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open KnotHolonomy.ContractRevision20261021.ActualRegularCurvatureEnergy
open KnotHolonomy.ContractRevision20261029.ActualWeakEndProductEnergy
open KnotHolonomy.ContractRevision20261029.ActualWeakEndElectricL2

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
  (z0 : Circle) (side : Bool)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem anti_dual_readout (p : NativeEndProduct K side) (ht : 1 < p.2.val)
    (hs : ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (actualRegularCurvature S hS u)
      (nativeProductEndPoint S.completion side p) = 0) :
    actualWeakCurvatureNorm S hS u (nativeProductEndPoint S.completion side p) =
      2 * ‖actualWeakEndElectricCoordinates S hS u z0 side p‖ := by
  let w : UnitS3 × Completion.PositiveTime := (p.1.val,p.2)
  have hp : openEndMap side w ∉ Set.range (Completion.surfaceMap d) :=
    (nativeProductEndPoint S.completion side p).property
  let F := actualRegularCurvature S hS u
  let q := endPoint S.completion side w hp
  let e := actualProductEndFrame S.completion nu z0 side w hp
  have hrow := actualProductEndASD_curvature_row S hS F z0 side w hp ht hs
  have hordered := anti_dual_rows (F q) e _
    (actualProductEndOrientationSign_abs S.completion nu z0 side w hp) hrow
  have hread : ‖actualWeakEndElectricCoordinates S hS u z0 side p‖ ^ 2 =
      ∑ i : Fin 3, ‖F q ![e 0, e i.succ]‖ ^ 2 := by
    rw [actualWeakEndElectricCoordinates_norm_sq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact congrArg (fun r : ℝ => r ^ 2)
      (nativeProductEndElectricForm_frame_norm S.bundle F nu z0 side w hp i)
  have he : actualWeakCurvatureNorm S hS u (nativeProductEndPoint S.completion side p) ^ 2 =
      (2 * ‖actualWeakEndElectricCoordinates S hS u z0 side p‖) ^ 2 := by
    rw [mul_pow,hread,show (2:ℝ)^2 = 4 by norm_num]
    unfold actualWeakCurvatureNorm
    rw [KnotHolonomy.ContractRevision20261021.ActualCurvaturePointwiseBound.nativeTensorCoefficient_norm_eq_original]
    exact (end_frame_norm S hS F z0 side w hp ht).trans hordered
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _))).mp he

#print axioms anti_dual_readout
end Knot036.Bands
end
