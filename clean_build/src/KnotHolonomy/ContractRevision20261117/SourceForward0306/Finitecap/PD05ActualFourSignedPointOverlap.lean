import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualOrientedPointChart
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05GC01ActualSignedOverlapConsumer
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05OriginalFourPhysicalLeafReadback
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open GC01 PD04
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualAuxiliaryDouble x d n hn
local notation "sgn" => actualDoubleGeneratorCalibration x d n hn

/-- The determinant seen by the original Euclidean four-cube is the signed
GC01 determinant, in the same normal/tangential splitting. -/
theorem actual_double_cube_overlap_positive
    (G : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (M) RawDoubleCoords)
    (A : ChartedSpace RawDoubleCoords (M)) (laws : ProducedGeneratorOrientationLaws x d n hn G A)
    (i j : ActualDoubleGenerator x d n hn) (p : M)
    (hi : p ∈ (G i).source) (hj : p ∈ (G j).source)
    (c : OpenPartialHomeomorph (M) RawDoubleCoords) (hc : p ∈ c.source)
    (u : RawDoubleCoords → RawDoubleCoords) (hu : ∀ q, c q = u (G i q))
    (du : DifferentiableAt ℝ u (G i p))
    (di : DifferentiableAt ℝ (actualRelativeChartOverlap (G i) (G j)) (G i p))
    (pu : 0 < (fderiv ℝ u (G i p)).det * sgn i (G i p))
    (dh : let k := signedNativePointChart (G j) (sgn j (G j p)) (laws.2.1 j _)
      DifferentiableAt ℝ (actualRelativeChartOverlap c k) (c p)) :
    let k := signedNativePointChart (G j) (sgn j (G j p)) (laws.2.1 j _)
    let e := convertChartModel tangentNormalSplit4.symm c
    let f := convertChartModel tangentNormalSplit4.symm k
    DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p) ∧
      0 < (fderiv ℝ (actualRelativeChartOverlap e f) (e p)).det := by
  let β := sgn j (G j p)
  let R := actualPointOrientationCorrectionIso β (laws.2.1 j _)
  let k := signedNativePointChart (G j) β (laws.2.1 j _)
  have hkp : p ∈ k.source := ⟨hj,trivial⟩
  have kd : ∀ q, k q = R (G j q) := fun _ => rfl
  have Pr : 0 < (fderiv ℝ R (G j p)).det * β := by
    change 0 < (fderiv ℝ (R.toContinuousLinearMap : RawDoubleCoords → RawDoubleCoords) (G j p)).det * β
    rw [R.toContinuousLinearMap.hasFDerivAt.fderiv]
    exact actualPointOrientationCorrection_det_pos β (laws.2.1 j _)
  have dk : DifferentiableAt ℝ (actualRelativeChartOverlap c k) (c p) := dh
  have pdet := actual_double_corrected_overlap_positive x d n hn G A laws i j p hi hj c k hc hkp
    u R hu kd du R.toContinuousLinearMap.differentiableAt di dk pu Pr
  have e := convertChartModel_overlap_det tangentNormalSplit4.symm c k p dk
  exact ⟨e.1,e.2.symm ▸ pdet⟩

#print axioms actual_double_cube_overlap_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
