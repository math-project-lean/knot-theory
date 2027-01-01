import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualFourSignedPointOverlap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04NativeSignedTransportAtPoint
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05 GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local notation "M" => ActualAuxiliaryDouble x d n hn
local notation "E" => RawDoubleCoords
local notation "sg" => actualDoubleGeneratorCalibration x d n hn
theorem signedSameGeneratorClocks (Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (M) (E))
    (A : ChartedSpace (E) (M)) (laws : ProducedGeneratorOrientationLaws x d n hn Gen A)
    (i j : ActualDoubleGenerator x d n hn) (p : M) (hi : p ∈ (Gen i).source) (hj : p ∈ (Gen j).source) :
    let fi := signedNativePointChart (Gen i) (sg i (Gen i p)) (laws.2.1 _ _)
    let fj := signedNativePointChart (Gen j) (sg j (Gen j p)) (laws.2.1 _ _)
    let e := convertChartModel tangentNormalSplit4.symm fi
    let f := convertChartModel tangentNormalSplit4.symm fj
    DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p) ∧ 0 < (fderiv ℝ (actualRelativeChartOverlap e f) (e p)).det := by
  let a := sg i (Gen i p)
  let b := sg j (Gen j p)
  let R := actualPointOrientationCorrectionIso a (laws.2.1 _ _)
  let S := actualPointOrientationCorrectionIso b (laws.2.1 _ _)
  let c := signedNativePointChart (Gen i) a (laws.2.1 _ _)
  let k := signedNativePointChart (Gen j) b (laws.2.1 _ _)
  let H := actualRelativeChartOverlap (Gen i) (Gen j)
  have pos := laws.2.2.2 i j (Gen i p) ⟨(Gen i).map_source hi,by change (Gen i).symm (Gen i p) ∈ (Gen j).source;rw [(Gen i).left_inv hi];exact hj⟩
  have det : 0<b * (fderiv ℝ H (Gen i p)).det * a := by
    change 0 < sg j (Gen j p) * (fderiv ℝ (fun v : (E) => Gen j ((Gen i).symm v)) (Gen i p)).toLinearMap.det * sg i (Gen i p)
    simpa only [(Gen i).left_inv hi] using pos
  have di : DifferentiableAt ℝ H (Gen i p) := by
    by_contra no;rw [fderiv_zero_of_not_differentiableAt no] at det;simp [ContinuousLinearMap.det] at det
  have at' : R.symm (c p) = Gen i p := R.symm_apply_apply _
  have di' : DifferentiableAt ℝ H (R.symm (c p)) := at'.symm ▸ di
  have dk : DifferentiableAt ℝ (actualRelativeChartOverlap c k) (c p) :=
    S.differentiableAt.comp _ (di'.comp _ R.symm.differentiableAt)
  have rc : 0<(fderiv ℝ R (Gen i p)).det*a := by
    change 0 < (fderiv ℝ (R.toContinuousLinearMap : (E) → (E)) (Gen i p)).det*a
    rw [R.toContinuousLinearMap.hasFDerivAt.fderiv];exact actualPointOrientationCorrection_det_pos a (laws.2.1 _ _)
  exact actual_double_cube_overlap_positive x d n hn Gen A laws i j p hi hj c ⟨hi,trivial⟩ R (fun _ => rfl) R.differentiableAt di rc dk
#print axioms signedSameGeneratorClocks
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
