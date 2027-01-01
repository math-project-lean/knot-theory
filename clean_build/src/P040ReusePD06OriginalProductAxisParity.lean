-- Original retained source proof, rechecked on fixed V001; import paths and warning policy only adapted.
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05PositiveLinearLocalDegree
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04OriginalEightCubePrimitive
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06OriginalNormalFirstParity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open GC01 GC02 GC11 PD04
def joinNativePlanes : (V 4 × V 4) ≃L[ℝ] V 8 := (((Eucl 4).symm.prodCongr (Eucl 4).symm).trans eightCoordinates).trans (Eucl 8)
def timeFirstDoubleEight : (DoubleCoordinates × DoubleCoordinates) ≃L[ℝ] V 8 :=
  (tangentNormalSplit4.symm.prodCongr tangentNormalSplit4.symm).trans joinNativePlanes
def productTimeParity : V 8 ≃L[ℝ] V 8 :=
  joinNativePlanes.symm.trans ((normalFirstToLast.prodCongr normalFirstToLast).trans joinNativePlanes)
theorem productTimeParity_det : productTimeParity.toContinuousLinearMap.det = 1 := by
  let A := normalFirstToLast.toContinuousLinearMap.prodMap normalFirstToLast.toContinuousLinearMap
  have h := LinearMap.det_conj A.toLinearMap joinNativePlanes.toLinearEquiv
  change productTimeParity.toContinuousLinearMap.det = A.det at h
  rw [h]
  change LinearMap.det (normalFirstToLast.toContinuousLinearMap.toLinearMap.prodMap normalFirstToLast.toContinuousLinearMap.toLinearMap) = 1
  rw [LinearMap.det_prodMap]
  change normalFirstToLast.toContinuousLinearMap.det * normalFirstToLast.toContinuousLinearMap.det = 1
  rw [normalFirstToLast_det];norm_num
theorem productTimeParity_preserves_original_axes (z : DoubleCoordinates × DoubleCoordinates) :
    productTimeParity (timeFirstDoubleEight z) = nativeDoubleEight z := by
  change joinNativePlanes ((normalFirstToLast.prodCongr normalFirstToLast) (joinNativePlanes.symm (joinNativePlanes (tangentNormalSplit4.symm z.1,tangentNormalSplit4.symm z.2)))) = _
  rw [joinNativePlanes.symm_apply_apply]
  change joinNativePlanes (nativeDoubleFour (tangentNormalSplit4 (tangentNormalSplit4.symm z.1)),nativeDoubleFour (tangentNormalSplit4 (tangentNormalSplit4.symm z.2))) = _
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  change Eucl 8 (eightCoordinates ((Eucl 4).symm (Eucl 4 (rawDoubleToFour z.1)),(Eucl 4).symm (Eucl 4 (rawDoubleToFour z.2)))) = _
  simp only [ContinuousLinearEquiv.symm_apply_apply];rfl
open DifferentialGeometry.Topology
theorem productChange_positive_eight_cube :
    integralRelativeHomologyMap 8 (productTimeParity : C(V 8,V 8)) (PD05.linearPreservesPuncture productTimeParity) literalEightClass = literalEightClass := by
  have pos : 0 < LinearMap.det productTimeParity.toLinearMap := by
    change 0 < productTimeParity.toContinuousLinearMap.det
    rw [productTimeParity_det];norm_num
  exact LinearMap.congr_fun (PD05.positive_linear_local_degree productTimeParity pos 8 (by simp [V])) literalEightClass
theorem factorChange_negative_four_cube :
    integralRelativeHomologyMap 4 (normalFirstToLast : C(V 4,V 4)) (PD05.linearPreservesPuncture normalFirstToLast) literalFourClass = -literalFourClass := by
  have h := integralRelativeHomologyMap_linearEquiv_eq_det_sign normalFirstToLast
  have hd : Module.finrank ℝ (V 4) = 4 := by simp [V]
  rw [hd] at h
  have neg : LinearMap.det normalFirstToLast.toLinearMap < 0 := by
    change normalFirstToLast.toContinuousLinearMap.det < 0
    rw [normalFirstToLast_det];norm_num
  rw [sign_neg neg] at h
  simpa using LinearMap.congr_fun h literalFourClass
/-- Independent factors; no same-chart or common-center condition. -/
theorem two_distinct_physical_charts {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X DoubleCoordinates) (f : OpenPartialHomeomorph Y DoubleCoordinates) (x : X) (y : Y) :
    productTimeParity (timeFirstDoubleEight (e x,f y)) = nativeDoubleEight (e x,f y) :=
  productTimeParity_preserves_original_axes _
#print axioms productChange_positive_eight_cube
#print axioms factorChange_negative_four_cube
#print axioms two_distinct_physical_charts
#print axioms productTimeParity_det
#print axioms productTimeParity_preserves_original_axes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
