import P040SigmaNormalBoxPositiveClass
import P040SigmaCubeCoefficient

/-! Exact positive two-dimensional base-class readback of the same
normal-first box. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
open Set Function Filter CategoryTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
open DG01 DG01.RationalCap DG07 PD04

def baseScaleDerivative (r : ℝ) : V 2 →L[ℝ] V 2 := r • ContinuousLinearMap.id ℝ (V 2)

theorem baseScaleDerivative_det_pos (r : ℝ) (hr : 0 < r) : 0 < (baseScaleDerivative r).det := by
  change 0 < LinearMap.det (r • LinearMap.id)
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
  exact pow_pos hr _

def baseScaleLinear (r : ℝ) (hr : 0 < r) : V 2 ≃L[ℝ] V 2 :=
  (baseScaleDerivative r).toContinuousLinearEquivOfDetNeZero (ne_of_gt (baseScaleDerivative_det_pos r hr))

theorem baseScaleLinear_coe (r : ℝ) (hr : 0 < r) :
    (baseScaleLinear r hr).toContinuousLinearMap = baseScaleDerivative r :=
  ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _

theorem baseScaleLinear_read (r : ℝ) (hr : 0 < r) (v : V 2) : baseScaleLinear r hr v = r • v := by
  change (baseScaleLinear r hr).toContinuousLinearMap v = _
  rw [baseScaleLinear_coe]
  rfl

variable (Y : TopCat.{0}) [T2Space Y]
variable (e : Y → OpenPartialHomeomorph Y (V 2)) (ec : ∀ p, p ∈ (e p).source)
variable {T : Set (Y × Y)} (G : NormalBoxGeometry Y e T)

theorem normalBoxBase_original_positive2 (p : Y) :
    P040DG11.Coefficient.supportMap coeff 2 ({(0:V 2)} : Set (V 2)) ({p} : Set Y)
      (normalBoxBaseMap Y e G p) (normalBoxBaseMap_off_zero Y e G p) modelTwoCubeClass =
      PD05.primitivePointOrientation 2 literalPlaneTwo e ec p := by
  rw [←literalPlane_rational_model]
  obtain ⟨U,hU,ho,h0⟩ := mem_nhds_iff.mp clamped2_eventually_id
  apply P040DG11.positive_parametrization_rational 2 (by simp [V]) e ec p
    (normalBoxBaseMap Y e G p) (normalBoxBaseMap_off_zero Y e G p) U ho h0
    (fun v _ => (e p).map_target (show normalCoordinate Y e p (G.radius p) v ∈ (e p).target from by
      simpa [boxBaseCoordinate,normalCoordinate] using G.base_inside p 1 v))
    (baseScaleLinear (G.radius p) (G.radius_pos p)) _ _
  · change 0 < (baseScaleLinear (G.radius p) (G.radius_pos p)).toContinuousLinearMap.det
    rw [baseScaleLinear_coe]
    exact baseScaleDerivative_det_pos _ (G.radius_pos p)
  · intro v hv
    have hi : normalCoordinate Y e p (G.radius p) v ∈ (e p).target := by
      simpa [boxBaseCoordinate,normalCoordinate] using G.base_inside p 1 v
    have hc : e p (normalBoxBaseMap Y e G p v) = normalCoordinate Y e p (G.radius p) v :=
      (e p).right_inv hi
    rw [hc,baseScaleLinear_read]
    change e p p + G.radius p • clamped2 v - e p p = _
    rw [hU hv]
    abel

#print axioms normalBoxBase_original_positive2
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaModel
