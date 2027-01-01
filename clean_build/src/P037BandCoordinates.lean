import P037SignedBandMetric
import P037OutgoingSignedChartOrientation
import P037CalibratedFieldTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandCoordinates
open P037OpenPartial P037BandPoints P037MetricGluing P037BandMaps P037NativeAtlas
open P037OutgoingCalibration P037Matching P037Hodge
open Geometry.GG41Product Geometry.GG41ProductMeasure Geometry.GG41Original
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open KnotHolonomy.Dots.SharedGeometry

private theorem reflectedDerivative_coordinates (v : E4) :
    originalProductCoordinates (reflectedDerivative v) =
      ((originalProductCoordinates v).1,-(originalProductCoordinates v).2) :=
  originalProductCoordinates.apply_symm_apply _

private theorem reflectedDerivative_inverse (v : E4) : reflectedDerivative (reflectedDerivative v)=v := by
  apply originalProductCoordinates.injective
  rw [reflectedDerivative_coordinates,reflectedDerivative_coordinates]
  simp

def tangentReflection : E4 ≃L[ℝ] E4 where
  toLinearEquiv := {
    toFun := reflectedDerivative
    invFun := reflectedDerivative
    left_inv := reflectedDerivative_inverse
    right_inv := reflectedDerivative_inverse
    map_add' := reflectedDerivative.map_add
    map_smul' := reflectedDerivative.map_smul }
  continuous_toFun := reflectedDerivative.continuous
  continuous_invFun := reflectedDerivative.continuous

theorem tangentReflection_actual (z : E4) :
    tangentReflection.toContinuousLinearMap = fderiv ℝ (reflectedCoordinate 2) z :=
  (reflectedCoordinate_hasFDerivAt 2 z).fderiv.symm

theorem tangentReflection_det : tangentReflection.toLinearMap.det = -1 := reflectedDerivative_det

variable {Y E H : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [ChartedSpace H Y] (I : ModelWithCorners ℝ E H) [IsManifold I ∞ Y]
  (e : PartialDiffeomorph I 𝓘(ℝ,BoundaryCoord) Y BoundaryCoord ∞)
  (γ : ℝ) (hγ : 0 < γ) (a : ℝ)
local notation "J" => I.prod 𝓘(ℝ,ℝ)

def cylinderChart (a : ℝ) : PartialDiffeomorph J 𝓘(ℝ,E4) (Y × ℝ) E4 ∞ :=
  recoordinateChart J originalProductCoordinates.symm
    (chartNativeDiffeomorph I e.toOpenPartialHomeomorph e.contMDiffOn_toFun e.contMDiffOn_invFun a)

def signedChart : PartialDiffeomorph J 𝓘(ℝ,E4) (Y × gg40SignedTailTime γ) E4 ∞ :=
  (productOpenInclusion I (gg40SignedTailTime γ) (signedNonempty γ hγ)).trans (cylinderChart I e a)

def transition : PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) E4 E4 ∞ :=
  ((signedChart I e γ hγ a).symm.trans (signedBandToCylinder I γ hγ)).trans (cylinderChart I e (-a))

theorem signedChart_value (q : Y × gg40SignedTailTime γ) :
    signedChart I e γ hγ a q = originalProductCoordinates.symm (e q.1,q.2.val+a) := rfl

theorem cylinderChart_value (q : Y × ℝ) :
    cylinderChart I e a q = originalProductCoordinates.symm (e q.1,q.2+a) := rfl

theorem transition_value (z : E4) (hz : z ∈ (transition I e γ hγ a).source) :
    transition I e γ hγ a z = reflectedCoordinate 2 z := by
  let f := signedChart I e γ hγ a
  let q := f.symm z
  have hq : q ∈ (signedBandToCylinder I γ hγ).source := hz.1.2
  have hf : f q = z := f.right_inv hz.1.1
  change cylinderChart I e (-a) (signedBandToCylinder I γ hγ q) = _
  rw [signedBandToCylinder_value I γ hγ q hq,cylinderChart_value,←hf,signedChart_value]
  apply originalProductCoordinates.injective
  rw [ContinuousLinearEquiv.apply_symm_apply,reflectedCoordinate_coordinates,
    ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · rfl
  · dsimp
    ring

theorem transition_derivative (z : E4) (hz : z ∈ (transition I e γ hγ a).source) :
    fderiv ℝ (transition I e γ hγ a) z = tangentReflection.toContinuousLinearMap := by
  have he : (transition I e γ hγ a : E4 → E4) =ᶠ[𝓝 z] reflectedCoordinate 2 := by
    filter_upwards [(transition I e γ hγ a).open_source.mem_nhds hz] with w hw
    exact transition_value I e γ hγ a w hw
  exact he.fderiv_eq.trans (tangentReflection_actual z).symm

theorem transition_metric (g : Y → E →L[ℝ] E →L[ℝ] ℝ)
    (z : E4) (hz : z ∈ (transition I e γ hγ a).source) (v w : E4) :
    chartTensor J (fun p : Y × ℝ => realProductForm (g p.1)) (cylinderChart I e (-a))
      (reflectedCoordinate 2 z) (tangentReflection v) (tangentReflection w) =
    chartTensor J (fun p : Y × gg40SignedTailTime γ => realProductForm (g p.1))
      (signedChart I e γ hγ a) z v w := by
  have h := signedBand_chart_metric I γ hγ g (signedChart I e γ hγ a) (cylinderChart I e (-a)) z hz v w
  change chartTensor J _ (cylinderChart I e (-a)) (transition I e γ hγ a z)
    (fderiv ℝ (transition I e γ hγ a) z v) (fderiv ℝ (transition I e γ hγ a) z w) = _ at h
  rw [transition_value I e γ hγ a z hz,transition_derivative I e γ hγ a z hz] at h
  exact h

theorem transition_calibrated (ε : BoundaryCoord → ℝ) (hε : ∀ u, ε u ^ 2=1) (z : E4) :
    0 < ε (originalProductCoordinates (reflectedCoordinate 2 z)).1 *
      tangentReflection.toLinearMap.det * (-ε (originalProductCoordinates z).1) := by
  rw [reflectedCoordinate_coordinates,tangentReflection_det]
  have h := hε (originalProductCoordinates z).1
  nlinarith

#print axioms tangentReflection_actual
#print axioms transition_value
#print axioms transition_derivative
#print axioms transition_metric
#print axioms transition_calibrated
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandCoordinates
