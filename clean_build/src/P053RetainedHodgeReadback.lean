import P053RetainedHodgeData
import P053RetainedDensityReadback
import GeometryNativeHodge

/-! Exact signed coefficient readback for the actual retained full-axis Hodge.
The smooth orthonormal frame is positively oriented, while the original
ambient orientation sign stays in the six-slot Hodge formula. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped ContDiff Topology BigOperators Matrix Manifold
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets P026Hodge P038Geometry P030ExactHodge
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalFullCoverOrientation NativeNormalCoverHodge
open NativeNormalCoverMetricGram NativeNormalCoverSignedDensity
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
open KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
namespace P053.RetainedHodge
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
local instance readbackColourNorm : NormedAddCommGroup AdjointModel := inferInstance
local instance readbackColourInner : InnerProductSpace ℝ AdjointModel := inferInstance
local instance readbackColourSpace : NormedSpace ℝ AdjointModel :=
  (inferInstance : InnerProductSpace ℝ AdjointModel).toNormedSpace
local instance readbackFormNorm : NormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedAddCommGroup
local instance readbackFormSeminorm : SeminormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  readbackFormNorm.toSeminormedAddCommGroup
local instance : NormedSpace ℝ (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedSpace

def sign (i : OriginalNativeChart S) (z : NativeE 4) : ℝ :=
  match i with
  | .inl p => actualNormalFullCoverOrientationSign S.completion n (S.atlas.charts p).chart z
  | .inr a => regularSign S a z

theorem sign_square (i : OriginalNativeChart S) (z : NativeE 4) : (sign S i z)^2 = 1 := by
  cases i with
  | inl p => exact actualNormalFullCoverOrientationSign_sq S.completion n (S.atlas.charts p).chart z
  | inr a => exact regularSign_square S a z

theorem singularCoefficients_inverseGram (p : Completion.Surface d)
    (z : NativeE 4) (c : Fin 6 → AdjointModel) :
    (fun k => ∑ l : Fin 6, actualNormalCoverHodgeCoefficient S p z k l • c l) =
      sign S (.inl p) z • inverseGramHodge
        (actualCoverMetricGram n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p) z) c := by
  funext k
  simp only [sign,actualNormalCoverHodgeCoefficient,actualNormalCoverSignedDensity,
    inverseGramHodge,actualTwoFormCoefficientHodge,actualTwoFormCoefficientPullback,
    Pi.smul_apply,Finset.smul_sum,mul_smul]

theorem metricGram_agrees (b : Module.Basis (Fin 4) ℝ (NativeE 4))
    (g : NativeE 4 →L[ℝ] NativeE 4 →L[ℝ] ℝ) :
    P026Hodge.metricGram b g =
      KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram.metricGram b g := by
  ext j k
  simp only [P026Hodge.metricGram, LinearMap.BilinForm.toMatrix_apply,
    ContinuousLinearMap.toBilinForm_apply,
    KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram.metricGram]

theorem hodge_coefficients (i : OriginalNativeChart S) (z : NativeE 4)
    (T : P053CalibratedHodge.FourForm AdjointModel) :
    actualTwoFormFrameCoefficient ((hodgeTwo S hS).star i z T) P053CalibratedHodge.e4 =
      sign S i z • inverseGramHodge
        (P026Hodge.metricGram P053CalibratedHodge.e4 ((originalNativeMetric S hS).tensor i z))
        (actualTwoFormFrameCoefficient T P053CalibratedHodge.e4) := by
  cases i with
  | inl p =>
      change I07OriginalFullCoverHodge.coefficients AdjointModel
        (I07OriginalFullCoverHodge.star S p AdjointModel z T) = _
      rw [I07OriginalFullCoverHodge.coefficients_star]
      have hg : P026Hodge.metricGram P053CalibratedHodge.e4
          ((originalNativeMetric S hS).tensor (.inl p) z) =
          actualCoverMetricGram n (S.metricData.surfaceMetrics p)
            (S.metricData.normalConnections p) z := by
        rw [metricGram_agrees]
        exact RetainedMeasure.singular_metricGram S hS p z
      rw [hg]
      exact singularCoefficients_inverseGram S p z _
  | inr a =>
      change regularSign S a z • actualTwoFormFrameCoefficient
        (RetainedMetricStar.positiveStar S hS (.inr a) z T) P053CalibratedHodge.e4 = _
      rw [RetainedMetricStar.positiveStar_coefficients,metricGram_agrees]
      rfl

theorem hodge_mappedBasis (i : OriginalNativeChart S) (z : NativeE 4)
    (f : NativeE 4 ≃L[ℝ] NativeE 4)
    (hf : 0 < (baseMatrix P053CalibratedHodge.e4 f).det)
    (T : P053CalibratedHodge.FourForm AdjointModel) :
    actualTwoFormFrameCoefficient ((hodgeTwo S hS).star i z T)
        (P053CalibratedHodge.e4.map f.toLinearEquiv) =
      sign S i z • inverseGramHodge
        (P026Hodge.metricGram (P053CalibratedHodge.e4.map f.toLinearEquiv)
          ((originalNativeMetric S hS).tensor i z))
        (actualTwoFormFrameCoefficient T (P053CalibratedHodge.e4.map f.toLinearEquiv)) := by
  let g0 : NativeE 4 →L[ℝ] NativeE 4 →L[ℝ] ℝ := (originalNativeMetric S hS).tensor i z
  let Tstar : P053CalibratedHodge.FourForm AdjointModel := (hodgeTwo S hS).star i z T
  have hm := hodgeCoefficients_mappedBasis P053CalibratedHodge.e4 f Tstar
  have hc : actualTwoFormFrameCoefficient Tstar P053CalibratedHodge.e4 =
      sign S i z • inverseGramHodge (P026Hodge.metricGram P053CalibratedHodge.e4 g0)
        (actualTwoFormFrameCoefficient T P053CalibratedHodge.e4) := hodge_coefficients S hS i z T
  refine hm.trans ((congrArg (actualTwoFormCoefficientPullback (baseMatrix P053CalibratedHodge.e4 f)) hc).trans ?_)
  have hs := actualTwoFormCoefficientPullback_smul (baseMatrix P053CalibratedHodge.e4 f)
    (sign S i z) (inverseGramHodge (P026Hodge.metricGram P053CalibratedHodge.e4 g0)
      (actualTwoFormFrameCoefficient T P053CalibratedHodge.e4))
  have hi := inverseGramHodge_pullback (baseMatrix P053CalibratedHodge.e4 f)
    (P026Hodge.metricGram (P053CalibratedHodge.e4.map f.toLinearEquiv) g0)
    (P026Hodge.metricGram P053CalibratedHodge.e4 g0) hf
    (hodgeGram_mappedBasis P053CalibratedHodge.e4 f g0)
    (actualTwoFormFrameCoefficient T P053CalibratedHodge.e4)
  exact hs.trans (congrArg (fun c : Fin 6 → AdjointModel => sign S i z • c)
    (hi.trans (congrArg (inverseGramHodge
      (P026Hodge.metricGram (P053CalibratedHodge.e4.map f.toLinearEquiv) g0))
      (hodgeCoefficients_mappedBasis P053CalibratedHodge.e4 f T).symm)))

theorem hodge_smoothFrame (i : OriginalNativeChart S) (z : NativeE 4)
    (hz : z ∈ originalNativeDomain S i) (T : P053CalibratedHodge.FourForm AdjointModel) :
    actualTwoFormFrameCoefficient ((hodgeTwo S hS).star i z T)
      (actualTangentBasis (originalNativeMetric S hS) i z) =
      sign S i z • actualTwoFormCoefficientHodge
        (actualTwoFormFrameCoefficient T (actualTangentBasis (originalNativeMetric S hS) i z)) := by
  have hd : 0 < (baseMatrix P053CalibratedHodge.e4
      (actualTangentFrameCLE (originalNativeMetric S hS) i z)).det := by
    have he : baseMatrix P053CalibratedHodge.e4 (actualTangentFrameCLE (originalNativeMetric S hS) i z) =
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix
          (actualTangentBasis (originalNativeMetric S hS) i z) := by
      ext a b
      simp only [baseMatrix,P053CalibratedHodge.e4,actualTangentBasis,
        LinearMap.toMatrix_apply,Module.Basis.toMatrix_apply,Module.Basis.map_apply,
        ContinuousLinearEquiv.coe_coe,ContinuousLinearMap.coe_coe,ContinuousLinearEquiv.coe_toLinearEquiv]
      rfl
    rw [he]
    exact actualTangentFrameCLE_det_pos (originalNativeMetric S hS) i z hz
  have h := hodge_mappedBasis S hS i z (actualTangentFrameCLE (originalNativeMetric S hS) i z) hd T
  change actualTwoFormFrameCoefficient ((hodgeTwo S hS).star i z T)
      (actualTangentBasis (originalNativeMetric S hS) i z) =
    sign S i z • inverseGramHodge
      (P026Hodge.metricGram (actualTangentBasis (originalNativeMetric S hS) i z)
        ((originalNativeMetric S hS).tensor i z))
      (actualTwoFormFrameCoefficient T (actualTangentBasis (originalNativeMetric S hS) i z)) at h
  have hg : P026Hodge.metricGram (actualTangentBasis (originalNativeMetric S hS) i z)
      ((originalNativeMetric S hS).tensor i z) = 1 := by
    rw [metricGram_agrees]
    exact actualTangentBasis_metricGram (originalNativeMetric S hS) i z hz
  rw [hg] at h
  rw [h]
  unfold inverseGramHodge
  simp only [Matrix.det_one,inv_one,Real.sqrt_one,coefficientPullback_identity,one_smul]

#print axioms sign_square
#print axioms hodge_coefficients
#print axioms hodge_mappedBasis
#print axioms hodge_smoothFrame
end P053.RetainedHodge
