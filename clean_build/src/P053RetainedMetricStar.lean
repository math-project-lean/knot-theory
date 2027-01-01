import P053CalibratedHodgeData
import KnotHolonomy.P002I02.OriginalNativeMetric
import I07OriginalFullCoverHodge

/-! Four-dimensional metric-star construction on the literal retained
atlas. The positive coordinate star is calibrated by its six coefficients.
The singular branch reuses the existing original full-cover signed star,
including its original physical pullback and the complete axis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped ContDiff Topology BigOperators Matrix Manifold
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets P026Hodge
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
open KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry

namespace P053.RetainedMetricStar
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)

local instance retainedColourNorm : NormedAddCommGroup AdjointModel := inferInstance
local instance retainedColourInner : InnerProductSpace ℝ AdjointModel := inferInstance
local instance retainedColourSpace : NormedSpace ℝ AdjointModel :=
  (inferInstance : InnerProductSpace ℝ AdjointModel).toNormedSpace

local instance : NormedSpace ℝ (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedSpace
local instance : NormedSpace ℝ (P053CalibratedHodge.FourForm AdjointModel →L[ℝ]
    P053CalibratedHodge.FourForm AdjointModel) := ContinuousLinearMap.toNormedSpace

def evaluation (k : Fin 6) : P053CalibratedHodge.FourForm AdjointModel →L[ℝ] AdjointModel :=
  ContinuousAlternatingMap.apply ℝ (NativeE 4) AdjointModel
    ![P053CalibratedHodge.e4 (pairFirst k), P053CalibratedHodge.e4 (pairSecond k)]

def gram (i : OriginalNativeChart S) (z : NativeE 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  SourcePositiveMetricGram.metricGram P053CalibratedHodge.e4
    ((originalNativeMetric S hS).tensor i z)

def positiveStar (i : OriginalNativeChart S) (z : NativeE 4) :
    P053CalibratedHodge.FourForm AdjointModel →L[ℝ] P053CalibratedHodge.FourForm AdjointModel :=
  P053CalibratedHodge.fixedStar (gram S hS i z) evaluation

theorem positiveStar_coefficients (i : OriginalNativeChart S) (z : NativeE 4)
    (T : P053CalibratedHodge.FourForm AdjointModel) :
    actualTwoFormFrameCoefficient (positiveStar S hS i z T) P053CalibratedHodge.e4 =
      inverseGramHodge (gram S hS i z) (actualTwoFormFrameCoefficient T P053CalibratedHodge.e4) :=
  P053CalibratedHodge.fixedStar_coefficients (gram S hS i z) evaluation T (fun k => rfl)

theorem positiveStar_smooth (i : OriginalNativeChart S) :
    ContDiffOn ℝ ∞ (positiveStar S hS i) (originalNativeDomain S i) := by
  have hd : ContDiffOn ℝ ∞ (fun z => (gram S hS i z).det) (originalNativeDomain S i) :=
    Geometry.GG37.nativeGramDet_smooth (originalNativeAtlas S) (originalNativeMetric S hS) i
  have hp (z : NativeE 4) (hz : z ∈ originalNativeDomain S i) : 0 < (gram S hS i z).det :=
    SourcePositiveMetricGram.metricGram_det_pos P053CalibratedHodge.e4
      ((originalNativeMetric S hS).tensor i z)
      ((originalNativeMetric S hS).symmetric i z hz) ((originalNativeMetric S hS).positive i z hz)
  have hi (a b : Fin 4) : ContDiffOn ℝ ∞ (fun z => (gram S hS i z)⁻¹ a b) (originalNativeDomain S i) :=
    Geometry.GG37.nativeInverseGramEntry_smooth (originalNativeAtlas S) (originalNativeMetric S hS) i a b
  exact P053CalibratedHodge.fixedStar_smooth (gram S hS i) (originalNativeDomain S i)
    evaluation hd hp hi

theorem positiveStar_involution (i : OriginalNativeChart S) (z : NativeE 4)
    (hz : z ∈ originalNativeDomain S i) (T : P053CalibratedHodge.FourForm AdjointModel) :
    positiveStar S hS i z (positiveStar S hS i z T) = T := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := P053CalibratedHodge.e4.toMatrix
    (fun k : Fin 4 => Geometry.GG37.nativeMetricFrame (originalNativeAtlas S)
      (originalNativeMetric S hS) i z k)
  have h := Geometry.GG37.nativeMetricFrame_positive_Gram (originalNativeAtlas S)
    (originalNativeMetric S hS) i z hz
  have hp : 0 < P.det := h.1
  have hG : P.transpose * gram S hS i z * P = 1 := h.2
  apply twoForm_eq_of_six_frame_values P053CalibratedHodge.e4
  intro k
  have h0 := positiveStar_coefficients S hS i z (positiveStar S hS i z T)
  have h1 := congrArg (inverseGramHodge (gram S hS i z)) (positiveStar_coefficients S hS i z T)
  have h2 := P053CalibratedHodge.inverseGramHodge_involutive (gram S hS i z) P hp hG
    (actualTwoFormFrameCoefficient T P053CalibratedHodge.e4)
  exact congrFun (h0.trans (h1.trans h2)) k

/-- Exact existing historical signed star on each original singular chart. -/
def singularStar (p : Completion.Surface d) (z : NativeE 4) :
    P053CalibratedHodge.FourForm AdjointModel →L[ℝ] P053CalibratedHodge.FourForm AdjointModel :=
  I07OriginalFullCoverHodge.star S p AdjointModel z

include hS in
theorem singularStar_smooth (p : Completion.Surface d) :
    ContDiffOn ℝ ∞ (singularStar S p) (originalNativeDomain S (.inl p)) :=
  I07OriginalFullCoverHodge.star_smooth S p AdjointModel hS

theorem singularStar_involution (p : Completion.Surface d) (z : NativeE 4)
    (hz : z ∈ originalNativeDomain S (.inl p)) (T : P053CalibratedHodge.FourForm AdjointModel) :
    singularStar S p z (singularStar S p z T) = T :=
  I07OriginalFullCoverHodge.star_involution S p AdjointModel z hz T

include hS in
theorem singularStar_physical_pullback (p : Completion.Surface d)
    (z : OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart)
    (T : TangentSpace (𝓡 4) (coverPoint n (S.atlas.charts p).chart z)
      [⋀^Fin 2]→L[ℝ] AdjointModel) :
    singularStar S p z.val (T.compContinuousLinearMap (coverTangent n (S.atlas.charts p).chart z)) =
      (hodgeAt S.completion S.metricData.metric (coverPoint n (S.atlas.charts p).chart z) T).compContinuousLinearMap
        (coverTangent n (S.atlas.charts p).chart z) :=
  I07OriginalFullCoverHodge.star_coverPullback S p AdjointModel hS z T

#print axioms positiveStar_coefficients
#print axioms positiveStar_smooth
#print axioms positiveStar_involution
#print axioms singularStar_physical_pullback
end P053.RetainedMetricStar
