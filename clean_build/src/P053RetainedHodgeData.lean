import KnotHolonomy.P002I02.OriginalNativeAdjoint

import P053RetainedMetricStar
import P053OriginalNativeOrientationReadback

/-! The actual full retained Hodge producer. Singular charts keep the
historical full-cover matrix, including the axis. Regular charts use the
literal original metric and the sign of the original ambient top form.
No chart-orientation agreement or new Hodge premise is supplied. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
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

namespace P053.RetainedHodge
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

def regularSign (a : Complement S.completion) (z : NativeE 4) : ℝ :=
  nativeScalarOrientationSign (nativeComplementOrientationCoefficient S.completion a z)

theorem regularSign_square (a : Complement S.completion) (z : NativeE 4) :
    (regularSign S a z)^2 = 1 := by
  unfold regularSign nativeScalarOrientationSign
  split_ifs <;> norm_num

theorem regularSign_smooth (a : Complement S.completion) :
    ContDiffOn ℝ ∞ (regularSign S a) (originalRegularDomain S a) := by
  apply (nativeComplementOrientationSign_contDiffOn S.completion a).mono
  intro z hz
  simpa only [mfld_simps] using hz.1

theorem regularSign_original (a : Complement S.completion)
    (z : OriginalNativeOffAxis S (.inr a)) :
    regularSign S a z.val =
      nativeScalarOrientationSign (originalNativeOrientationCoefficient S (.inr a) z) := rfl

def regularStar (a : Complement S.completion) (z : NativeE 4) :
    P053CalibratedHodge.FourForm AdjointModel →L[ℝ] P053CalibratedHodge.FourForm AdjointModel :=
  regularSign S a z • RetainedMetricStar.positiveStar S hS (.inr a) z

theorem regularStar_smooth (a : Complement S.completion) :
    ContDiffOn ℝ ∞ (regularStar S hS a) (originalRegularDomain S a) :=
  (regularSign_smooth S a).smul (RetainedMetricStar.positiveStar_smooth S hS (.inr a))

theorem regularStar_involution (a : Complement S.completion) (z : NativeE 4)
    (hz : z ∈ originalRegularDomain S a) (T : P053CalibratedHodge.FourForm AdjointModel) :
    regularStar S hS a z (regularStar S hS a z T) = T := by
  simp only [regularStar, ContinuousLinearMap.smul_apply, map_smul, smul_smul]
  rw [← sq, regularSign_square, one_smul,
    RetainedMetricStar.positiveStar_involution S hS (.inr a) z hz T]

theorem regularStar_calibrated (a : Complement S.completion) (z : NativeE 4)
    (T : P053CalibratedHodge.FourForm AdjointModel) :
    regularStar S hS a z T = P037Hodge.calibratedHodge P053CalibratedHodge.e4
      ((originalNativeMetric S hS).tensor (.inr a) z) (regularSign S a z) T := by
  apply twoForm_eq_of_six_frame_values P053CalibratedHodge.e4
  intro k
  have hc := congrFun (RetainedMetricStar.positiveStar_coefficients S hS (.inr a) z T) k
  have hd := congrFun (P037Hodge.calibratedHodge_coefficients P053CalibratedHodge.e4
    ((originalNativeMetric S hS).tensor (.inr a) z) (regularSign S a z) T) k
  change regularSign S a z • actualTwoFormFrameCoefficient
    (RetainedMetricStar.positiveStar S hS (.inr a) z T) P053CalibratedHodge.e4 k = _
  rw [hc,hd]
  have hg : P026Hodge.metricGram P053CalibratedHodge.e4
      ((originalNativeMetric S hS).tensor (.inr a) z) = RetainedMetricStar.gram S hS (.inr a) z := by
    ext j l
    simp only [P026Hodge.metricGram,LinearMap.BilinForm.toMatrix_apply,
      RetainedMetricStar.gram,SourcePositiveMetricGram.metricGram] <;> rfl
  rw [hg]
  simp only [P037Hodge.calibratedCoefficients,inverseGramHodge,smul_smul]

def star (i : OriginalNativeChart S) (z : NativeE 4) :
    P053CalibratedHodge.FourForm AdjointModel →L[ℝ] P053CalibratedHodge.FourForm AdjointModel :=
  match i with
  | .inl p => RetainedMetricStar.singularStar S p z
  | .inr a => regularStar S hS a z

theorem star_smooth (i : OriginalNativeChart S) :
    ContDiffOn ℝ ∞ (star S hS i) (originalNativeDomain S i) := by
  cases i with
  | inl p => exact RetainedMetricStar.singularStar_smooth S hS p
  | inr a => exact regularStar_smooth S hS a

theorem star_involution (i : OriginalNativeChart S) (z : NativeE 4)
    (hz : z ∈ originalNativeDomain S i) (T : P053CalibratedHodge.FourForm AdjointModel) :
    star S hS i z (star S hS i z T) = T := by
  cases i with
  | inl p => exact RetainedMetricStar.singularStar_involution S p z hz T
  | inr a => exact regularStar_involution S hS a z hz T

def hodgeTwo : NativeHodgeTwoData (originalNativeAtlas S) (OriginalNativeColour S) where
  star := star S hS
  smooth := star_smooth S hS
  involution := star_involution S hS

theorem hodgeTwo_singular (p : Completion.Surface d) (z : NativeE 4)
    (T : P053CalibratedHodge.FourForm AdjointModel) :
    (hodgeTwo S hS).star (.inl p) z T = I07OriginalFullCoverHodge.star S p AdjointModel z T := rfl

theorem hodgeTwo_regular (a : Complement S.completion) (z : NativeE 4)
    (T : P053CalibratedHodge.FourForm AdjointModel) :
    (hodgeTwo S hS).star (.inr a) z T = P037Hodge.calibratedHodge P053CalibratedHodge.e4
      ((originalNativeMetric S hS).tensor (.inr a) z) (regularSign S a z) T :=
  regularStar_calibrated S hS a z T

#print axioms regularSign_original
#print axioms regularStar_calibrated
#print axioms hodgeTwo
#print axioms hodgeTwo_singular
#print axioms hodgeTwo_regular
end P053.RetainedHodge
