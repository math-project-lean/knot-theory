import P030ExactSelectedHodgeE07
import Mathlib.Tactic.Abel

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P026Hodge NativeInvariantSmoothing

universe u v

/-- A change of presentation of the same alternating tensor changes both
slots by the same actual linear equivalence. -/
theorem hodgeCoefficients_mappedBasis {W : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (b : Module.Basis (Fin 4) ℝ FourModel)
    (f : FourModel ≃L[ℝ] FourModel) (T : FourForm W) :
    actualTwoFormFrameCoefficient T (b.map f.toLinearEquiv) =
      actualTwoFormCoefficientPullback (baseMatrix b f)
        (actualTwoFormFrameCoefficient T b) := by
  funext k
  change T ![f (b (pairFirst k)), f (b (pairSecond k))] = _
  rw [← actualTwoForm_matrix_frame_apply, baseMatrix_sum, baseMatrix_sum]

/-- The actual metric Gram in the same changed basis; no new metric input. -/
theorem hodgeGram_mappedBasis
    (b : Module.Basis (Fin 4) ℝ FourModel)
    (f : FourModel ≃L[ℝ] FourModel)
    (g : FourModel →L[ℝ] FourModel →L[ℝ] ℝ) :
    (baseMatrix b f).transpose * P026Hodge.metricGram b g * baseMatrix b f =
      P026Hodge.metricGram (b.map f.toLinearEquiv) g := by
  unfold baseMatrix P026Hodge.metricGram
  rw [← LinearMap.BilinForm.toMatrix_comp b b]
  ext a c
  rfl

section ActualOriginal
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)

local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "e" => selectedBasis x d n S hn Q.D7

/-- The constructed original Hodge operator has the inverse-Gram formula
in every positively oriented presentation of the actual tangent model.
The determinant condition specifies an oriented change of frame, not a
new positivity hypothesis on the original geometry. -/
theorem originalHodge_orientedFrame_coefficients
    (i : (A).Chart) (z : (A).Model)
    (f : FourModel ≃L[ℝ] FourModel)
    (hf : 0 < (baseMatrix e f).det)
    (T : NativeAlternating (A).dimension 2 (F i)) :
    actualTwoFormFrameCoefficient ((H).star i z T) ((e).map f.toLinearEquiv) =
      tensorHodgeCoefficients ((e).map f.toLinearEquiv) (Q.D8.metric.tensor i z) T := by
  rw [hodgeCoefficients_mappedBasis]
  change actualTwoFormCoefficientPullback (baseMatrix e f)
      (actualTwoFormFrameCoefficient
        (selectedStar x d n S hn Q.g Q.D7 Q.D8 F i z T) e) = _
  rw [selectedStar_coefficients]
  unfold tensorHodgeCoefficients
  rw [hodgeCoefficients_mappedBasis]
  apply inverseGramHodge_pullback
  · exact hf
  · exact hodgeGram_mappedBasis e f (Q.D8.metric.tensor i z)

/-- The complementary ASD projector on the SAME actual alternating fibre. -/
def originalAntiSelfDualValue (i : (A).Chart) (z : (A).Model)
    (T : NativeAlternating (A).dimension 2 (F i)) :=
  (1 / 2 : ℝ) • (T - (H).star i z T)

theorem originalAntiSelfDualValue_star (i : (A).Chart) (z : (A).Model)
    (hz : z ∈ (A).domain i) (T : NativeAlternating (A).dimension 2 (F i)) :
    (H).star i z (originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z T) =
      - originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z T := by
  unfold originalAntiSelfDualValue
  rw [map_smul, map_sub, (H).involution i z hz T]
  rw [← smul_neg, neg_sub]

theorem originalSelfDualValue_idempotent (i : (A).Chart) (z : (A).Model)
    (hz : z ∈ (A).domain i) (T : NativeAlternating (A).dimension 2 (F i)) :
    nativeSelfDualProjection A F H i z (nativeSelfDualProjection A F H i z T) =
      nativeSelfDualProjection A F H i z T := by
  change (1 / 2 : ℝ) • (nativeSelfDualProjection A F H i z T +
    (H).star i z (nativeSelfDualProjection A F H i z T)) = _
  rw [nativeSelfDualProjection_fixed A F H i z hz T, ← two_smul ℝ, smul_smul]
  norm_num

theorem originalAntiSelfDualValue_idempotent (i : (A).Chart) (z : (A).Model)
    (hz : z ∈ (A).domain i) (T : NativeAlternating (A).dimension 2 (F i)) :
    originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z
      (originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z T) =
      originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z T := by
  change (1 / 2 : ℝ) • (originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z T -
    (H).star i z (originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z T)) = _
  rw [originalAntiSelfDualValue_star x d n S hS hAb anchor hn Q i z hz T,
    sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

theorem originalSelfDual_after_AntiSelfDual (i : (A).Chart) (z : (A).Model)
    (hz : z ∈ (A).domain i) (T : NativeAlternating (A).dimension 2 (F i)) :
    nativeSelfDualProjection A F H i z
      (originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z T) = 0 := by
  change (1 / 2 : ℝ) • (originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z T +
    (H).star i z (originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z T)) = 0
  rw [originalAntiSelfDualValue_star x d n S hS hAb anchor hn Q i z hz T]
  simp only [add_neg_cancel, smul_zero]

theorem originalAntiSelfDual_after_SelfDual (i : (A).Chart) (z : (A).Model)
    (hz : z ∈ (A).domain i) (T : NativeAlternating (A).dimension 2 (F i)) :
    originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z
      (nativeSelfDualProjection A F H i z T) = 0 := by
  unfold originalAntiSelfDualValue
  rw [nativeSelfDualProjection_fixed A F H i z hz T]
  simp only [sub_self, smul_zero]

theorem originalSelfDual_add_AntiSelfDual (i : (A).Chart) (z : (A).Model)
    (T : NativeAlternating (A).dimension 2 (F i)) :
    nativeSelfDualProjection A F H i z T +
      originalAntiSelfDualValue x d n S hS hAb anchor hn Q i z T = T := by
  unfold nativeSelfDualProjection originalAntiSelfDualValue
  rw [← smul_add]
  have ha : (T + (H).star i z T) + (T - (H).star i z T) = T + T := by abel
  rw [ha, ← two_smul ℝ, smul_smul]
  norm_num

/-- Original inverse metric entries are smooth to every prescribed finite order. -/
theorem originalInverseGram_finiteSmooth (i : (A).Chart) (a b : Fin 4) (m : ℕ) :
    ContDiffOn ℝ m
      (fun z => (SourcePositiveMetricGram.metricGram e (Q.D8.metric.tensor i z))⁻¹ a b)
      ((A).domain i) :=
  (Geometry.GG37.nativeInverseGramEntry_smooth A Q.D8.metric i a b).of_le (by simp)

/-- The positive native metric density is the explicit sqrt(det Gram),
on every full chart including the axis. -/
theorem originalMetricDensity_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞
      (fun z => Real.sqrt (SourcePositiveMetricGram.metricGram e
        (Q.D8.metric.tensor i z)).det) ((A).domain i) := by
  apply (Geometry.GG37.nativeGramDet_smooth A Q.D8.metric i).sqrt
  intro z hz
  exact ne_of_gt (SourcePositiveMetricGram.metricGram_det_pos e
    (Q.D8.metric.tensor i z) (Q.D8.metric.symmetric i z hz) (Q.D8.metric.positive i z hz))

theorem originalMetricDensity_finiteSmooth (i : (A).Chart) (m : ℕ) :
    ContDiffOn ℝ m
      (fun z => Real.sqrt (SourcePositiveMetricGram.metricGram e
        (Q.D8.metric.tensor i z)).det) ((A).domain i) :=
  (originalMetricDensity_smooth x d n S anchor hn Q i).of_le (by simp)

theorem originalHodge_finiteSmooth (i : (A).Chart) (m : ℕ) :
    ContDiffOn ℝ m ((H).star i) ((A).domain i) :=
  ((H).smooth i).of_le (by simp)

end ActualOriginal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
