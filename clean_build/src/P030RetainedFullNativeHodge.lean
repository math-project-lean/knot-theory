import P030RetainedOriginalOrientation
import P030InverseGramHodgeNegativePullback

/-! Full retained source-axis readback. The historical full cover Hodge
coefficients are the smooth original coefficients from NativeNormalCoverHodge.
The same D8 metric and actual 950 gauge identify them with the selected
normed Hodge on every native point, including the entire branch axis. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext P026Hodge GG28Construction P030Original
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open NativeNormalFullCoverOrientation NativeEuclideanMetricTensor NativeNormalCoverLeviCivita
open NativeNormalCoverHodge NativeNormalCoverMetricGram NativeNormalCoverSignedDensity
open NativeNormalCoverMetricRegularity NativeSmoothNormalCoverMetric
open ASDNormalConventions ASDCharacteristicNumbers

universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hn : 0 < n) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (Q : C0 x d n S hn anchor)

private def retainedFullStandardBasis : Module.Basis (Fin 4) ℝ E4 :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
local notation "e" => retainedFullStandardBasis

/-- The full-cover sign is recovered from the original ambient top form and
the actual normalized chart positivity; it is exactly the actual gauge sign. -/
theorem retainedOriginalFullOrientationSign
    (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : E4) (hz : z ∈ Q.D7.native.domain i) :
    let s := retained984Weight x d n S p a.val
    actualNormalFullCoverOrientationSign S.completion n (S.atlas.charts p).chart
      ((retained950NativeGauge s).symm z) = axis953Sign s := by
  let s := retained984Weight x d n S p a.val
  change nativeScalarOrientationSign
    (retained984Weight x d n S p ((retained950NativeGauge s).symm z)) = axis953Sign s
  have hp := selectedRetainedNormalCalibratedScalar x d n S hn Q i p a hi z hz
  dsimp only at hp
  have hs := axis953_sign_sq s
  rcases mul_pos_iff.mp hp with hp | hp
  · have he : axis953Sign s = 1 := by nlinarith [hp.1]
    rw [he]
    exact if_pos hp.2
  · have he : axis953Sign s = -1 := by nlinarith [hp.1]
    rw [he]
    exact if_neg (not_lt_of_ge hp.2.le)

/-- Existing original full-native Hodge coefficients, with their actual
signed density, expressed in the inherited inverse-Gram six-slot algebra. -/
theorem retainedOriginalFullCoefficients_inverseGram
    {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (p : Completion.Surface d.disk) (z : E4) (c : Fin 6 → W) :
    (fun k => ∑ l : Fin 6, actualNormalCoverHodgeCoefficient S p z k l • c l) =
      actualNormalFullCoverOrientationSign S.completion n (S.atlas.charts p).chart z •
        inverseGramHodge
          (actualCoverMetricGram n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p) z) c := by
  funext k
  simp only [actualNormalCoverHodgeCoefficient, actualNormalCoverSignedDensity,
    inverseGramHodge, actualTwoFormCoefficientHodge, actualTwoFormCoefficientPullback,
    Pi.smul_apply, Finset.smul_sum, mul_smul]

include hS in
/-- Full metric Gram identity with both unchanged gauge slots, not merely
the physical regular pullback. -/
theorem retainedOriginalFullGram
    (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : E4) :
    let L := (retained950NativeGauge (retained984Weight x d n S p a.val)).symm
    let R := baseMatrix e L
    R.transpose *
      actualCoverMetricGram n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p) (L z) * R =
      P026Hodge.metricGram e (Q.D8.metric.tensor i z) := by
  let L := (retained950NativeGauge (retained984Weight x d n S p a.val)).symm
  let g := actualEuclideanMetricTensor (actualAtlasCoverSmoothMetric S hS p) (L z)
  have hmetric (v w : E4) : g (L v) (L w) = Q.D8.metric.tensor i z v w :=
    (retainedOriginalFullMetric x d n S hS hn anchor Q i p a hi z v w).symm
  have hGram : P026Hodge.metricGram e g =
      actualCoverMetricGram n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p) (L z) := by
    ext j k
    simp only [P026Hodge.metricGram, LinearMap.BilinForm.toMatrix_apply]
    change actualEuclideanMetricTensor (actualAtlasCoverSmoothMetric S hS p) (L z)
        (e j) (e k) = _
    change (actualAtlasCoverSmoothMetric S hS p).tensor (L z)
      ((NormedSpace.fromTangentSpace (L z)).symm (e j))
      ((NormedSpace.fromTangentSpace (L z)).symm (e k)) = _
    rw [actualAtlasCoverSmoothMetric, actualSmoothNormalCoverMetric_tensor]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have h := metricGram_covariant e (Q.D8.metric.tensor i z) g L hmetric
  rw [hGram] at h
  exact h

include hS in
/-- Signed original full-native coefficients intertwine with the actual
normalized native star on the whole domain, with no regular-locus premise. -/
theorem retained_full_original_coefficient_naturality
    {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : E4) (hz : z ∈ Q.D7.native.domain i) (c : Fin 6 → W) :
    let L := (retained950NativeGauge (retained984Weight x d n S p a.val)).symm
    let R := baseMatrix e L
    actualTwoFormCoefficientPullback R
      (fun k => ∑ l : Fin 6, actualNormalCoverHodgeCoefficient S p (L z) k l • c l) =
      inverseGramHodge (P026Hodge.metricGram e (Q.D8.metric.tensor i z))
        (actualTwoFormCoefficientPullback R c) := by
  let s := retained984Weight x d n S p a.val
  let L : E4 ≃L[ℝ] E4 := (retained950NativeGauge s).symm
  let R := baseMatrix e L
  let G := P026Hodge.metricGram e (Q.D8.metric.tensor i z)
  let H := actualCoverMetricGram n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p) (L z)
  have hG : R.transpose * H * R = G :=
    retainedOriginalFullGram x d n S hS hn anchor Q i p a hi z
  have hdet : R.det = axis953Sign s := by
    change (LinearMap.toMatrix e e L.toLinearMap).det = _
    rw [LinearMap.det_toMatrix]
    exact gauge1097_symm_det s
  change actualTwoFormCoefficientPullback R
    (fun k => ∑ l : Fin 6, actualNormalCoverHodgeCoefficient S p (L z) k l • c l) =
      inverseGramHodge G (actualTwoFormCoefficientPullback R c)
  rw [retainedOriginalFullCoefficients_inverseGram,
    retainedOriginalFullOrientationSign x d n S hn anchor Q i p a hi z hz]
  change actualTwoFormCoefficientPullback R (fun k => axis953Sign s • inverseGramHodge H c k) =
    inverseGramHodge G (actualTwoFormCoefficientPullback R c)
  rw [actualTwoFormCoefficientPullback_smul]
  have hs := axis953_sign_sq s
  rcases mul_self_eq_one_iff.mp hs with he | he
  · have hpos : 0 < R.det := by rw [hdet, he]; norm_num
    rw [inverseGramHodge_pullback R G H hpos hG, he]
    funext k
    exact one_smul ℝ _
  · have hneg : R.det < 0 := by rw [hdet, he]; norm_num
    rw [inverseGramHodge_pullback_neg R G H hneg hG, he]
    funext k
    change (-1 : ℝ) • ((-1 : ℝ) • inverseGramHodge G (actualTwoFormCoefficientPullback R c) k) = _
    simp only [smul_smul, neg_mul_neg, one_mul, one_smul]

variable (hAb : EndpointIndexContracts.AbelianBoundary S)

/-- The actual selected normed star, including every source-axis point,
is read in the original native adjoint model by the historical full-cover
signed Hodge matrix. The two inverse 950 tangent slots are explicit. -/
theorem retained_full_original_hodge_coefficients
    (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : E4) (hz : z ∈ Q.D7.native.domain i)
    (U : NativeAlternating 4 2 (selectedFibre x d n S hS hAb anchor hn Q.D7 i)) :
    let L := (retained950NativeGauge (retained984Weight x d n S p a.val)).symm
    let R := baseMatrix e L
    let C := selectedCoordinates x d n S hS hAb anchor hn Q.D7 i
    let c := actualTwoFormCoefficientPullback R⁻¹
      (fun k => C (actualTwoFormFrameCoefficient U e k))
    actualTwoFormCoefficientPullback R
      (fun k => ∑ l : Fin 6, actualNormalCoverHodgeCoefficient S p (L z) k l • c l) =
      (fun k => C (actualTwoFormFrameCoefficient
        ((originalSelectedHodge x d n S hS hAb anchor hn Q).star i z U) e k)) := by
  let L : E4 ≃L[ℝ] E4 :=
    (retained950NativeGauge (retained984Weight x d n S p a.val)).symm
  let R := baseMatrix e L
  let C := selectedCoordinates x d n S hS hAb anchor hn Q.D7 i
  let c₀ := fun k => C (actualTwoFormFrameCoefficient U e k)
  let c := actualTwoFormCoefficientPullback R⁻¹ c₀
  let G := P026Hodge.metricGram e (Q.D8.metric.tensor i z)
  have hdet : R.det ≠ 0 := by
    change (LinearMap.toMatrix e e L.toLinearMap).det ≠ 0
    rw [LinearMap.det_toMatrix]
    change (retained950NativeGauge (retained984Weight x d n S p a.val)).symm.toLinearMap.det ≠ 0
    rw [gauge1097_symm_det]
    intro he
    have hs := axis953_sign_sq (retained984Weight x d n S p a.val)
    rw [he, zero_mul] at hs
    exact zero_ne_one hs
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr hdet
  have hcancel : actualTwoFormCoefficientPullback R c = c₀ := by
    dsimp only [c]
    rw [actualTwoFormCoefficientPullback_comp, R.nonsing_inv_mul hu,
      nativeTwoFormCoefficientPullback_one]
  have h := retained_full_original_coefficient_naturality x d n S hS hn anchor Q
    i p a hi z hz c
  change actualTwoFormCoefficientPullback R
    (fun k => ∑ l : Fin 6, actualNormalCoverHodgeCoefficient S p (L z) k l • c l) =
      inverseGramHodge G (actualTwoFormCoefficientPullback R c) at h
  rw [hcancel] at h
  have hstar : actualTwoFormFrameCoefficient
      ((originalSelectedHodge x d n S hS hAb anchor hn Q).star i z U) e =
      inverseGramHodge G (actualTwoFormFrameCoefficient U e) :=
    selectedStar_coefficients x d n S hn Q.g Q.D7 Q.D8
      (selectedFibre x d n S hS hAb anchor hn Q.D7) i z U
  change actualTwoFormCoefficientPullback R
    (fun k => ∑ l : Fin 6, actualNormalCoverHodgeCoefficient S p (L z) k l • c l) = _
  rw [hstar]
  exact h.trans (inverseGramHodge_map C.toContinuousLinearEquiv.toContinuousLinearMap G
    (actualTwoFormFrameCoefficient U e))

#print axioms retainedOriginalFullOrientationSign
#print axioms retainedOriginalFullCoefficients_inverseGram
#print axioms retainedOriginalFullGram
#print axioms retained_full_original_coefficient_naturality
#print axioms retained_full_original_hodge_coefficients
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
