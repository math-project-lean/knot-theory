import KnotHolonomy.ContractRevision20261030.ActualTranslatedIntrinsicNorm
import KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverTensorRellich
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
SOURCE_ONLY until a complete matching kernel-on receipt exists.

Only the direction needed to recover the SAME physical covariant jet
from its finite normal coefficients is asserted. The ordered tensor
norm is the original one. The reverse measure comparison uses the
actual full preimage of a saturated compact cover set; it does not
silently discard another covering sheet or a boundary point.

All constants precede shifts and tensors. No regularity, end equation,
or global jet integrability is inferred from these norm comparisons.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedCovariantEnergyComparison
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeOrbifoldBaseDifferential NativeTranslatedCoverGradient
open NativeNormalCoverMetricRegularity NativeNormalCoverMetricBounds
open NativeMetricCoordinates NativeMetricPullbackEnergyBound NativeRiemannianParameterGram
open NativeTranslatedCoverPatch NativeTranslatedNormalMeasure NativeNormalComplementChart
open NativeNormalCoverPhysicalIntegration NativeNormalSurfaceDensityBounds NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261029
open ActualTranslatedNormalReference ActualTranslatedNormalTensorJet ActualTranslatedNormalJetNorm
open ActualCanonicalCoverTensorRellich

-- Cache the literal original multilinear-map norm; no equivalent norm is introduced.
local instance coverTensorNormedGroup (p : ℕ) : NormedAddCommGroup (CoverTensor p) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance coverTensorSeminormedGroup (p : ℕ) : SeminormedAddCommGroup (CoverTensor p) :=
  (coverTensorNormedGroup p).toSeminormedAddCommGroup
local instance coverTensorNormedSpace (p : ℕ) : NormedSpace ℝ (CoverTensor p) :=
  ContinuousMultilinearMap.normedSpace

/-- Only finite real synthesis is used here. Keeping the normed space abstract
avoids re-elaborating the model tensor's instance hierarchy in the scalar algebra. -/
private theorem finiteReconstruction_norm_sq
    {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : ι → V) (a : ι → ℝ) (x : V) (hx : (∑ i, a i • e i) = x) :
    ‖x‖^2 ≤ (∑ i, ‖e i‖^2) * ∑ i, ‖a i‖^2 := by
  classical
  have hnorm : ‖x‖ ≤ ∑ i, ‖a i‖ * ‖e i‖ := by
    calc
      _ = ‖∑ i, a i • e i‖ := congrArg norm hx.symm
      _ ≤ ∑ i, ‖a i • e i‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_smul]
  have hsquare := (sq_le_sq₀ (norm_nonneg x)
    (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))).mpr hnorm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => ‖a i‖) (fun i => ‖e i‖)
  exact hsquare.trans (by simpa only [mul_comm] using hcs)

/-- Fixed finite reconstruction of the original model tensor gives a
squared coefficient estimate without assuming an orthonormal model
coefficient basis. -/
theorem actualCoverTensor_coefficient_norm_sq_bound (p : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : CoverTensor p,
      ‖T‖^2 ≤ B * ∑ index : Fin p → Fin 4,
        ∑ out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension,
          ‖actualCoverTensorCoordinates p T (index,out)‖^2 := by
  classical
  obtain ⟨A,hA⟩ := actualCoverTensor_finite_reconstruction p
  let B : ℝ := ∑ i : CoverTensorIndex p, ‖A (Pi.single i 1)‖^2
  refine ⟨B,Finset.sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
  intro T
  have h := finiteReconstruction_norm_sq (fun i : CoverTensorIndex p => A (Pi.single i 1))
    (fun i => actualCoverTensorCoordinates p T i) T (hA T)
  simpa only [B,Fintype.sum_prod_type] using h

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
/-- The compact baseline metric lower bound controls the original
ordered rank-p physical tensor norm by the norm of its literal pullback.
This applies in particular to rank 1+j native covariant jets. -/
theorem actualTranslatedTensor_compact_physical_energy_bound
    (s : Completion.Surface d) (Q : Set (Model 4)) (hQ : IsCompact Q) (p : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (side : Bool) (anchor : endSource (G := S.completion) side)
      (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
      (T : CovariantTensor S.bundle p)
      (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
      z.val ∈ Q →
      (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side →
      1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val →
      ‖CovariantWeakSobolev.weightedTensor AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T
        (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)‖^2 ≤
        B * ‖actualTranslatedNormalTensor S side anchor c hc q₀ s T z.val‖^2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨a,ha,hlower⟩ := actualCoverMetricTensor_compact_lower_bound nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
    (hS.metric.2.1.2.1 s) Q hQ
  let b : ℝ := 1+a⁻¹
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let B : ℝ := (Fintype.card (Fin p → Fin 4) : ℝ) * (b^p)^2
  refine ⟨B,mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _),?_⟩
  intro side anchor c hc q₀ T z hz hend ht
  let q := nativeTranslatedCoverBase S side anchor c hc q₀ s z.val
  let L : Model 4 →ₗ[ℝ] TangentSpace (𝓡 4) q :=
    (actualParameterTangent S.completion
      (nativeTranslatedCoverBase S side anchor c hc q₀ s) z.val).toLinearMap
  let C := actualTranslatedNormalTensor S side anchor c hc q₀ s T z.val
  have hL : ∀ v : Model 4, a*‖v‖^2 ≤ S.metricData.metric.tensor q (L v) (L v) := by
    intro v
    change a*‖v‖^2 ≤ S.metricData.metric.tensor
      (nativeTranslatedCoverBase S side anchor c hc q₀ s z.val)
      (actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q₀ s) z.val v)
      (actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q₀ s) z.val v)
    rw [actualTranslatedNormal_parameter_metric S hS side anchor c hc q₀ s z hend ht]
    exact hlower z.val hz v
  obtain ⟨v,hv,hvbound⟩ := actualMetricFrame_pullback_bound S.metricData.metric q L a ha hL
  have hentry (index : Fin p → Fin 4) :
      ‖T q (fun j => metricFrame S.metricData.metric q (index j))‖ ≤ ‖C‖*b^p := by
    have hn : ‖C (fun j => v (index j))‖ =
        ‖T q (fun j => L (v (index j)))‖ :=
      actualTranslatedNormalFiberMap_norm S side anchor c hc q₀ s z hend _
    simp_rw [hv] at hn
    rw [← hn]
    have hp := ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
      (m := fun j => v (index j)) (b := fun _ : Fin p => b) (le_refl ‖C‖)
      (fun j => hvbound (index j))
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using hp
  rw [actualWeightedTensor_norm_sq]
  calc
    _ ≤ ∑ _index : Fin p → Fin 4, (‖C‖*b^p)^2 := by
      apply Finset.sum_le_sum
      intro index _
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg C) (pow_nonneg hb p))).mpr
        (hentry index)
    _ = B*‖C‖^2 := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,B]
      ring

include hS in
/-- The reverse comparison on the same physical image. Saturation is
the actual preimage inclusion supplied by the baseline patch producer;
it is what permits restriction back to E after the covering formula.
The density constant is chosen before the end, anchor, shift and F. -/
theorem actualTranslatedSaturatedPatch_reverse_lintegral
    (s : Completion.Surface d) (E : Set (Model 4)) (hE : IsCompact E)
    (hsaturated : ASDGeometry.normalUniformizingCoordinates nu ⁻¹'
      (ASDGeometry.normalUniformizingCoordinates nu '' E) ⊆ E) :
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ (side : Bool) (anchor : endSource (G := S.completion) side)
      (q₀ : ASDGeometry.Complement S.completion)
      (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        z.val ∈ E → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
      (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        z.val ∈ E → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
      (c : ℝ) (hc : 0 ≤ c) (F : ASDGeometry.Complement S.completion → ℝ≥0∞),
      Measurable F →
      (∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q₀ s ''
        nativeTranslatedCoverPatchSource S q₀ s E, F q ∂S.measure) ≤
        L * ∫⁻ z in E, F (nativeTranslatedCoverBase S side anchor c hc q₀ s z) := by
  let E' := ASDGeometry.normalUniformizingCoordinates nu '' E
  have hE' : IsCompact E' := hE.image (ASDGeometry.normalUniformizingCoordinates_continuous nu)
  obtain ⟨B,hB⟩ := hE'.bddAbove_image
    (actualNormalSurfaceDensity_continuous nu (S.metricData.surfaceMetrics s)).continuousOn
  let L : ℝ≥0∞ := ENNReal.ofReal (max 1 B)
  refine ⟨L,ENNReal.ofReal_lt_top,?_⟩
  intro side anchor q₀ hend ht c hc F hF
  let A := nativeTranslatedCoverPatchSource S q₀ s E
  have hA : MeasurableSet A := nativeTranslatedCoverPatchSource_measurable S q₀ s E hE
  have hpre : MeasurableSet (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' A) :=
    hA.preimage (ASDGeometry.normalUniformizingCoordinates_continuous nu).measurable
  have hAE : A ⊆ E' := inter_subset_left
  have hpreE : ASDGeometry.normalUniformizingCoordinates nu ⁻¹' A ⊆ E :=
    (preimage_mono hAE).trans hsaturated
  have hAs : A ⊆ (actualNormalComplementChart S.completion (S.metricData.normalCharts s) q₀).source :=
    inter_subset_right
  have he := nativeTranslatedCoverPatchSource_end S hS q₀ s E side hend ht
  let e := nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q₀ s
  have hpoint (z : Model 4) (hz : z ∈ ASDGeometry.normalUniformizingCoordinates nu ⁻¹' A) :
      nativeTranslatedCoverBase S side anchor c hc q₀ s z =
        e (ASDGeometry.normalUniformizingCoordinates nu z) := by
    have hzo : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := by
      rw [← actualNormalCover_source_preimage S.completion nu (S.atlas.charts s).chart q₀]
      simpa only [Set.mem_preimage,hS.atlasReduction.1 s] using hAs hz
    exact nativeTranslatedCoverBase_eq_normalChart S hS side anchor c hc q₀ s ⟨z,hzo⟩
  calc
    _ = ∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' A,
        ENNReal.ofReal (actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z) *
          F (e (ASDGeometry.normalUniformizingCoordinates nu z)) :=
      (nativeTranslatedNormalCover_lintegral_density S.completion nu S.metricData hS.metric
        S.measure hS.volume side anchor c hc q₀ s A hA hAs
        (fun y hy => (he y hy).1) (fun y hy => (he y hy).2) F hF).symm
    _ ≤ ∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' A,
        L * F (e (ASDGeometry.normalUniformizingCoordinates nu z)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hpre] with z hz
      apply _root_.mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      have h := (hB (mem_image_of_mem _ (hAE hz))).trans (le_max_right 1 B)
      simpa only [actualNormalSurfaceDensity_uniformizing] using h
    _ = L * ∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' A,
        F (nativeTranslatedCoverBase S side anchor c hc q₀ s z) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      apply setLIntegral_congr_fun hpre
      intro z hz
      exact congrArg F (hpoint z hz).symm
    _ ≤ L * ∫⁻ z in E, F (nativeTranslatedCoverBase S side anchor c hc q₀ s z) :=
      _root_.mul_le_mul_right (lintegral_mono_set hpreE) L

#print axioms actualCoverTensor_coefficient_norm_sq_bound
#print axioms actualTranslatedTensor_compact_physical_energy_bound
#print axioms actualTranslatedSaturatedPatch_reverse_lintegral
end KnotHolonomy.ContractRevision20261030.ActualTranslatedCovariantEnergyComparison
end
