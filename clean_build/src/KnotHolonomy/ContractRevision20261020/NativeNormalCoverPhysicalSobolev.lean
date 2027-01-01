import KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorCutoff
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverUpperLp

/-! The genuine full-cover estimate descends to the original physical
normal patch. The same original tensor lift is used before passing to
epsilon zero. The resulting estimate involves only the original tensor
and its original first covariant derivative, with one finite geometric
constant fixed before the tensor. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverPhysicalSobolev
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeCovariantCalculus NativeRegularizedNormLimit
open NativeNormalComplementChart NativeNormalCoverCompactLp NativeNormalCoverPhysicalIntegration
open NativeNormalCoverRegularizedNorm NativeNormalCoverTensorCutoff NativeNormalCoverUpperLp

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
/-- Every covering sheet above the physical inner patch lies where the
cutoff is one. Its outer support may cross the axis and is compact in
the actual full uniformizing domain. -/
theorem actualOrbifoldTensor_physical_patch_L4
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hcompact : HasCompactSupport psi)
    (hsub : tsupport psi ⊆
      ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (W : Set (Model 4)) (hW : MeasurableSet W) (hWQ : W ⊆ Q)
    (hsource : W ⊆ (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀).source)
    (hone : ∀ z ∈ ASDGeometry.normalUniformizingCoordinates nu ⁻¹' W, psi z = 1) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T),
      ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T →
      eLpNorm (fun q => ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T q‖) 4
        (S.measure.restrict (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀ '' W)) ≤
      C * (eLpNorm (fun q => ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
          ASDDomains.coefficientBasis (fun _ => 1) T q‖) 2
        (S.measure.restrict (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀ ''
          actualCompactNormalCoordinates S.completion nu (S.atlas.charts s).chart q₀ (tsupport psi))) +
        eLpNorm (fun q => ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
          ASDDomains.coefficientBasis (fun _ => 1)
            (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T hT) q‖) 2
        (S.measure.restrict (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀ ''
          actualCompactNormalCoordinates S.completion nu (S.atlas.charts s).chart q₀ (tsupport psi)))) := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C,hC,hcutoff⟩ := actualOrbifoldTensor_cutoff_L4 S hS q₀ s psi hpsi hcompact hsub
  have hchart := hS.atlasReduction.1 s
  obtain ⟨B,hB,hupper⟩ := actualNormalCover_physical_eLpNorm_le_fullCover
    (W := ℝ) (V := ℝ) S.completion nu hS.metric.1 S.metricData hS.metric.2.1
    S.measure hS.volume q₀ s Q hQ
  rw [← hchart] at hupper
  let A : ℝ≥0∞ := ENNReal.ofReal B ^ (1 / (4 : ℝ))
  have hA : A < ⊤ := lt_top_iff_ne_top.mpr
    (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hB).ne' ENNReal.ofReal_ne_top)
  refine ⟨A*C,ENNReal.mul_lt_top hA hC,?_⟩
  intro p T hT hOrb
  obtain ⟨f,hf⟩ := hcutoff p T hT hOrb
  apply actualTensorRegularizedNorm_eLpNorm_limit S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis _ 4 _ T hT
  intro epsilon hepsilon
  obtain ⟨hfs,hfeq,hbound⟩ := hf epsilon hepsilon
  let F := actualCoverRegularizedTensorNorm nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) epsilon f
  have hproduct := nativeLocalCutoff_contDiff _
    (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart)
    F hfs psi hpsi hsub
  have hphi := (nativeTensorRegularizedNorm_contMDiff S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis epsilon hepsilon T hT).continuous
  have h := hupper W hW hWQ hsource 4 (by norm_num) (by norm_num)
    (nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
      ASDDomains.coefficientBasis epsilon T) hphi.aestronglyMeasurable
    (fun z => psi z * F z) hproduct.continuous.aestronglyMeasurable (by
      intro z hz
      have hzsource : z ∈ ASDGeometry.normalUniformizingCoordinates nu ⁻¹'
          (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀).source := hsource hz
      rw [actualNormalCover_source_preimage] at hzsource
      let zz : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hzsource⟩
      rw [hone z hz,one_mul]
      change ‖nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
        ASDDomains.coefficientBasis epsilon T
        (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀
          (ASDGeometry.normalUniformizingCoordinates nu zz.val))‖ ≤ ‖F zz.val‖
      rw [actualNormalCover_chart_point S.completion nu (S.atlas.charts s).chart q₀ zz]
      exact (congrArg norm (hfeq zz)).symm.le)
  have h' := h.trans (_root_.mul_le_mul_right hbound A)
  simpa only [ENNReal.toReal_ofNat,mul_assoc] using h'

#print axioms actualOrbifoldTensor_physical_patch_L4

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverPhysicalSobolev
