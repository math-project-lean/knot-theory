import KnotHolonomy.ContractRevision20261020.NativeNormalCoverCutoffL4
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverKato
import KnotHolonomy.ContractRevision20261020.NativeRegularizedNormLimit

/-! The full-cover cutoff estimate applied to one actual original
orbifold tensor. Its original covering lift supplies all regularizations;
the two physical L2 sources are the SAME tensor and its SAME native
covariant derivative. No full-cover lift of that derivative is assumed. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorCutoff
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeCovariantCalculus NativeRegularizedNormLimit
open NativeNormalComplementChart NativeNormalCoverCompactLp NativeNormalCoverCutoffL4
open NativeNormalCoverRegularizedNorm NativeNormalCoverKato

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
theorem actualOrbifoldTensor_cutoff_L4
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hcompact : HasCompactSupport psi)
    (hsub : tsupport psi ⊆
      ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : SmoothTensor ASDAdjoint.AdjointModel T),
      ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T →
      ∃ f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
          ASDAdjoint.AdjointModel,
        ∀ epsilon : ℝ, 0 < epsilon →
          ContDiffOn ℝ ∞ (actualCoverRegularizedTensorNorm nu (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s) epsilon f)
            (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) ∧
          (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
            actualCoverRegularizedTensorNorm nu (S.metricData.surfaceMetrics s)
              (S.metricData.normalConnections s) epsilon f z.val =
              nativeTensorRegularizedNorm S.bundle S.adjoint S.metricData.metric
                ASDDomains.coefficientBasis epsilon T
                (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)) ∧
          eLpNorm (fun z => psi z * actualCoverRegularizedTensorNorm nu (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s) epsilon f z) 4 volume ≤ C *
            (eLpNorm (fun q => ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
                ASDDomains.coefficientBasis (fun _ => 1) T q‖) 2
              (S.measure.restrict (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀ ''
                actualCompactNormalCoordinates S.completion nu (S.atlas.charts s).chart q₀ (tsupport psi))) +
             eLpNorm (fun q => ‖weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
                ASDDomains.coefficientBasis (fun _ => 1)
                  (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
                    S.nativeAdjoint.val T hT) q‖) 2
              (S.measure.restrict (actualNormalComplementChart S.completion (S.atlas.charts s).chart q₀ ''
                actualCompactNormalCoordinates S.completion nu (S.atlas.charts s).chart q₀ (tsupport psi)))) := by
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨L,hL,hgrad⟩ := actualCover_regularizedNorm_compact_gradient_bound S hS s
    (tsupport psi) hcompact
  have hchart := hS.atlasReduction.1 s
  have hsub' : tsupport psi ⊆
      ASDGeometry.uniformizingSource S.completion nu (S.metricData.normalCharts s) := by
    simpa only [hchart] using hsub
  obtain ⟨C,hC,hcutoff⟩ := actualNormalCover_cutoff_L4_from_physical_L2
    S.completion nu hS.metric.1 S.metricData hS.metric.2.1 S.measure hS.volume q₀ s
    psi hpsi hcompact hsub' L hL.le
  rw [← hchart] at hcutoff
  refine ⟨C,hC,?_⟩
  intro p T hT hOrb
  obtain ⟨f,hf⟩ := actualOrbifoldTensor_regularizedNorm_extension S hS s T hOrb
  refine ⟨f,?_⟩
  intro epsilon hepsilon
  obtain ⟨hfs,hfn,hfeq⟩ := hf epsilon hepsilon
  refine ⟨hfs,hfeq,?_⟩
  have hTn := actualAdjointTensorNorm_continuous S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis T hT
  have hDT := nativeCovariantTensor_smooth ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
    S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT
  have hDTn := actualAdjointTensorNorm_continuous S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis _ hDT
  apply hcutoff _ hfs _ _ hTn.aestronglyMeasurable hDTn.aestronglyMeasurable
  · intro z hz
    rw [hfeq z]
    have hb := nativeTensorRegularizedNorm_bounds S.bundle S.adjoint S.metricData.metric
      ASDDomains.coefficientBasis epsilon hepsilon.le T
      (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
    simpa only [Real.norm_of_nonneg hb.1,norm_norm] using hb.2
  · intro z hz
    simpa only [norm_norm] using hgrad p T hT epsilon hepsilon
      (actualCoverRegularizedTensorNorm nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) epsilon f) hfeq z hz

#print axioms actualOrbifoldTensor_cutoff_L4

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorCutoff
