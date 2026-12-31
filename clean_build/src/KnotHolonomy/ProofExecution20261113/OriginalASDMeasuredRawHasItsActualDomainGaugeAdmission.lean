import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredAdmissionFromCompactWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSameMeasuredRawHasItsGaugeAdmission

noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRawHasItsActualDomainGaugeAdmission
universe u

/-- The original Sobolev domains and native gauge admissions on the same
measured raw data, for every boundary in the original geometry conditions. -/
theorem the_same_measured_raw_has_its_actual_domain_gauge_admission :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    let Z := Model 4
    let T := TangentSpace (𝓡 4) (M := P)
    let F := ASDAdjoint.AdjointModel
    let V := ASDAdjoint.Fiber S.bundle
    let L := Z →L[ℝ] Z
    let M := F →L[ℝ] F
    (∀ a : P,
      @Measurable P M (borel P) (borel M)
        (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt F V a).symmL ℝ q)) ∧
      @Measurable P M (borel P) (borel M)
        (fun q => ((trivializationAt F V a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt F V q).symmL ℝ q)) ∧
      @Measurable P L (borel P) (borel L)
        (fun q => ((trivializationAt Z T q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt Z T a).symmL ℝ q)) ∧
      @Measurable P L (borel P) (borel L)
        (fun q => ((trivializationAt Z T a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt Z T q).symmL ℝ q))) →
    (letI := S.endGeometry.fiberBundle
     letI := S.endGeometry.vectorBundle
     let X := ASDWeightedGauge.EndModel
     let Y := ASDWeightedGauge.EndFiber S.bundle
     ∀ a : P, @Measurable P (X →L[ℝ] X) (borel P) (borel (X →L[ℝ] X))
       (fun q => ((trivializationAt X Y q).continuousLinearMapAt ℝ q).comp
         ((trivializationAt X Y a).symmL ℝ q))) →
    S.OriginalDomainGaugeAdmissionOutput := by
  intro K d ν omega S hGeom
  dsimp only
  intro hFrames hMeasuredEnd
  have hν : 0 < ν := hGeom.metric.1
  have hEnd : OriginalASDMeasuredAdmissionFromCompactWeakJets.EndFrameMeasurable S := hMeasuredEnd
  have hSob : ∀ (degree order : ℕ) (φ : ASDGeometry.Complement S.completion → ℝ),
      S.SobolevAdmissionOutput degree order φ :=
    OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission.the_same_original_adjoint_core_equals_the_actual_maximal_weak_domain
      S hν hGeom hFrames
  have hMaximal := OriginalASDMeasuredAdmissionFromCompactWeakJets.same_raw_gauge_maximal
    S hν hGeom (fun a => (hFrames a).2.2.2) hEnd
  obtain ⟨hFaithful, hGroup, hAction, hOrbits⟩ :=
    OriginalASDSameMeasuredRawHasItsGaugeAdmission.same_raw_gauge_admission
      S hGeom hFrames hEnd
  exact {
    configuration := hSob 1 (S.order - 1) (fun _ => 1)
    equation := hSob 2 (S.order - 2) (fun _ => 1)
    deformation := hSob 1 S.order S.weight
    scalarTarget := hSob 0 (S.order - 1) S.weight
    selfDualTarget := hSob 2 (S.order - 1) S.weight
    gauge_maximal := hMaximal
    gauge_faithful := hFaithful
    gauge_group := hGroup
    gauge_action := hAction
    original_orbits := hOrbits }

#print axioms the_same_measured_raw_has_its_actual_domain_gauge_admission
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRawHasItsActualDomainGaugeAdmission
