import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.EndGaugeClosureSequences
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactAnchorScalarCoulomb
import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
import KnotHolonomy.ProofExecution20261113.OriginalSobolevGaugeActionAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Topology.Constructions
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalSobolev
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverTensorJets
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFullAxisSobolev
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientEndAdjointGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientTensorTimeTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeSobolevLocalization

import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientEndPlateauLocalization
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalSobolevBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalH1L4
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientDeletedAxisH1L4

import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientRegionalH1L4Slabs
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalH1L4

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 100000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

universe u v

section SameOriginalActualSmoothTranslatedRegionalH1L4

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 3500000 in
theorem same_original_raw_actual_time_translated_smooth_regional_H1_L4
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ)
      (side : Bool) (region : Set (ASDGeometry.Complement S.completion)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∀ (p0 : UnitS3 × Completion.PositiveTime)
      (hp0 : ASDGeometry.openEndMap (d := disk) side p0 ∉ Set.range (Completion.surfaceMap disk)),
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a : ℝ) (ha : 0 ≤ a),
    ∃ f : OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (ASDGeometry.Complement S.completion),
      f.source = region ∧ ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source ∧
      (∀ q ∈ f.source, ∀ u v : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q u v = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q u) (mfderiv (𝓡 4) (𝓡 4) f q v)) ∧
      (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        f (ASDGeometry.endPoint S.completion side z hz) =
          ASDGeometry.endPoint S.completion side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement S.completion side z hz a ha)) ∧
      ∀ (T : ASDAdjoint.CovariantTensor S.bundle degree)
        (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      (∀ j : Fin 2, MemLp (fun q => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
          (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint T hT j.val q)) 2 S.measure) →
        eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
            ASDDomains.coefficientBasis (T q)‖) 4
              (S.measure.restrict (f '' originalNativeEndOpenSlab S.completion side (15/8) (17/8))) ≤ C*∑ j : Fin 2,
          eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
            (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
              ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
                S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j.val q)‖) 2
                  (S.measure.restrict (f '' originalNativeEndOpenSlab S.completion side (7/4) (9/4))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro q0 degree side region hregion hread p0 hp0
  obtain ⟨C,hC,hCb⟩ := same_original_raw_fixed_end_open_inner_H1_L4_from_same_native_first_jets S hS q0 degree side
  refine ⟨C,hC,?_⟩
  intro a ha
  obtain ⟨f,hsource,hmap,hf,hfi,hmetric,hforward,hpull⟩ :=
    same_original_raw_fixed_plateau_time_pullback_supplies_all_native_jet_norms S hS side region hregion hread p0 hp0 a ha
  refine ⟨f,hsource,hf,hmetric,hforward,?_⟩
  intro T hT hJetMem
  let T1 := T
  have hT1 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T1 := hT
  obtain ⟨T0,hT0,hJets⟩ := hpull degree T1 hT1
  let Ω0 := originalNativeEndOpenSlab S.completion side (15/8) (17/8)
  let Ω1 := originalNativeEndOpenSlab S.completion side (7/4) (9/4)
  have hΩ0 : IsOpen Ω0 := original_native_end_open_slab_isOpen S.completion side (15/8) (17/8)
  have hΩ1 : IsOpen Ω1 := original_native_end_open_slab_isOpen S.completion side (7/4) (9/4)
  have h01 : Ω0 ⊆ Ω1 := original_native_end_open_slab_mono S.completion side _ _ _ _ (by norm_num) (by norm_num)
  have h1source : Ω1 ⊆ f.source := by
    rw [hsource]
    exact original_native_end_open_slab_subset_original_end S.completion side region hread (7/4) (9/4) (by norm_num)
  have h0source : Ω0 ⊆ f.source := h01.trans h1source
  have h1plateau : Ω1 ⊆ originalNativeEndFixedPlateau S.completion side :=
    original_native_end_open_fixed_plateau_subset_original_closed_plateau S.completion side
  let R1 := fun (j : Fin 2) q => CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T1 hT1 j.val q)
  let R0 := fun (j : Fin 2) q => ‖CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T0 hT0 j.val q)‖
  have hMem (j : Fin 2) : MemLp (R1 j) 2 S.measure := hJetMem j
  have hTransport (j : Fin 2) : MemLp (R0 j) 2 (S.measure.restrict Ω1) ∧
      eLpNorm (R0 j) 2 (S.measure.restrict Ω1) = eLpNorm (R1 j) 2 (S.measure.restrict (f '' Ω1)) :=
    same_original_raw_time_isometry_supplies_exact_open_regional_scalar_L2 S hS f hf hmetric Ω1 hΩ1 h1source
      (R1 j) (hMem j) (R0 j) (fun q hq => hJets q (h1plateau hq) j.val)
  have hLocal := hCb T0 hT0 (fun j => (hTransport j).1)
  have hScalar : AEStronglyMeasurable (fun q => ‖CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (T q)‖) S.measure := by
    have h0 := (hMem (0 : Fin 2)).aestronglyMeasurable.norm
    change AEStronglyMeasurable (fun q => ‖CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (T q)‖) S.measure at h0
    exact h0
  let P1 := fun q => ‖CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T q)‖
  let P0 := fun q => ‖CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T0 q)‖
  have hValue : P0 =ᵐ[S.measure.restrict Ω0] P1 ∘ f := by
    filter_upwards [ae_restrict_mem hΩ0.measurableSet] with q hq
    have hv := hJets q (h1plateau (h01 hq)) 0
    simp only [AdjointHigherCovariantJets.smoothJetTensor_zero] at hv
    change P0 q = P1 (f q) at hv
    exact hv
  have hnorm := original_native_smooth_partial_isometry_open_regional_eLpNorm_comp S.completion
    S.metricData.metric S.measure hS.volume f hf hmetric Ω0 hΩ0 h0source P1 hScalar 4
  have hLHS : eLpNorm P1 4 (S.measure.restrict (f '' Ω0)) = eLpNorm P0 4 (S.measure.restrict Ω0) :=
    hnorm.symm.trans (eLpNorm_congr_ae hValue).symm
  have hRHS : (∑ j : Fin 2, eLpNorm (R0 j) 2 (S.measure.restrict Ω1)) =
      ∑ j : Fin 2, eLpNorm (fun q => ‖R1 j q‖) 2 (S.measure.restrict (f '' Ω1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (hTransport j).2.trans (eLpNorm_norm _ (hMem j).aestronglyMeasurable.restrict).symm
  change eLpNorm P0 4 (S.measure.restrict Ω0) ≤ C*∑ j : Fin 2, eLpNorm (R0 j) 2 (S.measure.restrict Ω1) at hLocal
  rw [hRHS] at hLocal
  calc
    _ = eLpNorm P0 4 (S.measure.restrict Ω0) := hLHS
    _ ≤ _ := hLocal

#print axioms same_original_raw_actual_time_translated_smooth_regional_H1_L4

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 3500000 in
theorem same_original_raw_actual_translated_open_slab_smooth_H1_L4
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ)
      (side : Bool) (region : Set (ASDGeometry.Complement S.completion)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∀ (p0 : UnitS3 × Completion.PositiveTime)
      (hp0 : ASDGeometry.openEndMap (d := disk) side p0 ∉ Set.range (Completion.surfaceMap disk)),
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a : ℝ), 0 ≤ a → ∀ (T : ASDAdjoint.CovariantTensor S.bundle degree)
        (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      (∀ j : Fin 2, MemLp (fun q => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
          (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint T hT j.val q)) 2 S.measure) →
      eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (T q)‖) 4
            (S.measure.restrict (originalNativeEndOpenSlab S.completion side ((15/8)+a) ((17/8)+a))) ≤ C*∑ j : Fin 2,
        eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
            ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
              S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j.val q)‖) 2
                (S.measure.restrict (originalNativeEndOpenSlab S.completion side ((7/4)+a) ((9/4)+a))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro q0 degree side region hregion hread p0 hp0
  obtain ⟨C,hC,hCb⟩ := same_original_raw_actual_time_translated_smooth_regional_H1_L4
    S hS q0 degree side region hregion hread p0 hp0
  refine ⟨C,hC,?_⟩
  intro a ha T hT hJetMem
  obtain ⟨f,hsource,hf,hmetric,hforward,hBound⟩ := hCb a ha
  have h0 := original_actual_time_map_image_of_native_open_slab S.completion side a ha f hforward
    (15/8) (17/8) (by norm_num)
  have h1 := original_actual_time_map_image_of_native_open_slab S.completion side a ha f hforward
    (7/4) (9/4) (by norm_num)
  have hb := hBound T hT hJetMem
  rw [h0,h1] at hb
  exact hb

#print axioms same_original_raw_actual_translated_open_slab_smooth_H1_L4

end SameOriginalActualSmoothTranslatedRegionalH1L4

section OriginalNativeFirstJetOfHigherJet
set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1600000 in
theorem original_native_first_jet_of_actual_higher_jet
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) {degree : ℕ}
      (T : ASDAdjoint.CovariantTensor E degree)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (j : ℕ),
      AdjointHigherCovariantJets.smoothJetTensor E J g A D
        (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j)
        (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT j) 1 =
      AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT (j+1) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D degree T hT j
  rfl

#print axioms original_native_first_jet_of_actual_higher_jet
end OriginalNativeFirstJetOfHigherJet

section SameOriginalActualSmoothNativeEndTailL4
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 3200000 in
theorem same_original_raw_actual_end_tail_smooth_H1_L4
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ)
      (side : Bool) (region : Set (ASDGeometry.Complement S.completion)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle degree)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      (∀ j : Fin 2, MemLp (fun q => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
          (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint T hT j.val q)) 2 S.measure) →
      eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (T q)‖) 4
            (S.measure.restrict {q | ∃ (z : UnitS3 × Completion.PositiveTime)
              (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
                2 ≤ z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q}) ≤
        C*∑ j : Fin 2, eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint T hT j.val q)‖) 2 S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro q0 degree side region hregion hread
  let B : Set (ASDGeometry.Complement S.completion) := {q | ∃ (z : UnitS3 × Completion.PositiveTime)
    (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
      2 ≤ z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q}
  by_cases hex : ∃ p0 : UnitS3 × Completion.PositiveTime,
      ASDGeometry.openEndMap (d := disk) side p0 ∉ Set.range (Completion.surfaceMap disk)
  · obtain ⟨p0,hp0⟩ := hex
    obtain ⟨C,hC,hCb⟩ := same_original_raw_actual_translated_open_slab_smooth_H1_L4
      S hS q0 degree side region hregion hread p0 hp0
    let D : ℝ≥0∞ := (32*(5 : ℝ≥0∞)*C ^ 4)^(1/4 : ℝ)
    have hD : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hC))
    refine ⟨D,hD,?_⟩
    intro T hT hJetMem
    let R := fun (j : Fin 2) q => ‖CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
        (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint T hT j.val q)‖
    have hAES (j : Fin 2) : AEStronglyMeasurable (R j) S.measure := (hJetMem j).aestronglyMeasurable.norm
    let Ω0 := fun n : ℕ => originalNativeEndOpenSlab S.completion side ((15/8)+(n : ℝ)/8) ((17/8)+(n : ℝ)/8)
    let Ω1 := fun n : ℕ => originalNativeEndOpenSlab S.completion side ((7/4)+(n : ℝ)/8) ((9/4)+(n : ℝ)/8)
    have hcover : B ⊆ ⋃ n : ℕ, Ω0 n := by
      rintro q ⟨z,hz,ht,rfl⟩
      obtain ⟨n,hn⟩ := original_actual_native_end_time_at_least_two_has_translated_inner_open_slab
        S.completion side z ht hz
      exact Set.mem_iUnion.mpr ⟨n,hn⟩
    have hlocal (n : ℕ) : eLpNorm (R 0) 4 (S.measure.restrict (Ω0 n)) ≤
        C*(eLpNorm (R 0) 2 (S.measure.restrict (Ω1 n))+eLpNorm (R 1) 2 (S.measure.restrict (Ω1 n))) := by
      have hb := hCb ((n : ℝ)/8) (by positivity) T hT hJetMem
      change eLpNorm (R 0) 4 (S.measure.restrict (Ω0 n)) ≤ C*∑ j : Fin 2,
        eLpNorm (R j) 2 (S.measure.restrict (Ω1 n)) at hb
      rw [Fin.sum_univ_two] at hb
      exact hb
    have ht := original_countable_regional_H1_L4_bound_by_finite_outer_multiplicity
      S.measure Ω0 Ω1 B hcover
        (fun n => (original_native_end_open_slab_isOpen S.completion side _ _).measurableSet) 5
          (fun q s => original_actual_outer_translated_native_slabs_have_finite_multiplicity S.completion side q s)
            (R 0) (R 1) (hAES 0) (hAES 1) C hlocal
    change eLpNorm (R 0) 4 (S.measure.restrict B) ≤ D*∑ j : Fin 2, eLpNorm (R j) 2 S.measure
    rw [Fin.sum_univ_two]
    exact ht
  · have hB : B = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro q ⟨z,hz,_,_⟩
      exact hex ⟨z,hz⟩
    refine ⟨0,by norm_num,?_⟩
    intro T hT hJetMem
    change eLpNorm _ 4 (S.measure.restrict B) ≤ _
    simp [hB]

#print axioms same_original_raw_actual_end_tail_smooth_H1_L4
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_NATIVE_SMOOTH_TENSOR_END_TAIL_H1_L4_FROM_ITS_SAME_ZERO_AND_FIRST_NATIVE_JET_GLOBAL_L2_NO_ORBIFOLD_CORE_ASSUMPTION_OR_EXTRA_FULL_AXIS_PULLBACK_SMOOTHNESS_NOT_YET_HIGHER_JET_GLOBAL_APPLICATION_NOT_PASS"
end SameOriginalActualSmoothNativeEndTailL4


section SameOriginalGlobalSmoothNativeH1L4
set_option synthInstance.maxHeartbeats 230000 in
set_option maxHeartbeats 4000000 in
theorem same_original_raw_global_smooth_native_H1_L4
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degree : ℕ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle degree)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      (∀ j : Fin 2, MemLp (fun q => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
          (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint T hT j.val q)) 2 S.measure) →
      eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (T q)‖) 4 S.measure ≤
        C*∑ j : Fin 2, eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint T hT j.val q)‖) 2 S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro degree
  classical
  by_cases hex : Nonempty (ASDGeometry.Complement S.completion)
  · let q0 : ASDGeometry.Complement S.completion := Classical.choice hex
    let region : Bool → Set (ASDGeometry.Complement S.completion) := fun side =>
      Subtype.val ⁻¹' (ASDGeometry.openEndMap (d := disk) side ''
        {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val})
    have hregion (side : Bool) : IsOpen (region side) := by
      have hE : IsOpenEmbedding (ASDGeometry.openEndMap (d := disk) side) := by
        cases side
        · exact S.completion.innerOpenEnd_openEmbedding
        · exact S.completion.outerOpenEnd_openEmbedding
      have ht : IsOpen {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val} :=
        isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
      exact (hE.isOpenMap _ ht).preimage continuous_subtype_val
    have hread (side : Bool) (q : ASDGeometry.Complement S.completion) :
        q ∈ region side ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q := by
      constructor
      · rintro ⟨z,hz,hzq⟩
        have hOff : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) := by
          rw [hzq]
          exact q.property
        exact ⟨z,hOff,hz,Subtype.ext hzq⟩
      · rintro ⟨z,hz,ht,rfl⟩
        exact ⟨z,ht,rfl⟩
    let tail : Bool → Set (ASDGeometry.Complement S.completion) := fun side =>
      {q | ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          2 ≤ z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q}
    have hEnds (side : Bool) := same_original_raw_actual_end_tail_smooth_H1_L4
      S hS q0 degree side (region side) (hregion side) (hread side)
    choose C hC hBound using hEnds
    obtain ⟨A,hA,hAb⟩ := same_original_raw_compact_ambient_inside_open_has_regional_native_H1_L4_bound
      S hS q0 degree (originalCompletionCompactBody disk 2) Set.univ
        (original_completion_compact_body_isCompact disk 2) isOpen_univ (Set.subset_univ _)
    let V : Option Bool → Set (ASDGeometry.Complement S.completion) := fun i =>
      match i with
      | none => {q | q.val ∈ originalCompletionCompactBody disk 2}
      | some side => tail side
    let coeff : Option Bool → ℝ≥0∞ := fun i =>
      match i with
      | none => A
      | some side => C side
    have hCoeff (i : Option Bool) : coeff i ≠ ⊤ := by
      cases i with
      | none => exact hA
      | some side => exact hC side
    have hcover : (Set.univ : Set (ASDGeometry.Complement S.completion)) ⊆
        ⋃ i ∈ (Finset.univ : Finset (Option Bool)), V i := by
      intro q _
      by_cases hbody : q.val ∈ originalCompletionCompactBody disk 2
      · exact Set.mem_iUnion.mpr ⟨none,Set.mem_iUnion.mpr ⟨Finset.mem_univ _,hbody⟩⟩
      · obtain ⟨side,z,ht,hzq⟩ := original_completion_outside_compact_body_on_original_open_end
          S.completion 2 (by norm_num) q hbody
        have hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) := by
          rw [hzq]
          exact q.property
        exact Set.mem_iUnion.mpr ⟨some side,Set.mem_iUnion.mpr
          ⟨Finset.mem_univ _,z,hz,ht.le,Subtype.ext hzq⟩⟩
    refine ⟨(∑ i : Option Bool, coeff i^4)^(1/4 : ℝ),
      ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.sum_ne_top.mpr (fun i _ => ENNReal.pow_ne_top (hCoeff i))),?_⟩
    intro T hT hJetMem
    let R := fun (j : Fin 2) q => ‖CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
        (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint T hT j.val q)‖
    have hNormMem (j : Fin 2) : MemLp (R j) 2 S.measure := (hJetMem j).norm
    have hBody := hAb T hT (fun j => by
      change MemLp (R j) 2 (S.measure.restrict Set.univ)
      rw [Measure.restrict_univ]
      exact hNormMem j)
    have hb (i : Option Bool) (_ : i ∈ (Finset.univ : Finset (Option Bool))) :
        eLpNorm (R 0) 4 (S.measure.restrict (V i)) ≤ coeff i*∑ j : Fin 2, eLpNorm (R j) 2 S.measure := by
      cases i with
      | none =>
        change eLpNorm (R 0) 4 (S.measure.restrict (V none)) ≤
          coeff none*∑ j : Fin 2, eLpNorm (R j) 2 (S.measure.restrict Set.univ) at hBody
        rw [Measure.restrict_univ] at hBody
        exact hBody
      | some side => exact hBound side T hT hJetMem
    have h := original_finite_regional_L4_bound_by_same_norm S.measure (R 0)
      (hNormMem 0).aestronglyMeasurable Finset.univ V Set.univ hcover coeff
        (∑ j : Fin 2, eLpNorm (R j) 2 S.measure) hb
    rw [Measure.restrict_univ] at h
    change eLpNorm (R 0) 4 S.measure ≤
      (∑ i : Option Bool, coeff i^4)^(1/4 : ℝ)*∑ j : Fin 2, eLpNorm (R j) 2 S.measure
    exact h
  · letI : IsEmpty (ASDGeometry.Complement S.completion) := not_nonempty_iff.mp hex
    refine ⟨0,by simp,?_⟩
    intro T hT hJetMem
    simp

#print axioms same_original_raw_global_smooth_native_H1_L4
run_cmd Lean.logInfo "AGY30:ACTUAL_RAW_GLOBAL_NATIVE_SMOOTH_TENSOR_H1_L4_FROM_ITS_SAME_ZERO_FIRST_COVARIANT_JET_L2_WITHOUT_ORBIFOLD_CORE_OR_NONEMPTY_ASSUMPTION_SAME_BODY_AND_TWO_ENDS_MEASURE_NO_HIGHER_ORDER_NOT_YET_HIGHER_JET_CORE_COMPLETION_APPLICATION_NOT_PASS"
end SameOriginalGlobalSmoothNativeH1L4


section SameOriginalActualCoreHigherNativeJetL4
set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 4000000 in
theorem same_original_raw_actual_core_higher_native_jet_L4_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degree j : ℕ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ), j+1 ≤ k →
    ∀ c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k,
      eLpNorm (fun q => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
          (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint c.val.val c.val.property.1 j q)) 4 S.measure ≤
        C*ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint degree k c‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro degree j
  obtain ⟨C,hC,hCb⟩ := same_original_raw_global_smooth_native_H1_L4 S hS (CovariantSobolev.tensorRank degree j)
  refine ⟨C*2,ENNReal.mul_ne_top hC (by norm_num),?_⟩
  intro k hk c
  let Tj := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint c.val.val c.val.property.1 j
  have hTj : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Tj :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint c.val.val c.val.property.1 j
  let N := ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint degree k c‖
  let V := fun (i : Fin 2) q => CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint Tj hTj i.val q)
  have hOne (i : Fin 2) : eLpNorm (V i) 2 S.measure ≤ N := by
    fin_cases i
    · exact original_core_native_jet_L2_le_actual_full_jet_norm S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint degree k c ⟨j,by omega⟩
    · have he := original_native_first_jet_of_actual_higher_jet S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint c.val.val c.val.property.1 j
      dsimp only [V,Tj,hTj]
      rw [he]
      exact original_core_native_jet_L2_le_actual_full_jet_norm S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint degree k c ⟨j+1,by omega⟩
  have hMem (i : Fin 2) : MemLp (V i) 2 S.measure := (hOne i).trans_lt ENNReal.ofReal_lt_top
  have hNormBound (i : Fin 2) : eLpNorm (fun q => ‖V i q‖) 2 S.measure ≤ N :=
    (eLpNorm_norm _ (hMem i).aestronglyMeasurable).trans_le (hOne i)
  have hsum : (∑ i : Fin 2, eLpNorm (fun q => ‖V i q‖) 2 S.measure) ≤ 2*N := by
    calc
      _ ≤ ∑ _i : Fin 2, N := Finset.sum_le_sum (fun i _ => hNormBound i)
      _ = _ := by simp [Fin.sum_univ_two,two_mul]
  have hb := hCb Tj hTj hMem
  have hzero : MemLp (fun q => CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
        (Tj q)) 2 S.measure := hMem 0
  calc
    _ = eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
          (Tj q)‖) 4 S.measure := (eLpNorm_norm _ hzero.aestronglyMeasurable).symm
    _ ≤ C*∑ i : Fin 2, eLpNorm (fun q => ‖V i q‖) 2 S.measure := hb
    _ ≤ C*(2*N) := mul_le_mul_of_nonneg_left hsum zero_le
    _ = _ := by ring

#print axioms same_original_raw_actual_core_higher_native_jet_L4_bound
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_CORE_JTH_NATIVE_CFC_JET_GLOBAL_L4_FROM_SAME_FULL_JET_NORM_WHEN_J_PLUS_ONE_LE_K_ONE_FINITE_CONSTANT_BEFORE_K_AND_CORE_ALL_RANKS_ACTUAL_NESTED_JET_IDENTITY_NO_ORBIFOLD_DERIVATIVE_CORE_OR_EXTRA_REGULARITY_ASSUMPTION_NOT_COMPLETION_COMPONENT_OR_SCALAR_SECOND_ORDER_INVERSE_YET_NOT_PASS"
end SameOriginalActualCoreHigherNativeJetL4


section SameOriginalActualSobolevHigherJetL4
set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 3500000 in
theorem same_original_raw_actual_Sobolev_higher_jet_L4_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degree j : ℕ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ) (hk : j+1 ≤ k),
      ∀ a : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k,
        eLpNorm (a.val (⟨j,by omega⟩ : Fin (k+1))) 4 S.measure ≤ C*ENNReal.ofReal ‖a.val‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro degree j
  obtain ⟨C,hC,hCb⟩ := same_original_raw_actual_core_higher_native_jet_L4_bound S hS degree j
  refine ⟨C,hC,?_⟩
  intro k hk a
  let idx : Fin (k+1) := ⟨j,by omega⟩
  let R := Set.range (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint degree k)
  let proj : ASDDomains.JetSpace S.measure degree k →
      Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degree j) 2 S.measure :=
    fun x => x idx
  have hproj : Continuous proj := PiLp.continuous_apply 2 _ idx
  have hCore : ∀ x ∈ R, eLpNorm (proj x) 4 S.measure ≤ C*ENNReal.ofReal ‖x‖ := by
    rintro x ⟨c,rfl⟩
    have hFn : (fun q => (proj (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k c)) q) =ᵐ[S.measure]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) c.val.val j :=
      (c.val.property.2 idx).coeFn_toLp
    have he := original_smooth_native_jet_readout_is_actual_weighted_jet S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint c.val.val c.val.property.1 j
    rw [← he] at hFn
    rw [eLpNorm_congr_ae hFn]
    exact hCb k hk c
  have hb := original_full_jet_closure_retains_exact_regional_Lp_bound S.measure S.measure le_rfl
    R proj hproj 4 C hC hCore a.val a.property
  exact hb

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 2200000 in
theorem same_original_raw_actual_Sobolev_higher_jet_memLp_four
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degree j k : ℕ) (hk : j+1 ≤ k)
      (a : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k),
      MemLp (a.val (⟨j,by omega⟩ : Fin (k+1))) 4 S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro degree j k hk a
  obtain ⟨C,hC,hCb⟩ := same_original_raw_actual_Sobolev_higher_jet_L4_bound S hS degree j
  exact (hCb k hk a).trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top))

#print axioms same_original_raw_actual_Sobolev_higher_jet_L4_bound
#print axioms same_original_raw_actual_Sobolev_higher_jet_memLp_four
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_FULL_JET_SOBOLEV_CLOSURE_JTH_ACTUAL_L2_COMPONENT_IS_GLOBAL_L4_WITH_EXACT_UNIFORM_FULL_JET_NORM_BOUND_WHEN_J_PLUS_ONE_LE_K_BY_ACTUAL_L2_LIMIT_FATOU_NO_PREFERRED_DERIVATIVE_REPRESENTATIVE_OR_EXTRA_ORDER_NOT_ORIGINAL_SCALAR_SECOND_ORDER_OPERATOR_INVERSE_NOT_PASS"
end SameOriginalActualSobolevHigherJetL4


section SameOriginalActualSobolevJetBilinearL2
set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 3500000 in
theorem same_original_raw_actual_Sobolev_jet_bilinear_L2_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degreeA jA degreeB jB : ℕ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (kA : ℕ) (hkA : jA+1 ≤ kA) (kB : ℕ) (hkB : jB+1 ≤ kB)
        (a : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degreeA kA)
        (b : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degreeB kB)
        (H : Type v) [NormedAddCommGroup H] [NormedSpace ℝ H]
        (B : CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degreeA jA →L[ℝ]
          CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degreeB jB →L[ℝ] H),
        MemLp (fun q => B (a.val (⟨jA,by omega⟩ : Fin (kA+1)) q)
          (b.val (⟨jB,by omega⟩ : Fin (kB+1)) q)) 2 S.measure ∧
        eLpNorm (fun q => B (a.val (⟨jA,by omega⟩ : Fin (kA+1)) q)
          (b.val (⟨jB,by omega⟩ : Fin (kB+1)) q)) 2 S.measure ≤
            C*‖B‖ₑ*ENNReal.ofReal ‖a.val‖*ENNReal.ofReal ‖b.val‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI := originalLpFourFourTwoHolder
  intro degreeA jA degreeB jB
  obtain ⟨CA,hCA,hAb⟩ := same_original_raw_actual_Sobolev_higher_jet_L4_bound S hS degreeA jA
  obtain ⟨CB,hCB,hBb⟩ := same_original_raw_actual_Sobolev_higher_jet_L4_bound S hS degreeB jB
  refine ⟨CA*CB,ENNReal.mul_ne_top hCA hCB,?_⟩
  intro kA hkA kB hkB a b H _ _ B
  let idxA : Fin (kA+1) := ⟨jA,by omega⟩
  let idxB : Fin (kB+1) := ⟨jB,by omega⟩
  have hA : MemLp (a.val idxA) 4 S.measure :=
    same_original_raw_actual_Sobolev_higher_jet_memLp_four S hS degreeA jA kA hkA a
  have hB : MemLp (b.val idxB) 4 S.measure :=
    same_original_raw_actual_Sobolev_higher_jet_memLp_four S hS degreeB jB kB hkB b
  refine ⟨B.memLp_of_bilin 2 hA hB,?_⟩
  calc
    _ ≤ ‖B‖ₑ*eLpNorm (a.val idxA) 4 S.measure*eLpNorm (b.val idxB) 4 S.measure :=
      eLpNorm_le_enorm_mul_eLpNorm_mul_eLpNorm B hA.aestronglyMeasurable hB.aestronglyMeasurable
    _ ≤ ‖B‖ₑ*(CA*ENNReal.ofReal ‖a.val‖)*(CB*ENNReal.ofReal ‖b.val‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hAb kA hkA a) zero_le) (hBb kB hkB b) zero_le zero_le
    _ = _ := by ring

#print axioms same_original_raw_actual_Sobolev_jet_bilinear_L2_bound
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_SOBOLEV_JET_BILINEAR_PRODUCTS_L4_TIMES_L4_TO_L2_AT_JA_PLUS_ONE_LE_KA_JB_PLUS_ONE_LE_KB_WITH_UNIFORM_SAME_FULL_JET_NORM_BOUND_AND_LITERAL_SAME_COMPONENT_VALUES_NO_INDEPENDENT_PRODUCT_SUPPLIER_OR_ORDER_INCREASE_NOT_SCALAR_NATIVE_LEIBNIZ_OR_SECOND_ORDER_OPERATOR_INVERSE_NOT_PASS"
end SameOriginalActualSobolevJetBilinearL2


section SameOriginalPhysicalCarrierGlobalL4CLM
attribute [local instance] originalLpFourNormedFact
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 3500000 in
theorem same_original_raw_physical_carrier_has_global_L4_clm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degree k : ℕ), 1 ≤ k →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (enc : X ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k)
      (read : X → ASDAdjoint.CovariantTensor S.bundle degree),
      (∀ x, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k S.weight (enc x) (read x)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
    ∃ Z : X →L[ℝ] Lp (CovariantSobolev.JetValue
        (n := 4) (r := ASDDomains.coefficientDimension) degree 0) 4 S.measure,
      ∀ x, (fun q => Z x q) =ᵐ[S.measure] fun q =>
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
          ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (read x q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro degree k hk X _ _ enc read hPhys hlin
  obtain ⟨J,hJi,hJval,hJrange,hJclosed⟩ := original_carrier_full_jet_clm S.bundle S.adjoint
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume
      degree k S.weight (fun q => (hW.1.2.1 q).1.ne') X enc read hPhys hlin
  obtain ⟨C,hC,hCb⟩ := same_original_raw_global_weighted_physical_L4_bound S hS hW degree
  let F := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degree 0
  let f : X → ASDGeometry.Complement S.completion → F := fun x q =>
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (read x q)
  have hf (x : X) : MemLp (f x) 4 S.measure :=
    (hCb k hk (enc x) (read x) (hPhys x)).trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top))
  have hread0 : read (0 : X) = 0 := by
    have h0 : read (0 : X) = read 0+read 0 := by
      simpa only [one_smul ℝ (0 : X),zero_add,one_smul ℝ (read (0 : X))] using hlin 0 0 1
    exact add_left_cancel (h0.symm.trans (add_zero (read 0)).symm)
  have hreadAdd (x y : X) : read (x+y) = read x+read y := by
    simpa only [one_smul ℝ y,one_smul ℝ (read y)] using hlin x y 1
  have hreadSmul (c : ℝ) (x : X) : read (c•x) = c•read x := by
    simpa only [zero_add,hread0] using hlin 0 x c
  have hfAdd (x y : X) : f (x+y) = f x+f y := by
    funext q
    dsimp only [f]
    rw [hreadAdd]
    simp only [Pi.add_apply,map_add]
  have hfSmul (c : ℝ) (x : X) : f (c•x) = c•f x := by
    funext q
    dsimp only [f]
    rw [hreadSmul]
    simp only [Pi.smul_apply,map_smul]
  let L : X →ₗ[ℝ] Lp F 4 S.measure := {
    toFun := fun x => (hf x).toLp (f x)
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [(hf (x+y)).coeFn_toLp,(hf x).coeFn_toLp,(hf y).coeFn_toLp,
        Lp.coeFn_add ((hf x).toLp (f x)) ((hf y).toLp (f y))] with q hxy hx hy hadd
      rw [hxy,hadd]
      simp only [Pi.add_apply]
      rw [hx,hy]
      exact congrFun (hfAdd x y) q
    map_smul' := by
      intro c x
      apply Lp.ext
      filter_upwards [(hf (c•x)).coeFn_toLp,(hf x).coeFn_toLp,
        Lp.coeFn_smul c ((hf x).toLp (f x))] with q hcx hx hsmul
      change ((hf (c•x)).toLp (f (c•x))) q = (c • (hf x).toLp (f x)) q
      rw [hcx,hsmul]
      simp only [Pi.smul_apply]
      rw [hx]
      exact congrFun (hfSmul c x) q }
  have hNorm (x : X) : ‖L x‖ ≤ (C.toReal*‖J‖)*‖x‖ := by
    have hb := hCb k hk (enc x) (read x) (hPhys x)
    rw [← hJval x] at hb
    calc
      ‖L x‖ = (eLpNorm (f x) 4 S.measure).toReal := Lp.norm_toLp (f x) (hf x)
      _ ≤ (C*ENNReal.ofReal ‖J x‖).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hb
      _ = C.toReal*‖J x‖ := by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _)]
      _ ≤ C.toReal*(‖J‖*‖x‖) := by gcongr; exact J.le_opNorm x
      _ = _ := (mul_assoc _ _ _).symm
  refine ⟨L.mkContinuous (C.toReal*‖J‖) hNorm,?_⟩
  intro x
  exact (hf x).coeFn_toLp


#print axioms same_original_raw_physical_carrier_has_global_L4_clm
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_PHYSICAL_CARRIER_GLOBAL_L4_CONTINUOUS_LINEAR_MAP_AT_EVERY_K_AT_LEAST_ONE_LITERAL_READOUT_AE_VALUES_ORIGINAL_ENC_HOMEOMORPHISM_AND_READ_LINEARITY_ONLY_SAME_FULL_JET_CLM_NO_CHANGED_TOPOLOGY_OR_ADDED_PRODUCT_SUPPLIER_NOT_FULL_HIGHER_NONLINEAR_GAUGE_OR_INVERSE_NOT_PASS"
end SameOriginalPhysicalCarrierGlobalL4CLM

section SameOriginalPhysicalCarrierBilinearL2
attribute [local instance] originalLpFourNormedFact
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 3500000 in
theorem same_original_raw_physical_carriers_have_actual_bilinear_L2_map
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degreeA kA degreeB kB : ℕ), 1 ≤ kA → 1 ≤ kB →
    ∀ (X Y H : Type v)
      [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [NormedAddCommGroup H] [NormedSpace ℝ H]
      (encX : X ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degreeA kA)
      (encY : Y ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degreeB kB)
      (readX : X → ASDAdjoint.CovariantTensor S.bundle degreeA)
      (readY : Y → ASDAdjoint.CovariantTensor S.bundle degreeB),
      (∀ x, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degreeA kA S.weight (encX x) (readX x)) →
      (∀ y, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degreeB kB S.weight (encY y) (readY y)) →
      (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
      (∀ x y (c : ℝ), readY (x+c•y) = readY x+c•readY y) →
    ∀ B : CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degreeA 0 →L[ℝ]
      CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degreeB 0 →L[ℝ] H,
    ∃ N : X →L[ℝ] Y →L[ℝ] Lp H 2 S.measure,
      ∀ x y, (fun q => N x y q) =ᵐ[S.measure] fun q => B
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
          ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (readX x q))
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
          ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (readY y q)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro degreeA kA degreeB kB hkA hkB X Y H _ _ _ _ _ _ encX encY readX readY hPX hPY hLX hLY B
  obtain ⟨ZX,hZX⟩ := same_original_raw_physical_carrier_has_global_L4_clm
    S hS hW degreeA kA hkA X encX readX hPX hLX
  obtain ⟨ZY,hZY⟩ := same_original_raw_physical_carrier_has_global_L4_clm
    S hS hW degreeB kB hkB Y encY readY hPY hLY
  refine ⟨(originalL4L4BilinearToL2 S.measure B).bilinearComp ZX ZY,?_⟩
  intro x y
  have hv := originalL4L4BilinearToL2_has_actual_ae_value S.measure B (ZX x) (ZY y)
  filter_upwards [hv,hZX x,hZY y] with q hq hx hy
  change originalL4L4BilinearToL2 S.measure B (ZX x) (ZY y) q = _
  exact hq.trans (congrArg₂ (fun a b => B a b) hx hy)

#print axioms same_original_raw_physical_carriers_have_actual_bilinear_L2_map
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_PHYSICAL_CARRIERS_KA_KB_AT_LEAST_ONE_HAVE_BOUNDED_BILINEAR_L2_PRODUCT_MAP_WITH_LITERAL_ORIGINAL_PHYSICAL_CFC_READOUT_VALUES_SUPPLIED_BY_THE_SAME_RAW_NO_NEW_MULTIPLICATION_OPERATOR_OR_ORDER_ASSUMPTION_NOT_FULL_NATIVE_LEIBNIZ_HIGHER_GAUGE_OR_SCALAR_INVERSE_NOT_PASS"
end SameOriginalPhysicalCarrierBilinearL2


section OriginalL2CLMToL4CLM
universe w z
attribute [local instance] originalLpFourNormedFact
set_option maxHeartbeats 1600000 in
theorem original_L2_clm_with_global_L4_bound_has_same_value_L4_clm
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    {X : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Type z} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Z : X →L[ℝ] Lp F 2 μ) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hBound : ∀ x, eLpNorm (Z x) 4 μ ≤ C*ENNReal.ofReal ‖x‖) :
    ∃ W : X →L[ℝ] Lp F 4 μ,
      (∀ x, (fun q => W x q) =ᵐ[μ] fun q => Z x q) ∧ ‖W‖ ≤ C.toReal := by
  have hf (x : X) : MemLp (Z x) 4 μ :=
    (hBound x).trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top))
  let L : X →ₗ[ℝ] Lp F 4 μ := {
    toFun := fun x => (hf x).toLp (Z x)
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [(hf (x+y)).coeFn_toLp,(hf x).coeFn_toLp,(hf y).coeFn_toLp,
        Lp.coeFn_add ((hf x).toLp (Z x)) ((hf y).toLp (Z y)),Lp.coeFn_add (Z x) (Z y)]
          with q hxy hx hy hfour htwo
      rw [hxy,hfour]
      simp only [Pi.add_apply]
      rw [hx,hy]
      exact (congrArg (fun f : Lp F 2 μ => f q) (Z.map_add x y)).trans htwo
    map_smul' := by
      intro c x
      apply Lp.ext
      filter_upwards [(hf (c•x)).coeFn_toLp,(hf x).coeFn_toLp,
        Lp.coeFn_smul c ((hf x).toLp (Z x)),Lp.coeFn_smul c (Z x)]
          with q hcx hx hfour htwo
      change ((hf (c•x)).toLp (Z (c•x))) q = (c • (hf x).toLp (Z x)) q
      rw [hcx,hfour]
      simp only [Pi.smul_apply]
      rw [hx]
      exact (congrArg (fun f : Lp F 2 μ => f q) (Z.map_smul c x)).trans htwo }
  have hNorm (x : X) : ‖L x‖ ≤ C.toReal*‖x‖ := by
    calc
      _ = (eLpNorm (Z x) 4 μ).toReal := Lp.norm_toLp _ (hf x)
      _ ≤ (C*ENNReal.ofReal ‖x‖).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) (hBound x)
      _ = _ := by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _)]
  refine ⟨L.mkContinuous C.toReal hNorm,?_,?_⟩
  · intro x
    exact (hf x).coeFn_toLp
  · exact ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg hNorm

#print axioms original_L2_clm_with_global_L4_bound_has_same_value_L4_clm
end OriginalL2CLMToL4CLM


section SameOriginalCarrierHigherJetL4CLM
attribute [local instance] originalLpFourNormedFact
set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 3500000 in
theorem same_original_raw_carrier_has_actual_higher_jet_L4_clm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degree j k : ℕ) (hk : j+1 ≤ k)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (enc : X ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k)
      (read : X → ASDAdjoint.CovariantTensor S.bundle degree),
      (∀ x, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k S.weight (enc x) (read x)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
    ∃ Z : X →L[ℝ] Lp (CovariantSobolev.JetValue
        (n := 4) (r := ASDDomains.coefficientDimension) degree j) 4 S.measure,
      ∀ x, (fun q => Z x q) =ᵐ[S.measure] fun q =>
        (enc x).val (⟨j,by omega⟩ : Fin (k+1)) q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro degree j k hk X _ _ enc read hPhys hlin
  obtain ⟨J,hJi,hJval,hJrange,hJclosed⟩ := original_carrier_full_jet_clm S.bundle S.adjoint
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume
      degree k S.weight (fun q => (hW.1.2.1 q).1.ne') X enc read hPhys hlin
  obtain ⟨C,hC,hCb⟩ := same_original_raw_actual_Sobolev_higher_jet_L4_bound S hS degree j
  let idx : Fin (k+1) := ⟨j,by omega⟩
  let Z2 : X →L[ℝ] Lp (CovariantSobolev.JetValue
      (n := 4) (r := ASDDomains.coefficientDimension) degree j) 2 S.measure :=
    (PiLp.proj (𝕜 := ℝ) 2 _ idx).comp J
  have hBound (x : X) : eLpNorm (Z2 x) 4 S.measure ≤
      (C*ENNReal.ofReal ‖J‖)*ENNReal.ofReal ‖x‖ := by
    have hb := hCb k hk (enc x)
    rw [← hJval x] at hb
    change eLpNorm (Z2 x) 4 S.measure ≤ C*ENNReal.ofReal ‖J x‖ at hb
    calc
      _ ≤ C*ENNReal.ofReal ‖J x‖ := hb
      _ ≤ C*ENNReal.ofReal (‖J‖*‖x‖) :=
        mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (J.le_opNorm x)) zero_le
      _ = _ := by rw [ENNReal.ofReal_mul (norm_nonneg _)];ring
  obtain ⟨W,hVal,hNorm⟩ := original_L2_clm_with_global_L4_bound_has_same_value_L4_clm
    S.measure Z2 (C*ENNReal.ofReal ‖J‖) (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hBound
  refine ⟨W,?_⟩
  intro x
  have hx := hVal x
  change (fun q => W x q) =ᵐ[S.measure] fun q => (J x idx) q at hx
  rw [hJval x] at hx
  exact hx

#print axioms same_original_raw_carrier_has_actual_higher_jet_L4_clm
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_CARRIER_HAS_BOUNDED_LINEAR_GLOBAL_L4_JTH_FULL_JET_READOUT_WHEN_J_PLUS_ONE_LE_K_WITH_LITERAL_SAME_ENCODED_JET_COMPONENT_AE_VALUES_ORIGINAL_HOMEOMORPHISM_READ_LINEARITY_AND_FULL_JET_CLM_NO_EXTRA_OPERATOR_ASSUMPTION_OR_TOPOLOGY_CHANGE_NOT_YET_NATIVE_SECOND_ORDER_GREEN_INVERSE_NOT_PASS"
end SameOriginalCarrierHigherJetL4CLM


section SameOriginalHigherJetCarrierBilinearL2
attribute [local instance] originalLpFourNormedFact
set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 3500000 in
theorem same_original_raw_carriers_have_actual_higher_jet_bilinear_L2_map
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degreeA jA kA degreeB jB kB : ℕ) (hkA : jA+1 ≤ kA) (hkB : jB+1 ≤ kB),
    ∀ (X Y H : Type v)
      [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [NormedAddCommGroup H] [NormedSpace ℝ H]
      (encX : X ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degreeA kA)
      (encY : Y ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degreeB kB)
      (readX : X → ASDAdjoint.CovariantTensor S.bundle degreeA)
      (readY : Y → ASDAdjoint.CovariantTensor S.bundle degreeB),
      (∀ x, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degreeA kA S.weight (encX x) (readX x)) →
      (∀ y, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degreeB kB S.weight (encY y) (readY y)) →
      (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
      (∀ x y (c : ℝ), readY (x+c•y) = readY x+c•readY y) →
    ∀ B : CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degreeA jA →L[ℝ]
      CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degreeB jB →L[ℝ] H,
    ∃ N : X →L[ℝ] Y →L[ℝ] Lp H 2 S.measure,
      ∀ x y, (fun q => N x y q) =ᵐ[S.measure] fun q => B
        ((encX x).val (⟨jA,by omega⟩ : Fin (kA+1)) q)
        ((encY y).val (⟨jB,by omega⟩ : Fin (kB+1)) q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro degreeA jA kA degreeB jB kB hkA hkB X Y H _ _ _ _ _ _ encX encY readX readY hPX hPY hLX hLY B
  obtain ⟨ZX,hZX⟩ := same_original_raw_carrier_has_actual_higher_jet_L4_clm
    S hS hW degreeA jA kA hkA X encX readX hPX hLX
  obtain ⟨ZY,hZY⟩ := same_original_raw_carrier_has_actual_higher_jet_L4_clm
    S hS hW degreeB jB kB hkB Y encY readY hPY hLY
  refine ⟨(originalL4L4BilinearToL2 S.measure B).bilinearComp ZX ZY,?_⟩
  intro x y
  have hv := originalL4L4BilinearToL2_has_actual_ae_value S.measure B (ZX x) (ZY y)
  filter_upwards [hv,hZX x,hZY y] with q hq hx hy
  change originalL4L4BilinearToL2 S.measure B (ZX x) (ZY y) q = _
  exact hq.trans (congrArg₂ (fun a b => B a b) hx hy)


#print axioms same_original_raw_carriers_have_actual_higher_jet_bilinear_L2_map
run_cmd Lean.logInfo "AGY30:ORIGINAL_CARRIERS_ACTUAL_ENCODED_JET_COMPONENTS_HAVE_BOUNDED_BILINEAR_L2_MAP_AT_JA_PLUS_ONE_LE_KA_JB_PLUS_ONE_LE_KB_LITERAL_AE_ORIGINAL_COMPONENT_VALUES_NO_CHANGED_NORMS_TOPOLOGY_OR_ORDER_NOT_YET_ACTUAL_PHYSICAL_COVARIANT_LEIBNIZ_OR_NATIVE_SCALAR_LY_INVERSE_NOT_PASS"
end SameOriginalHigherJetCarrierBilinearL2

end KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
