import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSourceSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherScalarReadouts

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSupportGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationHigherScalarReadouts
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSupportedTensorReadouts

universe u v w

/-- An original real coefficient is recovered from its same measured product
with a measured nonzero row. Both values in the conclusion are unchanged. -/
theorem same_real_coefficient_is_measurable_where_its_measured_row_is_nonzero
    {P F : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : Measure P) (b : P → F) (c : P → ℝ)
    (hb : AEStronglyMeasurable b μ)
    (hProduct : AEStronglyMeasurable (fun q => c q • b q) μ)
    (U : Set P) (hU : MeasurableSet U)
    (hNonzero : ∀ q ∈ U, b q ≠ 0) :
    AEStronglyMeasurable c (μ.restrict U) := by
  have hInner : AEStronglyMeasurable (fun q => inner ℝ (b q) (c q • b q)) μ :=
    (continuous_inner : Continuous (fun z : F × F => inner ℝ z.1 z.2)).comp_aestronglyMeasurable
      (hb.prodMk hProduct)
  have hRecovered := (hb.norm.pow 2).inv₀.mul hInner
  apply hRecovered.restrict.congr
  filter_upwards [ae_restrict_mem hU] with q hq
  have hn : ‖b q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hNonzero q hq))
  change (‖b q‖ ^ 2)⁻¹ * inner ℝ (b q) (c q • b q) = c q
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  calc
    (‖b q‖ ^ 2)⁻¹ * (c q * ‖b q‖ ^ 2) =
        c q * ((‖b q‖ ^ 2)⁻¹ * ‖b q‖ ^ 2) := by ring
    _ = c q := by rw [inv_mul_cancel₀ hn, mul_one]

/-- Every original smooth real tensor coordinate is measurable on the exact
support of the existing source cores. The countable cover consists of those
same cores, and the coefficient is recovered from its actual products. No
claim that this support has full measure is made. -/
theorem same_smooth_real_tensor_coordinate_is_measurable_on_actual_source_support
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (m p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial P ℝ) p),
      CovariantSobolev.SmoothTensor ℝ T →
      ∀ α : Fin p → Fin 4,
        AEStronglyMeasurable
          (fun q => T q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (α i)))
          (S.measure.restrict (actualSourceCoreCommonZeroSet S m)ᶜ) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro TY hTY IY targetFrame hRead m p T hT α
  let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint m
  let V := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0
  let c (q : P) : ℝ :=
    T q (fun i => CovariantSobolev.metricFrame S.metricData.metric q (α i))
  have hLocal (b : Core) : AEStronglyMeasurable c
      (S.measure.restrict {q | originalZeroRead S 1 b.val.val q ≠ 0}) := by
    let w (q : P) : V := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) b.val.val 0 q
    have hw : AEStronglyMeasurable w S.measure := (b.val.property.2 (0 : Fin (m + 1))).aestronglyMeasurable
    have hProd : AEStronglyMeasurable (fun q => c q • w q) S.measure := by
      have hp := same_smooth_scalar_tensor_multiplies_every_admitted_original_jet_measurably
        S hGeom TY hTY IY targetFrame hRead m b p T hT α (0 : Fin (m + 1)) V
          (ContinuousLinearMap.id ℝ V)
      change AEStronglyMeasurable (fun q => c q • w q) S.measure at hp
      exact hp
    have hO : IsOpen {q | originalZeroRead S 1 b.val.val q ≠ 0} := by
      simpa only [Set.compl_setOf, norm_eq_zero] using
        (isClosed_eq (originalZeroRead_norm_continuous S 1 b.val.val b.val.property.1)
          (continuous_const : Continuous (fun _ : P => (0 : ℝ)))).isOpen_compl
    apply same_real_coefficient_is_measurable_where_its_measured_row_is_nonzero
      S.measure w c hw hProd _ hO.measurableSet
    intro q hq
    change CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) b.val.val 0 q ≠ 0
    rwa [← originalZeroRead_eq_zero_weightedJet S 1 b.val.val q]
  obtain ⟨s, hs, hCover⟩ := same_actual_source_support_has_a_countable_core_cover S m
  letI : Countable s := hs.to_subtype
  rw [hCover]
  exact AEStronglyMeasurable.iUnion (fun b : s => hLocal b.val)

/-- A continuous coefficient expression measured only on the actual source
support acts measurably on every unchanged completed source slot. All slots
vanish on the complementary common core-zero set. This permits any finite
product of the supported scalar coefficients without a full-support premise. -/
theorem same_completed_source_slots_admit_continuous_supported_coefficients
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) (m : ℕ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ x : ASDLinearization.SourceSpace S.measure m,
      x ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint m →
      ∀ (j : Fin (m + 1)) (C : Type v) [TopologicalSpace C]
        (Z : Type w) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
        (c : ASDGeometry.Complement S.completion → C),
        AEStronglyMeasurable c
          (S.measure.restrict (actualSourceCoreCommonZeroSet S m)ᶜ) →
        ∀ (A : C → CovariantSobolev.JetValue (n := 4)
            (r := ASDDomains.coefficientDimension) 1 j.val →L[ℝ] Z),
          Continuous A →
          AEStronglyMeasurable (fun q => A (c q) (x.ofLp j q)) S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro x hx j C _ Z _ _ c hc A hA
  let U := (actualSourceCoreCommonZeroSet S m)ᶜ
  have hU : MeasurableSet U :=
    (same_actual_source_core_common_zero_set_is_closed S m).isOpen_compl.measurableSet
  have hEval : Continuous (fun z :
      (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 j.val →L[ℝ] Z) ×
      CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 j.val => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hLocal : AEStronglyMeasurable (fun q => A (c q) (x.ofLp j q))
      (S.measure.restrict U) :=
    hEval.comp_aestronglyMeasurable
      ((hA.comp_aestronglyMeasurable hc).prodMk
        (Lp.aestronglyMeasurable (x.ofLp j)).restrict)
  have hIndicator : AEStronglyMeasurable
      (U.indicator (fun q => A (c q) (x.ofLp j q))) S.measure :=
    (aestronglyMeasurable_indicator_iff hU).2 hLocal
  apply hIndicator.congr
  have hZero := same_completed_source_slots_vanish_on_the_common_core_zero_set S hGeom m x hx
  filter_upwards [hZero] with q hq
  by_cases h : q ∈ U
  · simp only [Set.indicator_of_mem h]
  · have hAq : q ∈ actualSourceCoreCommonZeroSet S m := by
      simpa only [U, Set.mem_compl_iff, not_not] using h
    simp only [Set.indicator_of_notMem h, hq hAq j, map_zero]

/-- The supported coefficient action in the exact physical weightedJet of
the same admitted core. Completion representatives enter only through the
original coeFn_toLp equality. -/
theorem same_actual_core_jets_admit_continuous_supported_coefficients
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) (m : ℕ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint m)
      (j : Fin (m + 1)) (C : Type v) [TopologicalSpace C]
      (Z : Type w) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (c : ASDGeometry.Complement S.completion → C),
      AEStronglyMeasurable c
        (S.measure.restrict (actualSourceCoreCommonZeroSet S m)ᶜ) →
      ∀ (A : C → CovariantSobolev.JetValue (n := 4)
          (r := ASDDomains.coefficientDimension) 1 j.val →L[ℝ] Z),
        Continuous A →
        AEStronglyMeasurable (fun q => A (c q)
          (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j q))
          S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro b j C _ Z _ _ c hc A hA
  let x := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 1 m b
  have hx : x ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint m :=
    subset_closure ⟨b, rfl⟩
  have h := same_completed_source_slots_admit_continuous_supported_coefficients
    S hGeom m x hx j C Z c hc A hA
  apply h.congr
  filter_upwards [(b.val.property.2 j).coeFn_toLp] with q hq
  exact congrArg (A (c q)) hq

/-- Actual bounded supported coefficients give L2 products of the unchanged
physical core jet. For a finite product, the original coefficient bounds can
be multiplied before applying this theorem. -/
theorem same_actual_core_jets_admit_bounded_supported_coefficients
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) (m : ℕ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint m)
      (j : Fin (m + 1)) (C : Type v) [TopologicalSpace C]
      (Z : Type w) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (c : ASDGeometry.Complement S.completion → C),
      AEStronglyMeasurable c
        (S.measure.restrict (actualSourceCoreCommonZeroSet S m)ᶜ) →
      ∀ (A : C → CovariantSobolev.JetValue (n := 4)
          (r := ASDDomains.coefficientDimension) 1 j.val →L[ℝ] Z),
        Continuous A → ∀ B : ℝ, (∀ q, ‖A (c q)‖ ≤ B) →
          MemLp (fun q => A (c q)
            (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j q))
            2 S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro b j C _ Z _ _ c hc A hA B hB
  have hMeas := same_actual_core_jets_admit_continuous_supported_coefficients
    S hGeom m b j C Z c hc A hA
  apply (b.val.property.2 j).of_le_mul hMeas
  exact Eventually.of_forall fun q => ((A (c q)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hB q) (norm_nonneg _))

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSupportedTensorReadouts
