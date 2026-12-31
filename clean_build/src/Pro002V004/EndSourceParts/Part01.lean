import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeCoreTransport
import Pro002V004.OriginalFixedStripProductL2Norm
import Pro002V004.OriginalSupportedEndReadNorm
import Mathlib.MeasureTheory.Measure.Comap
import Pro002V004.OriginalFixedStripNativeHessianAssembly
import Pro002V004.OriginalEndCompactCoreLiftAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndJointNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndActualCoreProfile
import Pro002V004.OriginalActualFixedStripCoreLift
import Pro002V004.OriginalBoundaryMinimalGraphReturn
import Pro002V004.OriginalEndActualOrientationAssembly
import Pro002V004.OriginalCylinderNativeReturnBasis

section
/- Actual fixed-strip proof units, with unchanged original public statements. -/

/- Original namespace unit: OriginalReferenceWeightLowerBound -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationConnectionSpan
open OriginalASDRegularSourcePRO002RealizationRegularCoefficientBound
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Pro002V004.OriginalReferenceWeightLowerBound
universe u

/-- The lower row of the actual reference realization uses the same
original weight and the same measurable preferred metric frame. Its bound
is supplied by the original regular-weight theorem before any core vector
or strip point is selected. -/
theorem the_same_regular_reference_weight_has_one_original_zero_order_row_bound
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉
            Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      ∃ C : ℝ, 0 < C ∧ ∀ (q : P) (u0 : NativeCoordinate 1),
        ‖actualOriginalCutoffRows (preferredOrientationSign G q)
          (fun i => ((S.weight q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q)
            (CovariantSobolev.metricFrame S.metricData.metric q i)) u0‖ ≤ C * ‖u0‖ := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro isR hRegular endRegion hOpen hRegion
  obtain ⟨M,hM,hD⟩ := regular_source_bounds_the_same_native_logarithmic_derivative
    S hGeom isR hRegular endRegion hOpen hRegion
  let Cd := max ‖actualOriginalCutoffRows 1‖ ‖actualOriginalCutoffRows (-1)‖ + 1
  have hCd : 0 < Cd := by dsimp [Cd]; positivity
  refine ⟨Cd*M,mul_pos hCd hM,?_⟩
  intro q u0
  have hNorm : ‖actualOriginalCutoffRows (preferredOrientationSign G q)‖ ≤ Cd := by
    unfold preferredOrientationSign
    split_ifs
    · exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    · exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  exact ((actualOriginalCutoffRows (preferredOrientationSign G q)).le_opNorm₂ _ _).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul hNorm (hD q) (norm_nonneg _) hCd.le) (norm_nonneg _))

end Pro002V004.OriginalReferenceWeightLowerBound

end -- enclosing noncomputable section for OriginalReferenceWeightLowerBound

/- Original namespace unit: OriginalReferenceCoreCoefficientNorm -/
noncomputable section
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationConnectionSpan
open OriginalASDRegularSourcePRO002RealizationReferenceCore
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

namespace Pro002V004.OriginalReferenceCoreCoefficientNorm
universe u v

/-- The caller's original reference operator and original target frame
force its output norm to be that of the literal same-weight two-jet row on
every unchanged native core vector. The proof uses the actual core graph
and its retained closure, so no new realization is selected. -/
theorem the_given_reference_realization_keeps_its_literal_core_output_norm
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let XT := ASDLinearization.SourceSpace S.measure 1
    let YT := ASDLinearization.TargetSpace S.measure 1
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 1
    let R := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉
            Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Y, R (IY f) =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (PRef : X →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 S.weight (fun _ => 0) SX TY
        (IY.toContinuousLinearMap.comp (PRef.comp IX.symm.toContinuousLinearMap)) →
    ∀ b : Core, ∀ᵐ q ∂S.measure,
      ‖PRef (IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX b)) q‖ =
        ‖nativeFirstRows (preferredOrientationSign G q) ((jet b) (1 : Fin 2) q) +
          actualOriginalCutoffRows (preferredOrientationSign G q)
            (fun i => ((S.weight q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q)
              (CovariantSobolev.metricFrame S.metricData.metric q i)) ((jet b) (0 : Fin 2) q)‖ := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro XT YT Y Core jet R isR hRegular endRegion hOpen hRegion
    SX TY hSX hTY X _ _ IX IY targetFrame hRead PRef hPRef b
  obtain ⟨y,hy,hRows⟩ :=
    regular_source_supplies_actual_reference_rows_with_the_same_two_jets
      S hGeom isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead b
  let L : SX →L[ℝ] TY :=
    IY.toContinuousLinearMap.comp (PRef.comp IX.symm.toContinuousLinearMap)
  have hGraph : Set.range (fun z : SX => ((z : XT),(L z : YT))) =
      closure (ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 S.weight (fun _ => 0)) :=
    hPRef.2.2.2.2
  have hMember : (jet b,y) ∈ Set.range (fun z : SX => ((z : XT),(L z : YT))) := by
    rw [hGraph]
    exact subset_closure hy
  obtain ⟨z,hz⟩ := hMember
  have hz0 : z = actualOriginalCoreInSourceSubmodule S 1 SX hSX b := by
    apply Subtype.ext
    exact congrArg Prod.fst hz
  let f : Y := PRef (IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX b))
  have hY : (IY f : YT) = y := by
    have h := congrArg Prod.snd hz
    rw [hz0] at h
    exact h
  filter_upwards [hRead f,hRows] with q hReadq hRowq
  have hEquality : targetFrame q (f q) =
      nativeFirstRows (preferredOrientationSign G q) ((jet b) (1 : Fin 2) q) +
        actualOriginalCutoffRows (preferredOrientationSign G q)
          (fun i => ((S.weight q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q)
            (CovariantSobolev.metricFrame S.metricData.metric q i)) ((jet b) (0 : Fin 2) q) := by
    rw [←hReadq,hY]
    exact hRowq
  exact ((targetFrame q).norm_map (f q)).symm.trans (congrArg norm hEquality)

end Pro002V004.OriginalReferenceCoreCoefficientNorm

end -- enclosing noncomputable section for OriginalReferenceCoreCoefficientNorm

/- Original namespace unit: OriginalFixedStripL2Majorant -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
open Pro002V004.OriginalFixedStripProductL2Norm
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 700000

namespace Pro002V004.OriginalFixedStripL2Majorant

/-- The literal three terms of the fixed-strip reference row integrate in
the unchanged product measure. No native first-jet bound is used in this
estimate, so it can close the graph-to-native direction. -/
theorem the_same_three_strip_terms_have_their_original_product_L2_majorant
    {B T E F : Type*} [MeasurableSpace B] [MeasurableSpace T]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {mu : Measure B} {tau : Measure T} [SFinite mu] [SFinite tau]
    {f g : B → E} (hf : MemLp f 2 mu) (hg : MemLp g 2 mu)
    {eta deta : T → ℝ} (hEta : MemLp eta 2 tau) (hDeta : MemLp deta 2 tau)
    (C : ℝ) (hC : 0 ≤ C)
    {v : B × T → F} (hv : MemLp v 2 (mu.prod tau))
    (hPoint : ∀ᵐ p ∂mu.prod tau,
      ‖v p‖ ≤ ‖deta p.2‖ * ‖f p.1‖ + ‖eta p.2‖ * ‖g p.1‖ +
        C * (‖eta p.2‖ * ‖f p.1‖)) :
    ‖hv.toLp v‖ ≤
      ‖hDeta.toLp deta‖ * ‖hf.toLp f‖ +
      ‖hEta.toLp eta‖ * ‖hg.toLp g‖ +
      C * (‖hEta.toLp eta‖ * ‖hf.toLp f‖) := by
  obtain ⟨hA,hANorm⟩ :=
    the_same_separated_strip_coefficient_has_the_exact_product_norm hf.norm hDeta.norm
  obtain ⟨hB,hBNorm⟩ :=
    the_same_separated_strip_coefficient_has_the_exact_product_norm hg.norm hEta.norm
  obtain ⟨hD,hDNorm⟩ :=
    the_same_separated_strip_coefficient_has_the_exact_product_norm hf.norm hEta.norm
  let a : B × T → ℝ := fun p => ‖deta p.2‖ * ‖f p.1‖
  let b : B × T → ℝ := fun p => ‖eta p.2‖ * ‖g p.1‖
  let d : B × T → ℝ := fun p => ‖eta p.2‖ * ‖f p.1‖
  change MemLp a 2 (mu.prod tau) at hA
  change MemLp b 2 (mu.prod tau) at hB
  change MemLp d 2 (mu.prod tau) at hD
  have hTotal : MemLp (a + b + C • d) 2 (mu.prod tau) :=
    (hA.add hB).add (hD.const_smul C)
  have hNormF : ‖hf.norm.toLp (fun b => ‖f b‖)‖ = ‖hf.toLp f‖ := by
    rw [Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm f hf.aestronglyMeasurable]
  have hNormG : ‖hg.norm.toLp (fun b => ‖g b‖)‖ = ‖hg.toLp g‖ := by
    rw [Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm g hg.aestronglyMeasurable]
  have hNormEta : ‖hEta.norm.toLp (fun t => ‖eta t‖)‖ = ‖hEta.toLp eta‖ := by
    rw [Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm eta hEta.aestronglyMeasurable]
  have hNormDeta : ‖hDeta.norm.toLp (fun t => ‖deta t‖)‖ = ‖hDeta.toLp deta‖ := by
    rw [Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm deta hDeta.aestronglyMeasurable]
  change ‖hA.toLp a‖ = _ at hANorm
  change ‖hB.toLp b‖ = _ at hBNorm
  change ‖hD.toLp d‖ = _ at hDNorm
  rw [hNormDeta,hNormF] at hANorm
  rw [hNormEta,hNormG] at hBNorm
  rw [hNormEta,hNormF] at hDNorm
  calc
    ‖hv.toLp v‖ ≤ ‖hTotal.toLp (a + b + C • d)‖ := by
      rw [Lp.norm_toLp,Lp.norm_toLp]
      apply ENNReal.toReal_mono hTotal.eLpNorm_ne_top
      exact eLpNorm_mono_ae_real hv.aestronglyMeasurable hPoint
    _ = ‖hA.toLp a + hB.toLp b + C • hD.toLp d‖ := by
      rw [MemLp.toLp_add (hA.add hB) (hD.const_smul C),
        MemLp.toLp_add hA hB,MemLp.toLp_const_smul C hD]
    _ ≤ ‖hA.toLp a‖ + ‖hB.toLp b‖ + ‖C • hD.toLp d‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = _ := by
      rw [norm_smul,Real.norm_of_nonneg hC,hANorm,hBNorm,hDNorm]

end Pro002V004.OriginalFixedStripL2Majorant

end -- enclosing noncomputable section for OriginalFixedStripL2Majorant

/- Original namespace unit: OriginalSupportedProductL2Bound -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
open Pro002V004.OriginalFixedStripL2Majorant
open Pro002V004.OriginalSupportedEndReadNorm
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 900000

namespace Pro002V004.OriginalSupportedProductL2Bound

/-- The same halfline subtype-comap measure restricts a scalar cutoff's L2
norm; the full real-line norm is a uniform upper bound. -/
theorem the_original_halfline_cutoff_has_no_larger_L2_norm
    {eta : ℝ → ℝ} (hEta : MemLp eta 2 (volume : Measure ℝ)) :
    let Time := ↥(Set.Ioi (1 : ℝ))
    let tau := Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ)
    ∃ hHalf : MemLp (fun t : Time => eta t.val) 2 tau,
      ‖hHalf.toLp (fun t : Time => eta t.val)‖ ≤ ‖hEta.toLp eta‖ := by
  intro Time tau
  have hEmbed : MeasurableEmbedding (fun t : Time => (t : ℝ)) :=
    MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet
  have hMap : Measure.map (fun t : Time => (t : ℝ)) tau =
      (volume : Measure ℝ).restrict (Set.Ioi 1) := by
    dsimp [tau]
    rw [hEmbed.map_comap,Subtype.range_coe]
  have hRestricted : MemLp eta 2 ((volume : Measure ℝ).restrict (Set.Ioi 1)) :=
    hEta.mono_measure Measure.restrict_le_self
  have hHalf : MemLp (fun t : Time => eta t.val) 2 tau := by
    rw [←hMap] at hRestricted
    exact hEmbed.memLp_map_measure_iff.mp hRestricted
  refine ⟨hHalf,?_⟩
  rw [Lp.norm_toLp,Lp.norm_toLp]
  apply ENNReal.toReal_mono hEta.eLpNorm_ne_top
  calc
    eLpNorm (fun t : Time => eta t.val) 2 tau =
        eLpNorm eta 2 ((volume : Measure ℝ).restrict (Set.Ioi 1)) := by
      rw [←hMap]
      exact hEmbed.eLpNorm_map_measure.symm
    _ ≤ eLpNorm eta 2 (volume : Measure ℝ) :=
      eLpNorm_mono_measure _ Measure.restrict_le_self

/-- A supported original L2 class keeps its norm in the same measured
product chart, and its three literal strip terms give the global bound. -/
theorem the_same_supported_product_read_has_its_global_three_term_bound
    {A B T E F : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace T]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (nu : Measure A) (mu : Measure B) (tau : Measure T) [SFinite mu] [SFinite tau]
    (U : Set A) (hU : MeasurableSet U) (j : B × T → A)
    (hMap : MeasurePreserving j (mu.prod tau) (nu.restrict U))
    (r : Lp F 2 nu) (hZero : ∀ᵐ q ∂nu, q ∉ U → r q = 0)
    {f g : B → E} (hf : MemLp f 2 mu) (hg : MemLp g 2 mu)
    {eta deta : T → ℝ} (hEta : MemLp eta 2 tau) (hDeta : MemLp deta 2 tau)
    (C : ℝ) (hC : 0 ≤ C)
    (hPoint : ∀ᵐ p ∂mu.prod tau,
      ‖r (j p)‖ ≤ ‖deta p.2‖ * ‖f p.1‖ + ‖eta p.2‖ * ‖g p.1‖ +
        C * (‖eta p.2‖ * ‖f p.1‖)) :
    ‖r‖ ≤ ‖hDeta.toLp deta‖ * ‖hf.toLp f‖ +
      ‖hEta.toLp eta‖ * ‖hg.toLp g‖ +
      C * (‖hEta.toLp eta‖ * ‖hf.toLp f‖) := by
  let v : B × T → F := fun p => r (j p)
  have hv : MemLp v 2 (mu.prod tau) :=
    ((Lp.memLp r).mono_measure Measure.restrict_le_self).comp_measurePreserving hMap
  have hMap' : MeasurePreserving j ((mu.prod tau).restrict Set.univ) (nu.restrict U) := by
    simpa only [Measure.restrict_univ] using hMap
  have hNorm : eLpNorm r 2 nu = eLpNorm v 2 (mu.prod tau) :=
    same_supported_measured_read_has_the_same_global_eLpNorm
      (mu.prod tau) nu Set.univ U MeasurableSet.univ hU j hMap'
      v r hv.aestronglyMeasurable (Lp.aestronglyMeasurable r)
      (Eventually.of_forall fun _ h => (h (Set.mem_univ _)).elim) hZero
      (Eventually.of_forall fun _ => rfl) 2
  have hNormReal : ‖r‖ = ‖hv.toLp v‖ := by
    rw [Lp.norm_def,Lp.norm_toLp,hNorm]
  rw [hNormReal]
  exact the_same_three_strip_terms_have_their_original_product_L2_majorant
    hf hg hEta hDeta C hC hv hPoint

end Pro002V004.OriginalSupportedProductL2Bound

end -- enclosing noncomputable section for OriginalSupportedProductL2Bound

/- Original namespace unit: OriginalFixedStripReferenceNorm -/
noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalFixedStripReferencePointwise
open Pro002V004.OriginalReferenceWeightLowerBound
open Pro002V004.OriginalSupportedProductL2Bound
open Pro002V004.OriginalSupportedEndReadNorm
open Pro002V004.OriginalBoundaryCompactStripCoefficients
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationConnectionSpan
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

namespace Pro002V004.OriginalFixedStripReferenceNorm
universe u

/-- The actual original same-weight reference row of a fixed-strip native
core is uniformly bounded by the unchanged compact boundary Hessian graph.
The one constant is selected before the boundary core and its native lift.
The supplied output norm identity is discharged by the caller's actual
reference realization, without a change to its target frame or carrier. -/
theorem actual_fixed_strip_reference_rows_have_one_original_boundary_graph_bound
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let Time := ↥(Set.Ioi (1 : ℝ))
    let NativeCore := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 1
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉
            Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∀ (side : Bool) (anchor : Circle) (sigma : ℝ), (sigma = 1 ∨ sigma = -1) →
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      let Core := FixedCone.compactSmoothCore Kb (nu : ℝ) anchor
      let read := FixedCone.compactCoreToH Kb anchor hNu
      let H := FixedCone.compactCoreHessian Kb anchor hNu
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    ∀ (eta : ℝ → ℝ), ContDiff ℝ ∞ eta →
      MemLp eta 2 (volume : Measure ℝ) → MemLp (deriv eta) 2 (volume : Measure ℝ) →
      (∀ p : B × Time,
        let pos : ↥Completion.PositiveTime :=
          ⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩
        let q := actualEndMap S.completion side (p.1,pos)
        let hp := actual_boundary_cylinder_is_off_surface S.completion side (p.1,pos)
        let frame := actualEndMetricFrame S side (p.1.val,pos) hp anchor
        (if 0 < ASDGeometry.orientationForm S.completion q frame then (1 : ℝ) else -1) = sigma) →
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Core) (b : NativeCore),
      (∀ p : B × ↥Completion.PositiveTime, 1 < p.2.val →
        actualEndRankOneCoefficients S.bundle side (nu : ℝ) anchor b.val.val p =
          eta p.2.val • temporalSignedRead sigma
            (FixedCone.fieldCoordinates Kb (nu : ℝ) anchor
              (FixedCone.smoothNativeField Kb u.val) p.1)) →
      (∀ q : P, q ∉ endRegion side → b.val.val q = 0) →
    ∀ r : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
      (∀ᵐ q ∂S.measure, ‖r q‖ =
        ‖nativeFirstRows (preferredOrientationSign S.completion q) ((jet b) (1 : Fin 2) q) +
          actualOriginalCutoffRows (preferredOrientationSign S.completion q)
            (fun i => ((S.weight q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q)
              (CovariantSobolev.metricFrame S.metricData.metric q i)) ((jet b) (0 : Fin 2) q)‖) →
      ‖r‖ ≤ C * (‖read u‖ + ‖read (H u)‖) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro Time NativeCore jet isR hRegular endRegion readTime hOpen hRegion hTime
    side anchor sigma hSign Kb B Core read H eta hSmoothEta hEta hDeta hOrientation
  obtain ⟨Cw,hCw,hWeight⟩ :=
    the_same_regular_reference_weight_has_one_original_zero_order_row_bound
      S hGeom isR hRegular endRegion hOpen hRegion
  obtain ⟨cyl,hCylinder,_hTimeRead,hFamily⟩ :=
    same_given_original_end_regions_have_their_actual_product_measure_and_coefficient_Lp_norms.{u, 0}
      S hGeom endRegion readTime hOpen hRegion hTime
  let mu := SphereIntegration.patchedConeMeasure Kb (nu : ℝ)
  let tau := Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ)
  letI : IsFiniteMeasure mu := SphereIntegration.patchedConeMeasure_isFinite Kb hNu
  have hTimeEmbedding : MeasurableEmbedding (fun t : Time => (t : ℝ)) :=
    MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet
  letI : SigmaFinite tau := by
    apply SigmaFinite.of_map tau hTimeEmbedding.measurable.aemeasurable
    have hmap : Measure.map (fun t : Time => (t : ℝ)) tau =
        (volume : Measure ℝ).restrict (Set.Ioi 1) := by
      dsimp [tau]
      rw [hTimeEmbedding.map_comap,Subtype.range_coe]
    rw [hmap]
    infer_instance
  let j : B × Time → P := fun p => (cyl side p).val
  have hMap : MeasurePreserving j (mu.prod tau) (S.measure.restrict (endRegion side)) :=
    ⟨(hFamily side).1.measurable,(hFamily side).2.1⟩
  obtain ⟨hEtaHalf,hEtaNorm⟩ := the_original_halfline_cutoff_has_no_larger_L2_norm hEta
  obtain ⟨hDetaHalf,hDetaNorm⟩ := the_original_halfline_cutoff_has_no_larger_L2_norm hDeta
  let C := ‖hDeta.toLp (deriv eta)‖ + Cw * ‖hEta.toLp eta‖ + ‖hEta.toLp eta‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro u b hRead hOutside r hRows
  let f := FixedCone.fieldCoordinates Kb (nu : ℝ) anchor (FixedCone.smoothNativeField Kb u.val)
  let g := FixedCone.fieldCoordinates Kb (nu : ℝ) anchor (FixedCone.smoothNativeField Kb (H u).val)
  have hSmoothF := same_original_smooth_boundary_field_has_smooth_coordinates
    Kb hNu.ne' anchor u.val
  have hSmoothG := same_original_smooth_boundary_field_has_smooth_coordinates
    Kb hNu.ne' anchor (H u).val
  have hf : MemLp f 2 mu := hSmoothF.continuous.memLp_of_hasCompactSupport u.property
  have hg : MemLp g 2 mu := hSmoothG.continuous.memLp_of_hasCompactSupport (H u).property
  have hReadF : hf.toLp f = read u := rfl
  have hReadG : hg.toLp g = read (H u) := rfl
  let J0 := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0
  let J1 := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val 1
  have hJ0 : (fun q => (jet b) (0 : Fin 2) q) =ᵐ[S.measure] J0 :=
    (b.val.property.2 (0 : Fin 2)).coeFn_toLp
  have hJ1 : (fun q => (jet b) (1 : Fin 2) q) =ᵐ[S.measure] J1 :=
    (b.val.property.2 (1 : Fin 2)).coeFn_toLp
  have hZeros := same_supported_native_tensor_keeps_all_its_original_jet_supports
    S hGeom 1 b.val.val b.val.property.1 (endRegion side) hOutside
  have hZero : ∀ᵐ q ∂S.measure, q ∉ endRegion side → r q = 0 := by
    filter_upwards [hRows,hJ0,hJ1,hZeros] with q hr hj0 hj1 hz
    intro hq
    apply norm_eq_zero.mp
    rw [hr,hj0,hj1]
    have hz0 : J0 q = 0 := hz hq 0
    have hz1 : J1 q = 0 := hz hq 1
    simp only [hz0,hz1,map_zero,zero_add,norm_zero]
  have hPullRows := hMap.quasiMeasurePreserving.ae
    (ae_restrict_of_ae (hRows.and (hJ0.and hJ1)))
  have hPoint : ∀ᵐ p ∂mu.prod tau,
      ‖r (j p)‖ ≤ ‖deriv eta p.2.val‖ * ‖f p.1‖ + ‖eta p.2.val‖ * ‖g p.1‖ +
        Cw * (‖eta p.2.val‖ * ‖f p.1‖) := by
    filter_upwards [hPullRows] with p hpRows
    let pos : ↥Completion.PositiveTime :=
      ⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩
    have hJ : j p = actualEndMap S.completion side (p.1,pos) := by
      apply Subtype.ext
      exact hCylinder side p
    have hPrincipal := the_same_literal_strip_lift_has_the_original_reference_principal_majorant
      S hGeom hNu sigma hSign side anchor b.val.val b.val.property.1 u.val eta hSmoothEta
        hRead p.1 pos p.2.property (hOrientation p)
    have hNativeZero := same_original_joint_end_coefficients_have_the_exact_native_metric_norm
      S hGeom hNu side anchor b.val.val p
    have hZeroPoint : ‖J0 (j p)‖ = ‖eta p.2.val‖ * ‖f p.1‖ := by
      rw [hJ]
      change ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0
          (actualEndMap S.completion side (p.1,pos))‖ = _
      rw [Pro002Resume.NativeZeroJetTransport.weightedJet_zero_eq_weighted_originalTensorReadout,
        one_smul,←hNativeZero,hRead (p.1,pos) p.2.property,norm_smul,
        temporalSignedRead_norm sigma hSign]
    have hPrincipal' : ‖nativeFirstRows (preferredOrientationSign S.completion (j p))
        (J1 (j p))‖ ≤ ‖deriv eta p.2.val‖ * ‖f p.1‖ + ‖eta p.2.val‖ * ‖g p.1‖ := by
      rw [hJ]
      exact hPrincipal
    rw [hpRows.1,hpRows.2.1,hpRows.2.2]
    exact (norm_add_le _ _).trans
      (add_le_add hPrincipal' ((hWeight (j p) (J0 (j p))).trans_eq
        (congrArg (fun t => Cw*t) hZeroPoint)))
  have hBound := the_same_supported_product_read_has_its_global_three_term_bound
    S.measure mu tau (endRegion side) (hOpen side).measurableSet j hMap r hZero
      hf hg hEtaHalf hDetaHalf Cw hCw.le hPoint
  rw [hReadF,hReadG] at hBound
  calc
    ‖r‖ ≤
        ‖hDetaHalf.toLp (fun t : Time => deriv eta t.val)‖ * ‖read u‖ +
        ‖hEtaHalf.toLp (fun t : Time => eta t.val)‖ * ‖read (H u)‖ +
        Cw * (‖hEtaHalf.toLp (fun t : Time => eta t.val)‖ * ‖read u‖) := hBound
    _ ≤ ‖hDeta.toLp (deriv eta)‖ * ‖read u‖ +
        ‖hEta.toLp eta‖ * ‖read (H u)‖ + Cw * (‖hEta.toLp eta‖ * ‖read u‖) :=
      add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right hDetaNorm (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hEtaNorm (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hEtaNorm (norm_nonneg _)) hCw.le)
    _ ≤ C * (‖read u‖ + ‖read (H u)‖) := by
      dsimp [C]
      nlinarith [norm_nonneg (read u),norm_nonneg (read (H u)),
        norm_nonneg (hDeta.toLp (deriv eta)),norm_nonneg (hEta.toLp eta),
        mul_nonneg hCw.le (norm_nonneg (hEta.toLp eta))]

end Pro002V004.OriginalFixedStripReferenceNorm

end -- enclosing noncomputable section for OriginalFixedStripReferenceNorm

/- Original namespace unit: OriginalFixedStripZeroNorm -/
noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalBoundaryCompactStripCoefficients
open Pro002V004.OriginalSupportedProductL2Bound
open Pro002V004.OriginalSupportedEndReadNorm
open Pro002V004.OriginalFixedStripProductL2Norm
open OriginalASDRegularSourcePRO002NativeEndJointL2
open private same_ae_supported_read_has_its_global_eLpNorm from
  Pro002V004.OriginalSupportedEndReadNorm
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

namespace Pro002V004.OriginalFixedStripZeroNorm
universe u

/-- The literal fixed-strip lift has the original zero-slot norm bounded
by the same cutoff L2 norm times the unchanged boundary-core L2 norm. The
physical product measure and native CFC norm are used exactly. -/
theorem the_same_fixed_strip_native_core_has_its_original_zero_slot_bound
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let NativeCore := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 1
    ∀ (endRegion : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉
            Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∀ (side : Bool) (anchor : Circle) (sigma : ℝ), (sigma = 1 ∨ sigma = -1) →
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      let Core := FixedCone.compactSmoothCore Kb (nu : ℝ) anchor
    ∀ (eta : ℝ → ℝ) (hEta : MemLp eta 2 (volume : Measure ℝ))
      (u : Core) (b : NativeCore),
      (∀ p : B × ↥Completion.PositiveTime, 1 < p.2.val →
        actualEndRankOneCoefficients S.bundle side (nu : ℝ) anchor b.val.val p =
          eta p.2.val • temporalSignedRead sigma
            (FixedCone.fieldCoordinates Kb (nu : ℝ) anchor
              (FixedCone.smoothNativeField Kb u.val) p.1)) →
      (∀ q : P, q ∉ endRegion side → b.val.val q = 0) →
      ‖(jet b) (0 : Fin 2)‖ ≤
        ‖hEta.toLp eta‖ * ‖FixedCone.compactCoreToH Kb anchor hNu u‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro NativeCore jet endRegion readTime hOpen hRegion hTime
    side anchor sigma hSign Kb B Core eta hEta u b hRead hOutside
  let Time := ↥(Set.Ioi (1 : ℝ))
  let mu := SphereIntegration.patchedConeMeasure Kb (nu : ℝ)
  let tau := Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ)
  letI : IsFiniteMeasure mu := SphereIntegration.patchedConeMeasure_isFinite Kb hNu
  have hTimeEmbedding : MeasurableEmbedding (fun t : Time => (t : ℝ)) :=
    MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet
  letI : SigmaFinite tau := by
    apply SigmaFinite.of_map tau hTimeEmbedding.measurable.aemeasurable
    have hmap : Measure.map (fun t : Time => (t : ℝ)) tau =
        (volume : Measure ℝ).restrict (Set.Ioi 1) := by
      dsimp [tau]
      rw [hTimeEmbedding.map_comap,Subtype.range_coe]
    rw [hmap]
    infer_instance
  let f := FixedCone.fieldCoordinates Kb (nu : ℝ) anchor (FixedCone.smoothNativeField Kb u.val)
  have hSmooth := same_original_smooth_boundary_field_has_smooth_coordinates Kb hNu.ne' anchor u.val
  have hf : MemLp f 2 mu := hSmooth.continuous.memLp_of_hasCompactSupport u.property
  let e := temporalSignedIsometry (E := SU2HilbertTrace.HilbertSU2) sigma hSign
  have hSignedMeas : AEStronglyMeasurable (fun y => temporalSignedRead sigma (f y)) mu :=
    (e.continuous.comp hSmooth.continuous).aestronglyMeasurable
  have hSigned : MemLp (fun y => temporalSignedRead sigma (f y)) 2 mu :=
    hf.mono hSignedMeas (Eventually.of_forall fun y => (temporalSignedRead_norm sigma hSign (f y)).le)
  have hSignedNorm : ‖hSigned.toLp (fun y => temporalSignedRead sigma (f y))‖ =
      ‖FixedCone.compactCoreToH Kb anchor hNu u‖ := by
    change ‖hSigned.toLp (fun y => temporalSignedRead sigma (f y))‖ = ‖hf.toLp f‖
    rw [Lp.norm_toLp,Lp.norm_toLp]
    apply congrArg ENNReal.toReal
    exact eLpNorm_congr_norm_ae hSignedMeas hf.aestronglyMeasurable
      (Eventually.of_forall fun y => temporalSignedRead_norm sigma hSign (f y))
  obtain ⟨hHalf,hHalfNorm⟩ := the_original_halfline_cutoff_has_no_larger_L2_norm hEta
  obtain ⟨hProduct,hProductNorm⟩ :=
    the_same_separated_strip_coefficient_has_the_exact_product_norm hSigned hHalf
  let j0 := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0
  let nativeRead := fun q : P => CFCMetricReadout.originalTensorReadout
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (b.val.val q)
  have hj0 : j0 = nativeRead := by
    funext q
    change CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0 q = _
    rw [Pro002Resume.NativeZeroJetTransport.weightedJet_zero_eq_weighted_originalTensorReadout,
      one_smul]
  have hJ0 : MemLp j0 2 S.measure := b.val.property.2 (0 : Fin 2)
  have hNative : MemLp nativeRead 2 S.measure := hj0 ▸ hJ0
  have hFamily :=
    (same_original_smooth_rank_one_end_coefficients_have_their_actual_product_L2_norm
      S hGeom hNu endRegion readTime hOpen hRegion hTime).choose_spec.2.2
  have hActual := hFamily side anchor b.val.val b.val.property.1
    (hNative.mono_measure Measure.restrict_le_self)
  let c := fun p : B × Time => actualEndRankOneCoefficients S.bundle side (nu : ℝ) anchor b.val.val
    (p.1,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)
  have hC : c = fun p : B × Time => eta p.2.val • temporalSignedRead sigma (f p.1) := by
    funext p
    exact hRead _ p.2.property
  have hZeros := same_supported_native_tensor_keeps_all_its_original_jet_supports
    S hGeom 1 b.val.val b.val.property.1 (endRegion side) hOutside
  have hRestrict : eLpNorm j0 2 (S.measure.restrict (endRegion side)) =
      eLpNorm j0 2 S.measure :=
    same_ae_supported_read_has_its_global_eLpNorm S.measure (endRegion side)
      (hOpen side).measurableSet 2 j0 (hZeros.mono fun q hq hOutside => hq hOutside 0)
  have hNorm : ‖(jet b) (0 : Fin 2)‖ =
      ‖hProduct.toLp (fun p : B × Time => eta p.2.val • temporalSignedRead sigma (f p.1))‖ := by
    change ‖hJ0.toLp j0‖ = _
    rw [Lp.norm_toLp,Lp.norm_toLp,←hRestrict,hj0,←hActual.2]
    change (eLpNorm c 2 (mu.prod tau)).toReal = _
    rw [hC]
  rw [hNorm,hProductNorm,hSignedNorm]
  exact mul_le_mul_of_nonneg_right hHalfNorm (norm_nonneg _)

/-- The caller's literal index equivalence preserves the same zero-slot
L2 norm, including on the original core used by the fixed-strip lift. -/
theorem the_same_indexed_zero_read_preserves_its_original_Lp_norm
    {A I J : Type*} [MeasurableSpace A] [Fintype I] [Fintype J]
    (mu : Measure A) (index : I ≃ J)
    (z : Lp (EuclideanSpace ℝ I) 2 mu) (v : Lp (EuclideanSpace ℝ J) 2 mu)
    (hRead : (fun q => v q) =ᵐ[mu]
      fun q => WithLp.toLp 2 (fun j : J => z q (index.symm j))) :
    ‖v‖ = ‖z‖ := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ index
  rw [Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable v) (Lp.aestronglyMeasurable z)
  filter_upwards [hRead] with q hq
  rw [hq]
  exact e.norm_map (z q)

end Pro002V004.OriginalFixedStripZeroNorm

end -- enclosing noncomputable section for OriginalFixedStripZeroNorm

/- Original namespace unit: OriginalFixedStripNativeGraphReturn -/
noncomputable section
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalActualFixedStripCoreLift
open Pro002V004.OriginalReferenceCoreCoefficientNorm
open Pro002V004.OriginalFixedStripReferenceNorm
open Pro002V004.OriginalFixedStripZeroNorm
open Pro002V004.OriginalBoundaryMinimalGraphReturn
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

namespace Pro002V004.OriginalFixedStripNativeGraphReturn
universe u v

/-- The actual same-frame strip lift, its literal reference realization and
its original indexed zero read give the native graph estimate and return on
the unchanged minimal boundary Hessian graph. The supported estimate is the
one supplied by the retained finite body maps; this theorem does not select
a new frame, source carrier, reference realization or lift. -/
theorem the_same_actual_strip_lift_returns_the_original_minimal_boundary_graph
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let Time := ↥(Set.Ioi (1 : ℝ))
    let XT := ASDLinearization.SourceSpace S.measure 1
    let YT := ASDLinearization.TargetSpace S.measure 1
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure
    let NativeCore := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1
    let nativeRead := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉
            Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY)
      (sourceIndex : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Y, nativeRead (IY f) =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (PRef value : X →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 S.weight (fun _ => 0) SX TY
        (IY.toContinuousLinearMap.comp (PRef.comp IX.symm.toContinuousLinearMap)) →
      (∀ x : X, (fun q => value x q) =ᵐ[S.measure] fun q =>
        (WithLp.toLp 2 (fun j : Fin 12 =>
          ((IX x : XT) (0 : Fin 2) q) (sourceIndex.symm j)) :
            EuclideanSpace ℝ (Fin 12))) →
    ∀ (side : Bool) (anchor : Circle) (sigma : ℝ), (sigma = 1 ∨ sigma = -1) →
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      let Core := FixedCone.compactSmoothCore Kb (nu : ℝ) anchor
      let H := FixedCone.H Kb (nu : ℝ)
      let T : H →ₗ.[ℝ] H := FixedCone.minimalHessian Kb hNu anchor
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
      let read := FixedCone.compactCoreToH Kb anchor hNu
      let Hessian := FixedCone.compactCoreHessian Kb anchor hNu
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    ∀ (eta : ℝ → ℝ) (J : Set ↥Completion.PositiveTime),
      ContDiff ℝ ∞ eta → MemLp eta 2 (volume : Measure ℝ) →
      MemLp (deriv eta) 2 (volume : Measure ℝ) →
      (∀ t ∈ J, 1 < t.val ∧ t.val < 2) →
      (∀ p : B × Time,
        let pos : ↥Completion.PositiveTime :=
          ⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩
        let q := actualEndMap S.completion side (p.1,pos)
        let hp := actual_boundary_cylinder_is_off_surface S.completion side (p.1,pos)
        let frame := actualEndMetricFrame S side (p.1.val,pos) hp anchor
        (if 0 < ASDGeometry.orientationForm S.completion q frame then (1 : ℝ) else -1) = sigma) →
    ∀ (lift : Core →ₗ[ℝ] SX) (core : Core → NativeCore),
      (∀ u, lift u = actualOriginalCoreInSourceSubmodule S 1 SX hSX (core u)) →
      (∀ (u : Core) (p : B × ↥Completion.PositiveTime), 1 < p.2.val →
        actualEndRankOneCoefficients S.bundle side (nu : ℝ) anchor (core u).val.val p =
          eta p.2.val • temporalSignedRead sigma
            (FixedCone.fieldCoordinates Kb (nu : ℝ) anchor
              (FixedCone.smoothNativeField Kb u.val) p.1)) →
      (∀ (u : Core) (q : P),
        q ∉ actualEndMap S.completion side ''
          (tsupport (FixedCone.fieldCoordinates Kb (nu : ℝ) anchor
            (FixedCone.smoothNativeField Kb u.val)) ×ˢ J) →
        (core u).val.val q = 0) →
      (∃ C : ℝ, 0 < C ∧ ∀ x : X,
        (∀ᵐ q ∂S.measure, value x q ≠ 0 → q ∈ endRegion side ∧ readTime side q < 2) →
        ‖x‖ ≤ C * (‖PRef x‖ + ‖value x‖)) →
    ∃ C : ℝ, 0 < C ∧
      (∀ u, ‖lift u‖ ≤ C * (‖read u‖ + ‖read (Hessian u)‖)) ∧
      ∃ (e : Core →ₗ[ℝ] T.graph) (returnNative : T.graph →L[ℝ] SX),
        DenseRange e ∧
        (∀ u, (e u : H × H) = (read u,read (Hessian u))) ∧
        (∀ u, returnNative (e u) = lift u) ∧
        (∀ g, ‖returnNative g‖ ≤ (2*C) * ‖g‖) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro Time XT YT Y NativeCore nativeRead isR hRegular endRegion readTime hOpen hRegion hTime
    SX TY hSX hTY X _ _ IX IY sourceIndex targetFrame hTargetRead
    PRef value hPRef hValue side anchor sigma hSign Kb B Core H T read Hessian
    eta J hEtaSmooth hEta hDeta hJTime hOrientation lift core hLift hLiteral hSupport hGarding
  let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 1 1
  have hOutside (u : Core) (q : P) (hq : q ∉ endRegion side) : (core u).val.val q = 0 := by
    apply hSupport u q
    rintro ⟨p,hp,rfl⟩
    have ht := hJTime p.2 hp.2
    exact hq ((hRegion side _).mpr
      ⟨(p.1.val,p.2),actual_boundary_cylinder_is_off_surface S.completion side p,ht.1,rfl⟩)
  have hValueCore (u : Core) :
      (fun q => value (IX.symm (lift u)) q) =ᵐ[S.measure] fun q =>
        (WithLp.toLp 2 (fun j : Fin 12 => ((jet (core u)) 0 q) (sourceIndex.symm j)) :
          EuclideanSpace ℝ (Fin 12)) := by
    have hv := hValue (IX.symm (lift u))
    have hCoreValue : (lift u : XT) = jet (core u) := by
      rw [hLift u]
      rfl
    simpa only [IX.apply_symm_apply,hCoreValue] using hv
  have hSupported (u : Core) : ∀ᵐ q ∂S.measure,
      value (IX.symm (lift u)) q ≠ 0 → q ∈ endRegion side ∧ readTime side q < 2 :=
    the_same_native_core_zero_read_keeps_its_given_inner_strip_support S side (core u)
      (tsupport (FixedCone.fieldCoordinates Kb (nu : ℝ) anchor
        (FixedCone.smoothNativeField Kb u.val))) J hJTime (hSupport u)
      endRegion readTime hRegion hTime sourceIndex (value (IX.symm (lift u))) (hValueCore u)
  obtain ⟨Cr,hCr,hRef⟩ := actual_fixed_strip_reference_rows_have_one_original_boundary_graph_bound
    S hGeom hNu isR hRegular endRegion readTime hOpen hRegion hTime
      side anchor sigma hSign eta hEtaSmooth hEta hDeta hOrientation
  have hRefBound (u : Core) :
      ‖PRef (IX.symm (lift u))‖ ≤ Cr * (‖read u‖ + ‖read (Hessian u)‖) := by
    apply hRef u (core u) (hLiteral u) (hOutside u) (PRef (IX.symm (lift u)))
    have hr := the_given_reference_realization_keeps_its_literal_core_output_norm
      S hGeom isR hRegular endRegion hOpen hRegion SX TY hSX hTY X
        IX IY targetFrame hTargetRead PRef hPRef (core u)
    simpa only [← hLift u] using hr
  have hZeroBound (u : Core) :
      ‖value (IX.symm (lift u))‖ ≤ ‖hEta.toLp eta‖ * ‖read u‖ := by
    rw [the_same_indexed_zero_read_preserves_its_original_Lp_norm
      S.measure sourceIndex ((jet (core u)) (0 : Fin 2))
        (value (IX.symm (lift u))) (hValueCore u)]
    exact the_same_fixed_strip_native_core_has_its_original_zero_slot_bound
      S hGeom hNu endRegion readTime hOpen hRegion hTime
        side anchor sigma hSign eta hEta u (core u) (hLiteral u) (hOutside u)
  obtain ⟨Cg,hCg,hEstimate⟩ := hGarding
  let A := ‖IX.toContinuousLinearMap‖
  let C := A * Cg * (Cr + ‖hEta.toLp eta‖) + 1
  have hA : 0 ≤ A := IX.toContinuousLinearMap.opNorm_nonneg
  have hC : 0 < C := by dsimp [C]; positivity
  have hBound (u : Core) : ‖lift u‖ ≤ C * (‖read u‖ + ‖read (Hessian u)‖) := by
    have hX := hEstimate (IX.symm (lift u)) (hSupported u)
    have hIX : ‖lift u‖ ≤ A * ‖IX.symm (lift u)‖ := by
      calc
        ‖lift u‖ = ‖IX (IX.symm (lift u))‖ := congrArg norm (IX.apply_symm_apply (lift u)).symm
        _ ≤ A * ‖IX.symm (lift u)‖ := IX.toContinuousLinearMap.le_opNorm (IX.symm (lift u))
    have hSum : ‖PRef (IX.symm (lift u))‖ + ‖value (IX.symm (lift u))‖ ≤
        (Cr + ‖hEta.toLp eta‖) * (‖read u‖ + ‖read (Hessian u)‖) := by
      nlinarith [hRefBound u,hZeroBound u,
        mul_nonneg (norm_nonneg (hEta.toLp eta)) (norm_nonneg (read (Hessian u)))]
    calc
      ‖lift u‖ ≤ A * ‖IX.symm (lift u)‖ := hIX
      _ ≤ A * (Cg * (‖PRef (IX.symm (lift u))‖ + ‖value (IX.symm (lift u))‖)) :=
        mul_le_mul_of_nonneg_left hX hA
      _ ≤ A * (Cg * ((Cr + ‖hEta.toLp eta‖) * (‖read u‖ + ‖read (Hessian u)‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSum hCg.le) hA
      _ ≤ C * (‖read u‖ + ‖read (Hessian u)‖) := by
        dsimp [C]
        nlinarith [norm_nonneg (read u),norm_nonneg (read (Hessian u))]
  have hClosed : IsClosed (SX : Set XT) := by
    rw [hSX]
    exact isClosed_closure
  letI : CompleteSpace SX := hClosed.completeSpace_coe
  refine ⟨C,hC,hBound,?_⟩
  exact same_original_minimal_graph_completes_the_given_native_core_lift
    S hNu side anchor SX lift C hC.le hBound

end Pro002V004.OriginalFixedStripNativeGraphReturn

end -- enclosing noncomputable section for OriginalFixedStripNativeGraphReturn

/- Original namespace unit: OriginalGivenEndNativeGraphReturn -/
noncomputable section
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open Pro002V004.OriginalActualFixedStripCoreLift
open Pro002V004.OriginalReferenceCoreCoefficientNorm
open Pro002V004.OriginalFixedStripReferenceNorm
open Pro002V004.OriginalFixedStripZeroNorm
open Pro002V004.OriginalBoundaryMinimalGraphReturn
open Pro002V004.OriginalFixedStripNativeGraphReturn
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002ActualEndOrientationSign
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

namespace Pro002V004.OriginalGivenEndNativeGraphReturn
universe u v

/-- Actual same-source end return assembled from the original Raw frames,
the caller's unchanged end chart, actual end orientation and the retained
reference estimate. The nonzero strip cutoff is chosen before the core
vector. Every pointwise row and support premise is supplied here; only the
same global body reference estimate is an input to this internal assembly. -/
theorem actual_same_frames_and_end_chart_return_the_original_minimal_boundary_graph
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let Time := ↥(Set.Ioi (1 : ℝ))
    let XT := ASDLinearization.SourceSpace S.measure 1
    let YT := ASDLinearization.TargetSpace S.measure 1
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure
    let NativeCore := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1
    let nativeRead := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉
            Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY)
      (sourceIndex : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Y, nativeRead (IY f) =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (PRef value : X →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1 S.weight (fun _ => 0) SX TY
        (IY.toContinuousLinearMap.comp (PRef.comp IX.symm.toContinuousLinearMap)) →
      (∀ x : X, (fun q => value x q) =ᵐ[S.measure] fun q =>
        (WithLp.toLp 2 (fun j : Fin 12 =>
          ((IX x : XT) (0 : Fin 2) q) (sourceIndex.symm j)) :
            EuclideanSpace ℝ (Fin 12))) →
    ∀ (side : Bool) (anchor : Circle),
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      let Core := FixedCone.compactSmoothCore Kb (nu : ℝ) anchor
      let H := FixedCone.H Kb (nu : ℝ)
      let T : H →ₗ.[ℝ] H := FixedCone.minimalHessian Kb hNu anchor
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
      let read := FixedCone.compactCoreToH Kb anchor hNu
      let Hessian := FixedCone.compactCoreHessian Kb anchor hNu
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    ∀ (U : TopologicalSpace.Opens P) (cyl : (B × Time) ≃ₜ U),
      (∀ p, ((cyl p).val).val =
        ASDGeometry.openEndMap (K := K) (d := disk) side
          (p.1.val,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)) →
      (∃ Cg : ℝ, 0 < Cg ∧ ∀ x : X,
        (∀ᵐ q ∂S.measure, value x q ≠ 0 → q ∈ endRegion side ∧ readTime side q < 2) →
        ‖x‖ ≤ Cg * (‖PRef x‖ + ‖value x‖)) →
    ∃ (eta : ℝ → ℝ) (J : Set ↥Completion.PositiveTime),
      ContDiff ℝ ∞ eta ∧ HasCompactSupport eta ∧
      tsupport eta ⊆ Ioo (1 : ℝ) 2 ∧ eta (3/2) = 1 ∧
      (∀ t, 0 ≤ eta t ∧ eta t ≤ 1) ∧ IsCompact J ∧
      (∀ t : ↥Completion.PositiveTime, t ∉ J → eta t.val = 0) ∧
      (∀ t ∈ J, 1 < t.val ∧ t.val < 2) ∧
      (∃ h0 : MemLp eta 2 (volume : Measure ℝ),
        MemLp (deriv eta) 2 (volume : Measure ℝ) ∧ 0 < ‖h0.toLp eta‖) ∧
      ∃ (lift : Core →ₗ[ℝ] SX) (core : Core → NativeCore),
        (∀ u, lift u = actualOriginalCoreInSourceSubmodule S 1 SX hSX (core u)) ∧
        (∀ (u : Core) (p : B × ↥Completion.PositiveTime), 1 < p.2.val →
          actualEndRankOneCoefficients S.bundle side (nu : ℝ) anchor (core u).val.val p =
            eta p.2.val • temporalSignedRead (ASDGeometry.endTimeSign side)
              (FixedCone.fieldCoordinates Kb (nu : ℝ) anchor
                (FixedCone.smoothNativeField Kb u.val) p.1)) ∧
        (∀ (u : Core) (q : P),
          q ∉ actualEndMap S.completion side ''
            (tsupport (FixedCone.fieldCoordinates Kb (nu : ℝ) anchor
              (FixedCone.smoothNativeField Kb u.val)) ×ˢ J) →
            (core u).val.val q = 0) ∧
        ∃ C : ℝ, 0 < C ∧
          (∀ u, ‖lift u‖ ≤ C * (‖read u‖ + ‖read (Hessian u)‖)) ∧
          ∃ (e : Core →ₗ[ℝ] T.graph) (returnNative : T.graph →L[ℝ] SX),
            DenseRange e ∧
            (∀ u, (e u : H × H) = (read u,read (Hessian u))) ∧
            (∀ u, returnNative (e u) = lift u) ∧
            (∀ g, ‖returnNative g‖ ≤ (2*C) * ‖g‖) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro Time XT YT Y NativeCore nativeRead isR hRegular endRegion readTime hOpen hRegion hTime
    SX TY hSX hTY X _ _ IX IY sourceIndex targetFrame hTargetRead
    PRef value hPRef hValue side anchor Kb B Core H T read Hessian U cyl hCylinder hGarding
  let sigma := ASDGeometry.endTimeSign side
  have hSign : sigma = 1 ∨ sigma = -1 := by
    cases side <;> simp [sigma,ASDGeometry.endTimeSign]
  obtain ⟨eta,J,hEtaSmooth,hEtaCompact,hEtaSupport,hEtaCenter,hEtaUnit,
    hJCompact,hEtaOutside,hJTime,hLp,lift,core,hLift,hLiteral,hSupport⟩ :=
    actual_frames_and_the_given_end_chart_supply_one_fixed_strip_core_lift
      S hFrame hGeom hNu side anchor sigma U cyl hCylinder SX hSX
  obtain ⟨hEta,hDeta,hEtaPos⟩ := hLp
  have hOrientation (p : B × Time) :
      let pos : ↥Completion.PositiveTime :=
        ⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩
      let q := actualEndMap S.completion side (p.1,pos)
      let hp := actual_boundary_cylinder_is_off_surface S.completion side (p.1,pos)
      let frame := actualEndMetricFrame S side (p.1.val,pos) hp anchor
      (if 0 < ASDGeometry.orientationForm S.completion q frame then (1 : ℝ) else -1) = sigma := by
    intro pos q hp frame
    exact same_actual_end_metric_frame_has_the_original_end_time_orientation
      S hNu side (p.1.val,pos) hp anchor
  obtain ⟨C,hC,hBound,e,returnNative,hDense,hGraph,hReturn,hNorm⟩ :=
    the_same_actual_strip_lift_returns_the_original_minimal_boundary_graph
      S hGeom hNu isR hRegular endRegion readTime hOpen hRegion hTime
        SX TY hSX hTY X IX IY sourceIndex targetFrame hTargetRead
        PRef value hPRef hValue side anchor sigma hSign
        eta J hEtaSmooth hEta hDeta hJTime hOrientation
        lift core hLift hLiteral hSupport hGarding
  exact ⟨eta,J,hEtaSmooth,hEtaCompact,hEtaSupport,hEtaCenter,hEtaUnit,
    hJCompact,hEtaOutside,hJTime,⟨hEta,hDeta,hEtaPos⟩,
    lift,core,hLift,hLiteral,hSupport,C,hC,hBound,
    e,returnNative,hDense,hGraph,hReturn,hNorm⟩

end Pro002V004.OriginalGivenEndNativeGraphReturn

end

/- Original namespace unit: OriginalEndNativeSourceCoefficientReads -/
noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002V004.OriginalEndSameFrameL2Reads
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndNativeSourceCoefficientReads
universe u

/-- Actual all-rank reads of the same source's zero and first slots. The
literal first array consists of the genuine original covariant jet, and
the two maps are defined on the caller's unchanged closed SourceSet. -/
theorem actual_source_frames_supply_the_same_native_first_two_end_reads
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : 0 < (ν : ℝ)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let Time := ↥(Set.Ioi (1 : ℝ))
    let E := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) e)
    let μCyl := fun e : Bool =>
      (SphereIntegration.patchedConeMeasure (ASDGeometry.endKnot (K := K) e) (ν : ℝ)).prod
        (Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ))
    let endMap := fun e : Bool => ASDGeometry.openEndMap (K := K) (d := disk) e
    let XT := ASDLinearization.SourceSpace S.measure 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint 1
    ∀ (SX : Submodule ℝ XT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1),
    ∀ (endRegion : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∃ (cyl : ∀ e, E e × Time ≃ₜ ↥(endRegion e)),
      (∀ e (p : E e × Time), ((cyl e p).val).val =
        endMap e (p.1.val, ⟨p.2.val, lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)) ∧
      (∀ e (p : E e × Time), readTime e (cyl e p).val = p.2.val) ∧
      (∀ e, let j : E e × Time → P := fun p => (cyl e p).val
        MeasurableEmbedding j ∧ Measure.map j (μCyl e) = S.measure.restrict (endRegion e) ∧
          Measure.comap j S.measure = μCyl e) ∧
      ∀ (e : Bool) (z₀ : Circle),
        let pos := fun t : Time =>
          (⟨t.val,lt_trans (show (0 : ℝ) < 1 by norm_num) t.property⟩ : ↥Completion.PositiveTime)
        let first := fun (a : Core) (p : E e × Time) =>
          let q := actualEndMap S.completion e (p.1,pos p.2)
          let frame := actualEndMetricFrame S e (p.1.val,pos p.2)
            (actual_boundary_cylinder_is_off_surface S.completion e (p.1,pos p.2)) z₀
          (WithLp.toLp 2 (fun α : Fin 2 → Fin 4 =>
            AdjointModelIdentification.modelIdentification.val
              (originalActualAdjointEndCoefficientLinear S.bundle e q
                (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
                  S.nativeAdjoint.val a.val.val 1 q (fun j => frame (α j))))) :
                    PiLp 2 (fun _ : Fin 2 → Fin 4 => SU2HilbertTrace.HilbertSU2))
        ∃ (read0 : SX →L[ℝ] Lp SU2OneForm.RealForm 2 (μCyl e))
          (read1 : SX →L[ℝ] Lp
            (PiLp 2 (fun _ : Fin 2 → Fin 4 => SU2HilbertTrace.HilbertSU2)) 2 (μCyl e)),
          (∀ a : Core, (fun p => read0 (actualOriginalCoreInSourceSubmodule S 1 SX hSX a) p)
            =ᵐ[μCyl e] fun p => actualEndRankOneCoefficients S.bundle e (ν : ℝ) z₀
              a.val.val (p.1,pos p.2)) ∧
          (∀ a : Core, (fun p => read1 (actualOriginalCoreInSourceSubmodule S 1 SX hSX a) p)
            =ᵐ[μCyl e] first a) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P Time E μCyl endMap XT Core SX hSX endRegion readTime hOpen hRegion hTime
  obtain ⟨cyl,hCylinder,hTimeRead,hMeasure,hReads⟩ :=
    actual_source_frames_read_all_same_native_L2_slots_on_the_given_end
      S hFrame hGeom hν endRegion readTime hOpen hRegion hTime
  refine ⟨cyl,hCylinder,hTimeRead,hMeasure,?_⟩
  intro e z₀ pos first
  obtain ⟨point0,R0,hLiteral0,_hMeas0,hR0,_hBound0⟩ := hReads e z₀ 1
  obtain ⟨point1,R1,hLiteral1,_hMeas1,hR1,_hBound1⟩ := hReads e z₀ 2
  let Code0 := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 1)
  let Code1 := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 2)
  let slot0 : SX →L[ℝ] Lp Code0 2 S.measure :=
    (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 j.val) 2 S.measure) 0).comp SX.subtypeL
  let slot1 : SX →L[ℝ] Lp Code1 2 S.measure :=
    (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 j.val) 2 S.measure) 1).comp SX.subtypeL
  let reindex : PiLp 2 (fun _ : Fin 1 → Fin 4 => SU2HilbertTrace.HilbertSU2) ≃ₗᵢ[ℝ]
      SU2OneForm.RealForm :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ SU2HilbertTrace.HilbertSU2
      (Equiv.funUnique (Fin 1) (Fin 4))
  let read0 : SX →L[ℝ] Lp SU2OneForm.RealForm 2 (μCyl e) :=
    (reindex.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 (μCyl e)).comp
      (R0.comp slot0)
  let read1 := R1.comp slot1
  have hMP : MeasurePreserving (fun p : E e × Time => (cyl e p).val)
      (μCyl e) (S.measure.restrict (endRegion e)) :=
    ⟨(hMeasure e).1.measurable,(hMeasure e).2.1⟩
  have hPoint (p : E e × Time) (a : ASDAdjoint.CovariantTensor S.bundle 1) :
      reindex (point0 p (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric (cyl e p).val ASDDomains.coefficientBasis (a (cyl e p).val))) =
      actualEndRankOneCoefficients S.bundle e (ν : ℝ) z₀ a (p.1,pos p.2) := by
    let frame := actualEndMetricFrame S e (p.1.val,pos p.2)
      (actual_boundary_cylinder_is_off_surface S.completion e (p.1,pos p.2)) z₀
    let atPoint : P → SU2OneForm.RealForm := fun q => WithLp.toLp 2 (fun i : Fin 4 =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear S.bundle e q
          (a q (fun _ : Fin 1 => frame i))))
    have hRead : reindex (point0 p (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric (cyl e p).val ASDDomains.coefficientBasis (a (cyl e p).val))) =
        atPoint (cyl e p).val := by
      refine (congrArg reindex (hLiteral0 p a)).trans ?_
      apply PiLp.ext
      intro i
      rfl
    have hPointEq : (cyl e p).val = actualEndMap S.completion e (p.1,pos p.2) := by
      apply Subtype.ext
      exact hCylinder e p
    refine hRead.trans ((congrArg atPoint hPointEq).trans ?_)
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  refine ⟨read0,read1,?_,?_⟩
  · intro a
    let x := actualOriginalCoreInSourceSubmodule S 1 SX hSX a
    have hCore := hMP.quasiMeasurePreserving.ae
      (ae_restrict_of_ae (a.val.property.2 (0 : Fin 2)).coeFn_toLp)
    have hIndex := reindex.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
      (R0 (slot0 x))
    filter_upwards [hIndex,hR0 (slot0 x),hCore] with p hi hr hj
    change read0 x p = _
    change (slot0 x) (cyl e p).val =
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val 0
          (cyl e p).val at hj
    change reindex.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 (μCyl e)
      (R0 (slot0 x)) p = _
    rw [hi,hr,hj]
    exact (congrArg (fun v : Code0 => reindex (point0 p v))
      (actual_original_native_zero_jet_readout S 1 a.val.val (cyl e p).val)).trans
        (hPoint p a.val.val)
  · intro a
    let x := actualOriginalCoreInSourceSubmodule S 1 SX hSX a
    let T := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 1
    have hT (q : P) w : T q w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val a.val.val 1 q w :=
      congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
        S.metricData.metric S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 1 q) w
    have hNative : (fun q => slot1 x q) =ᵐ[S.measure] fun q =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          q ASDDomains.coefficientBasis (T q) := by
      filter_upwards [(a.val.property.2 (1 : Fin 2)).coeFn_toLp] with q hq
      exact hq.trans (same_first_tensor_read_is_the_original_first_jet S a.val.val T hT q).symm
    have hCore := hMP.quasiMeasurePreserving.ae (ae_restrict_of_ae hNative)
    filter_upwards [hR1 (slot1 x),hCore] with p hr hj
    change R1 (slot1 x) p = first a p
    refine hr.trans ((congrArg (point1 p) hj).trans ?_)
    refine (hLiteral1 p T).trans ?_
    let frame := actualEndMetricFrame S e (p.1.val,pos p.2)
      (actual_boundary_cylinder_is_off_surface S.completion e (p.1,pos p.2)) z₀
    let atPoint : P → PiLp 2 (fun _ : Fin 2 → Fin 4 => SU2HilbertTrace.HilbertSU2) :=
      fun q => WithLp.toLp 2 (fun α =>
        AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficientLinear S.bundle e q
            (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val a.val.val 1 q (fun j => frame (α j)))))
    have hPointEq : (cyl e p).val = actualEndMap S.completion e (p.1,pos p.2) := by
      apply Subtype.ext
      exact hCylinder e p
    refine Eq.trans (b := atPoint (cyl e p).val) ?_ (congrArg atPoint hPointEq)
    apply PiLp.ext
    intro α
    exact congrArg (fun v : ASDAdjoint.Fiber S.bundle (cyl e p).val =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear S.bundle e (cyl e p).val v)) (hT _ _)

end Pro002V004.OriginalEndNativeSourceCoefficientReads

end

end -- isolated original source unit
