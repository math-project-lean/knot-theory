import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeHigherLocalRellich

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDAxisWindowsKeepTheirActualCompactLowerNativeSlots
universe u

def ExpectedWholeB2272 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions →
  ∀ (k : ℕ) (X : Submodule ℝ (ASDLinearization.SourceSpace S.measure k)),
    (X : Set (ASDLinearization.SourceSpace S.measure k)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint k →
    ∀ (s : Completion.Surface disk) (Q : Set (Model 4)),
      IsCompact Q → Q ⊆ (S.atlas.charts s).chart.chart.source →
    ∀ (V : Set P), MeasurableSet V →
      (∀ q ∈ V, q.val ∈ (S.atlas.charts s).chart.chart.target ∧
        (S.atlas.charts s).chart.chart.symm q.val ∈ Q) →
    ∀ (j : Fin k),
      let i : Fin (k+1) := ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self k)⟩;
      let F := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val;
      let L := Lp F 2 S.measure;
      ∃ Jc : X →L[ℝ] L,
        ‖Jc‖ ≤ (1 : ℝ) ∧ IsCompactOperator (Jc : X → L) ∧
        ∀ x : X, (fun q : P => Jc x q) =ᵐ[S.measure]
          V.indicator (fun q : P => x.val.ofLp i q)


open Metric
open scoped MeasureTheory
open private cutLp cutLp_value compact_of_dense_coordinate_comparison compact_plateau compact_density_upper from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich

section OriginalHighSlots

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega) (k : ℕ)

local notation "P" => ASDGeometry.Complement S.completion
local notation "E4" => Model 4
local notation "Ad" => ASDAdjoint.AdjointModel

local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

local notation "NativeCore" => ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference S.nativeAdjoint k

variable (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
variable (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
  ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (j : Fin k)

local notation "I" => (Fin.mk j.val (Nat.lt_trans j.isLt (Nat.lt_succ_self k)) : Fin (k + 1))
local notation "F₀" => CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val
local notation "L₀" => Lp F₀ 2 S.measure

private def lowerSlot : SX →L[ℝ] L₀ :=
  (PiLp.proj (p := 2) (𝕜 := ℝ)
    (β := fun i : Fin (k+1) => Lp
      (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 i.val)
      2 S.measure) I).comp SX.subtypeL

include hSX in
private def coreMap : (NativeCore →₀ ℝ) →ₗ[ℝ] SX :=
  actualOriginalSourceCoefficientMap S k SX hSX SX (ContinuousLinearEquiv.refl ℝ SX)

private theorem coreMap_dense : DenseRange (coreMap S k SX hSX) :=
  actual_original_source_coefficient_denseRange S k SX hSX SX (ContinuousLinearEquiv.refl ℝ SX)

private theorem cutSlot_norm_eq {V : Set P} (hV : MeasurableSet V) (x : SX) :
    ‖cutLp S.measure V hV (lowerSlot S k SX j x)‖ =
      (eLpNorm (fun q => lowerSlot S k SX j x q) 2 (S.measure.restrict V)).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (cutLp_value S.measure V hV _),
    eLpNorm_indicator_eq_eLpNorm_restrict hV]

set_option linter.style.haveILetI false in
include hSX in
private theorem axis_window_has_compact_cut
    (hGeom : S.GeometryConditions) (hP : Nonempty P) (s : Completion.Surface disk)
    (Q : Set E4) (hQ : IsCompact Q)
    (hQC : Q ⊆ (S.atlas.charts s).chart.chart.source)
    (V : Set P) (hV : MeasurableSet V)
    (hVQ : ∀ q ∈ V, q.val ∈ (S.atlas.charts s).chart.chart.target ∧
      (S.atlas.charts s).chart.chart.symm q.val ∈ Q) :
    IsCompactOperator ((cutLp S.measure V hV).comp (lowerSlot S k SX j) : SX → L₀) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let C := (S.atlas.charts s).chart
  let N := ASDGeometry.normalUniformizingCoordinates ν
  let U := ASDGeometry.uniformizingSource S.completion ν C
  let D := ASDAdjoint.OffAxisSource (G := S.completion) ν C
  let ι : D → E4 := Subtype.val
  let φ : D → P := ASDAdjoint.coverPoint ν C
  let e := actualNativeNormalCoordinates S.completion C hP
  let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s)
  let μc := (volume : Measure E4).withDensity (fun z => ENNReal.ofReal (ρ z))
  let μd := Measure.comap ι μc
  have hZ : IsCompact (N ⁻¹' Q) :=
    actual_normal_uniformizing_coordinates_preimage_isCompact ν Q hQ
  obtain ⟨L, hL, hLU, hQL, ψ, hψ, hψL, hψQ⟩ :=
    compact_plateau hZ (ASDGeometry.uniformizingSource_isOpen S.completion ν C)
      (Set.preimage_mono hQC)
  have hj : j.val + 1 ≤ k := Nat.succ_le_of_lt j.isLt
  let W := ContinuousMultilinearMap ℝ (fun _ : Fin (CovariantSobolev.tensorRank 1 j.val) => E4) Ad
  letI : NormedAddCommGroup W := ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedSpace ℝ W := ContinuousMultilinearMap.normedSpace
  let R : SX →L[ℝ] Lp W 2 (volume : Measure E4) :=
    actualOriginalSourceHigherCompactTensorRead S k SX hSX hGeom hP j.val hj
    s L hL hLU SX (ContinuousLinearEquiv.refl ℝ SX) ψ hψ hψL
  let J := (cutLp S.measure V hV).comp (lowerSlot S k SX j)
  have hR := actual_original_source_higher_compact_tensor_read_isCompactOperator
    S k SX hSX hGeom hP j.val hj s L hL hLU SX (ContinuousLinearEquiv.refl ℝ SX) ψ hψ hψL
  have hVsrc : V ⊆ e.source := by
    rw [actual_native_normal_coordinates_source]
    exact fun q hq => (hVQ q hq).1
  have hVpre (z : D) (hz : φ z ∈ V) : z.val ∈ N ⁻¹' Q := by
    have hx := z.property.1
    change N z.val ∈ C.chart.source at hx
    have h := (hVQ (φ z) hz).2
    change C.chart.symm (C.chart (N z.val)) ∈ Q at h
    change N z.val ∈ Q
    simpa only [C.chart.left_inv hx] using h
  have hmp : MeasurePreserving φ μd (S.measure.restrict e.source) :=
    actual_raw_original_cover_point_measurePreserving S hGeom hP s
  have hφ : MeasurePreserving φ (μd.restrict (φ ⁻¹' V)) (S.measure.restrict V) := by
    rw [← Measure.restrict_restrict_of_subset hVsrc]
    exact hmp.restrict_preimage hV
  have hD : MeasurableSet D := (actual_original_off_axis_source_open S.completion ν C).measurableSet
  have hι : MeasurePreserving ι μd (μc.restrict D) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe hD μc⟩
  have hρ : Continuous ρ := (actual_normalized_cover_density_smooth ν _ _
    (hGeom.metric.2.1.2.1 s)).continuous
  obtain ⟨a, ha⟩ := compact_density_upper hL hρ.continuousOn
  obtain ⟨b, c, hb, hc, hcmp⟩ := actual_raw_original_tensor_lift_two_sided_compact_bound S hGeom s L hL
  let cRank := c ^ (CovariantSobolev.tensorRank 1 j.val)
  let B := ENNReal.ofReal cRank * (a : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
  have hbound (d : NativeCore →₀ ℝ) : ‖J (coreMap S k SX hSX d)‖ ≤ B.toReal * ‖R (coreMap S k SX hSX d)‖ := by
    let x := coreMap S k SX hSX d
    let T := actualOriginalCoreCoefficientNativeSmoothTensor S 1 k d
    let H := actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j.val s d
    let f : P → F₀ := fun q => lowerSlot S k SX j x q
    let r := R x
    have hH : H.val =
        (actualOriginalNativeSmoothJetLinear S 1 j.val T).val :=
      actual_original_core_coefficient_higher_chart_tensor_value S 1 k hGeom hP j.val s d
    have hNativeRead (q : P) :
        CovariantSobolev.weightedJet Ad S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) T.val j.val q =
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) Ad
          S.metricData.metric q ASDDomains.coefficientBasis (H.val q) := by
      have hJet : CovariantSobolev.jetAt Ad S.metricData.metric S.nativeAdjoint.val T.val j.val q =
          fun v => H.val q v := by
        rw [hH, actual_original_native_smooth_jet_linear_value]
        exact (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
          S.metricData.metric S.reference.val.val S.nativeAdjoint T.val T.property j.val q).symm
      simpa only [one_smul] using!
        (LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout Ad S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T.val j.val q (H.val q) hJet)
    have hslot : f =ᵐ[S.measure] fun q =>
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) Ad
          S.metricData.metric q ASDDomains.coefficientBasis (H.val q) := by
      have he := actual_original_source_coefficient_jet_value S k SX hSX SX
        (ContinuousLinearEquiv.refl ℝ SX) d
      change x.val = _ at he
      change (fun q => x.val.ofLp I q) =ᵐ[S.measure] _
      rw [he]
      have hAE := actual_original_core_coefficient_chart_higher_jet_ae S 1 k s I d
      rw [← actual_original_core_coefficient_native_smooth_tensor_value S 1 k s d] at hAE
      exact hAE.trans (Eventually.of_forall hNativeRead)
    have hr : (fun z => r z) =ᵐ[volume] fun z => ψ z •
        originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 1 j.val) H.val H.property z :=
      actual_original_source_higher_compact_tensor_read_coeff_value S k SX hSX hGeom hP j.val hj
        s L hL hLU SX (ContinuousLinearEquiv.refl ℝ SX) ψ hψ hψL d
    have hfA : AEStronglyMeasurable f (S.measure.restrict V) :=
      (Lp.memLp (lowerSlot S k SX j x)).aestronglyMeasurable.restrict
    have hrL : ∀ᵐ z ∂μd.restrict (φ ⁻¹' V), r z.val = ψ z.val •
        originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 1 j.val) H.val H.property z.val := by
      have hrr := hr.filter_mono
        ((withDensity_absolutelyContinuous (volume : Measure E4) (fun z => ENNReal.ofReal (ρ z))).ae_le)
      exact ae_restrict_of_ae (hι.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae hrr))
    have hfL := hφ.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae (s := V) hslot)
    have hp : ∀ᵐ z ∂μd.restrict (φ ⁻¹' V), ‖(f ∘ φ) z‖ ≤
        cRank * ‖(L.indicator (fun z => r z) ∘ ι) z‖ := by
      filter_upwards [hrL,hfL,ae_restrict_mem (hmp.measurable hV)] with z hz hzf hzV
      have hzQ := hVpre z hzV
      have hzL := hQL hzQ
      change ‖f (φ z)‖ ≤ cRank * ‖L.indicator (fun z => r z) z.val‖
      rw [Set.indicator_of_mem hzL, hz, hψQ _ hzQ, one_smul]
      have hzF : f (φ z) =
          CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) Ad
            S.metricData.metric (φ z) ASDDomains.coefficientBasis (H.val (φ z)) := hzf
      rw [hzF]
      exact (hcmp (CovariantSobolev.tensorRank 1 j.val) H.val H.property
        ASDDomains.coefficientDimension ASDDomains.coefficientBasis z hzL).2
    have hI := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (g := L.indicator (fun z => r z) ∘ ι) (c := cRank) (hfA.comp_measurePreserving hφ) hp 2
    have hRmeas : AEStronglyMeasurable (L.indicator (fun z => r z)) (μc.restrict D) :=
      (((Lp.memLp r).indicator hL.measurableSet).aestronglyMeasurable.mono_ac
        (withDensity_absolutelyContinuous _ _)).restrict
    have hII : eLpNorm (L.indicator (fun z => r z) ∘ ι) 2 (μd.restrict (φ ⁻¹' V)) ≤
        (a : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm (fun z => r z) 2 volume := by
      calc
        _ ≤ eLpNorm (L.indicator (fun z => r z) ∘ ι) 2 μd :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = eLpNorm (L.indicator (fun z => r z)) 2 (μc.restrict D) :=
          eLpNorm_comp_measurePreserving hRmeas hι
        _ ≤ eLpNorm (L.indicator (fun z => r z)) 2 μc :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = eLpNorm (fun z => r z) 2 (μc.restrict L) :=
          eLpNorm_indicator_eq_eLpNorm_restrict hL.measurableSet
        _ ≤ (a : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal *
            eLpNorm (fun z => r z) 2 (volume.restrict L) := eLpNorm_le_of_measure_le_smul ha
        _ ≤ _ := mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _
    have hIII : eLpNorm f 2 (S.measure.restrict V) ≤ B * eLpNorm (fun z => r z) 2 volume := by
      rw [← eLpNorm_comp_measurePreserving hfA hφ]
      exact hI.trans (by simpa only [B, mul_assoc] using mul_le_mul_right hII (ENNReal.ofReal cRank))
    change ‖cutLp S.measure V hV (lowerSlot S k SX j x)‖ ≤ B.toReal * ‖r‖
    rw [cutSlot_norm_eq, Lp.norm_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hB (Lp.memLp r).eLpNorm_ne_top) hIII
  apply compact_of_dense_coordinate_comparison (coreMap S k SX hSX) (coreMap_dense S k SX hSX)
    J (fun d => R (coreMap S k SX hSX d)) B.toReal ENNReal.toReal_nonneg
  · apply ((show IsCompactOperator (R.toLinearMap : SX → _) from hR).isCompact_closure_image_closedBall 2).totallyBounded.subset
    rintro _ ⟨d, hd, rfl⟩
    exact subset_closure ⟨coreMap S k SX hSX d, by simpa [Metric.mem_closedBall] using hd, rfl⟩
  · intro a b
    simpa only [dist_eq_norm, map_sub] using hbound (a - b)


end OriginalHighSlots

set_option linter.style.haveILetI false in
/-- The same axis-window lower native slot is a compact restriction with norm at most one. -/
theorem the_original_asd_axis_windows_keep_their_actual_compact_lower_native_slots :
    ExpectedWholeB2272.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro hGeom k SX hSX s Q hQ hQC V hV hVQ j i F L
  let J := lowerSlot S k SX j
  let JK := (cutLp S.measure V hV).comp J
  refine ⟨JK, ?_, ?_, fun x => cutLp_value S.measure V hV (J x)⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    change ‖cutLp S.measure V hV (J x)‖ ≤ ‖x‖
    rw [cutSlot_norm_eq]
    calc
      _ ≤ ‖J x‖ := ENNReal.toReal_mono (Lp.memLp (J x)).eLpNorm_ne_top
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
      _ ≤ ‖x‖ := PiLp.norm_apply_le x.val i
  · by_cases hP : Nonempty P
    · exact axis_window_has_compact_cut S k SX hSX j hGeom hP s Q hQ hQC V hV hVQ
    · have hzero : (JK : SX → L) = 0 := by
        funext x
        apply Lp.ext
        exact Eventually.of_forall fun q => (hP ⟨q⟩).elim
      rw [hzero]
      exact isCompactOperator_zero

end KnotHolonomy.ProofExecution20261113.OriginalASDAxisWindowsKeepTheirActualCompactLowerNativeSlots
