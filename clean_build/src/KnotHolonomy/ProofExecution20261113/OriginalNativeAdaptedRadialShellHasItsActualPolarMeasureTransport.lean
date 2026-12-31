import KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell

noncomputable section
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff ENNReal MeasureTheory Manifold BigOperators Matrix InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay (Z2 Z3 Z4 tangentPart bulkCoord₄)
open KnotHolonomy.ProofExecution20261113.OriginalPolarAdaptedShellHasItsActualNativeSignedStokes
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeAdaptedRadialShellHasItsActualPolarMeasureTransport
universe u
local notation "N4" => Model 4
local notation "I4" => 𝓘(ℝ, N4)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "basis4" => (EuclideanSpace.basisFun (Fin 4) ℝ)

open private same_chart_normal_radius_positive tube_membership coordinate_tube_compact coordinate_tubes_mono
  annulus_membership image_within_compact_measurable native_region_target_image
  native_measurable_restricted_to_actual_chart actual_finite_disjoint_integral exact_finite_partition
  measuredPart measurable_part from
    KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open private gram_matrix_of_frame_change gram_sqrt_covariance chart_inverse_aemeasurable from
  KnotHolonomy.ProofExecution20261113.ASDMetricVolumeConstruction
open private native_sign_abs_jacobian native_sign_either native_sign_square actual_ordered_rank4_alternating_det
  original_coordinate_tube_convex actual_adapted_orientation_coeff_is_continuous
  actual_adapted_orientation_coeff_ne_zero anchor_original_tube_and_normal_slots
  same_connected_nonzero_real_sign from
    KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open private polar_ordered_det polar_normal_radius polar_cut_is_injective exact_polar_image_of_original_annulus
  polar_box_mem_iff polar_cut_mem_iff polar_box_maps_to_same_tube plane_inside_box_has_zero_volume
  polar_map_contDiff from
    KnotHolonomy.ProofExecution20261113.OriginalPolarAdaptedShellHasItsActualNativeSignedStokes
open private actual_intrinsic_top_read_after_native_measure from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open private originalInverseChart genuineExtOrientationCoefficient_nonzero_in_actual_chart from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression

section Geometry
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
local notation "P" => ASDGeometry.Complement G

/-- The actual positive adapted open domain, no angular branch yet. -/
def nativePositiveAdaptedDomain (C : ASDGeometry.AdaptedNormalChart G) : Set N4 :=
  C.chart.source ∩ {x | 0 < ‖ASDGeometry.normalProjection x‖}

theorem native_positive_adapted_domain_open (C : ASDGeometry.AdaptedNormalChart G) :
    IsOpen (nativePositiveAdaptedDomain C) :=
  C.chart.open_source.inter (isOpen_lt continuous_const ASDGeometry.normalProjection.continuous.norm)

def nativeAdaptedPhysicalPoint (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P) (x : N4) : P := by
  classical
  exact if hx : x ∈ nativePositiveAdaptedDomain C then
    ⟨C.chart x, (same_chart_normal_radius_positive C hx.1).mpr hx.2⟩
  else p₀

theorem native_adapted_physical_point_original_value (C : ASDGeometry.AdaptedNormalChart G)
    (p₀ : P) (x : N4) (hx : x ∈ nativePositiveAdaptedDomain C) :
    (nativeAdaptedPhysicalPoint C p₀ x).val = C.chart x := by
  simp [nativeAdaptedPhysicalPoint,hx]

theorem native_adapted_physical_point_smooth_at (C : ASDGeometry.AdaptedNormalChart G)
    (p₀ : P) (x : N4) (hx : x ∈ nativePositiveAdaptedDomain C) :
    ContMDiffAt I4 I4 ∞ (nativeAdaptedPhysicalPoint C p₀) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let U := nativePositiveAdaptedDomain C
  let F := nativeAdaptedPhysicalPoint C p₀
  have hEq : ∀ y ∈ U, (Subtype.val ∘ F) y = C.chart y :=
    fun y hy => native_adapted_physical_point_original_value C p₀ y hy
  have hS : ContMDiffWithinAt I4 (𝓡 4) ∞ (Subtype.val ∘ F) U x :=
    (C.smooth x hx.1).mono inter_subset_left |>.congr hEq (hEq x hx)
  have hU : IsOpen U := native_positive_adapted_domain_open C
  exact ((ContMDiffWithinAt.subtypeVal_comp_iff G.complementOpen F U x).mp hS).contMDiffAt
    (hU.mem_nhds hx)

theorem native_adapted_physical_point_on_open_domain (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P) :
    ContMDiffOn I4 I4 ∞ (nativeAdaptedPhysicalPoint C p₀) (nativePositiveAdaptedDomain C) :=
  fun x hx => (native_adapted_physical_point_smooth_at C p₀ x hx).contMDiffWithinAt

theorem native_adapted_physical_point_injective (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P) :
    InjOn (nativeAdaptedPhysicalPoint C p₀) (nativePositiveAdaptedDomain C) := by
  intro x hx y hy h
  apply C.chart.injOn hx.1 hy.1
  rw [← native_adapted_physical_point_original_value C p₀ x hx,
      ← native_adapted_physical_point_original_value C p₀ y hy, h]

/-- The pulled actual metric, evaluated on the genuine adapted derivative.
There is no fixed density substituted for the original metric. -/
def actualAdaptedGram {g : ASDGeometry.Metric G} (C : ASDGeometry.AdaptedNormalChart G)
    (p₀ : P) (x : N4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let p := nativeAdaptedPhysicalPoint C p₀ x
  let D := mfderiv I4 I4 (nativeAdaptedPhysicalPoint C p₀) x
  fun i j => g.tensor p (D (basis4 i)) (D (basis4 j))

def actualAdaptedMetricDensity (g : ASDGeometry.Metric G)
    (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P) (x : N4) : ℝ :=
  Real.sqrt (actualAdaptedGram (g := g) C p₀ x).det

theorem original_native_adapted_chart_differential_reads_true_ambient
    (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P) (x : N4)
    (hx : x ∈ nativePositiveAdaptedDomain C) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (mfderiv I4 I4 (nativeAdaptedPhysicalPoint C p₀) x : N4 →L[ℝ] N4) =
      mfderiv I4 (𝓡 4) C.chart x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let F := nativeAdaptedPhysicalPoint C p₀
  let inc : P → Completion.Ambient d := Subtype.val
  have hf := (native_adapted_physical_point_smooth_at C p₀ x hx).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt I4 (𝓡 4) inc (F x) :=
    (contMDiff_subtype_val (I := (𝓡 4)) (U := G.complementOpen) (n := ∞)).mdifferentiableAt (by simp)
  have hEq : (inc ∘ F) =ᶠ[𝓝 x] C.chart := by
    filter_upwards [(native_positive_adapted_domain_open C).mem_nhds hx] with y hy
    exact native_adapted_physical_point_original_value C p₀ y hy
  change (mfderiv I4 I4 F x : N4 →L[ℝ] N4) = mfderiv I4 (𝓡 4) C.chart x
  have h := mfderiv_comp x hi hf
  have hid := original_complement_inclusion_derivative_is_identity G (F x)
  ext v
  have hv := congrArg (fun L : N4 →L[ℝ] N4 => L v) h
  change (mfderiv I4 (𝓡 4) (inc ∘ F) x : N4 →L[ℝ] N4) v =
    (mfderiv I4 (𝓡 4) inc (F x) : N4 →L[ℝ] N4) ((mfderiv I4 I4 F x : N4 →L[ℝ] N4) v) at hv
  rw [hid] at hv
  have he := congrArg (fun L : N4 →L[ℝ] N4 => L v) (hEq.mfderiv_eq (I := I4) (I' := (𝓡 4)))
  exact hv.symm.trans he

end Geometry
section CoordinateCalculus
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
local notation "P" => ASDGeometry.Complement G

def actualAdaptedExtRechart (C : ASDGeometry.AdaptedNormalChart G) (p₀ a : P) : N4 → N4 :=
  (extChartAt I4 a) ∘ nativeAdaptedPhysicalPoint C p₀

def actualAdaptedExtOverlap (C : ASDGeometry.AdaptedNormalChart G) (p₀ a : P) : Set N4 :=
  nativePositiveAdaptedDomain C ∩
    nativeAdaptedPhysicalPoint C p₀ ⁻¹' (extChartAt I4 a).source

theorem actual_adapted_ext_overlap_open (C : ASDGeometry.AdaptedNormalChart G) (p₀ a : P) :
    IsOpen (actualAdaptedExtOverlap C p₀ a) :=
  (native_adapted_physical_point_on_open_domain C p₀).continuousOn.isOpen_inter_preimage
    (native_positive_adapted_domain_open C) (isOpen_extChartAt_source a)

theorem actual_adapted_ext_rechart_smooth_at (C : ASDGeometry.AdaptedNormalChart G) (p₀ a : P)
    (x : N4) (hx : x ∈ actualAdaptedExtOverlap C p₀ a) :
    ContDiffAt ℝ ∞ (actualAdaptedExtRechart C p₀ a) x := by
  have hF := native_adapted_physical_point_smooth_at C p₀ x hx.1
  have he : ContMDiffOn I4 I4 ∞ (extChartAt I4 a) (extChartAt I4 a).source := by
    simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := I4) (x := a))
  exact (he.contMDiffAt ((isOpen_extChartAt_source a).mem_nhds hx.2) |>.comp x hF).contDiffAt

theorem actual_adapted_ext_rechart_inj (C : ASDGeometry.AdaptedNormalChart G) (p₀ a : P) :
    InjOn (actualAdaptedExtRechart C p₀ a) (actualAdaptedExtOverlap C p₀ a) := by
  intro x hx y hy hp
  exact native_adapted_physical_point_injective C p₀ hx.1 hy.1
    ((extChartAt I4 a).injOn hx.2 hy.2 hp)

private theorem actual_adapted_ext_rechart_inverse
    (C : ASDGeometry.AdaptedNormalChart G) (p₀ a : P)
    (x : N4) (hx : x ∈ actualAdaptedExtOverlap C p₀ a) :
    (extChartAt I4 a).symm (actualAdaptedExtRechart C p₀ a x) =
      nativeAdaptedPhysicalPoint C p₀ x :=
  (extChartAt I4 a).left_inv hx.2

open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
  (originalRelativeNativeChartTangent)

private theorem actual_native_adapted_ext_differential
    (C : ASDGeometry.AdaptedNormalChart G) (p₀ a : P)
    (x : N4) (hx : x ∈ actualAdaptedExtOverlap C p₀ a) :
    (mfderiv I4 I4 (nativeAdaptedPhysicalPoint C p₀) x : N4 →L[ℝ] N4) =
      (originalRelativeNativeChartTangent a (actualAdaptedExtRechart C p₀ a x)).comp
        (fderiv ℝ (actualAdaptedExtRechart C p₀ a) x) := by
  let F := nativeAdaptedPhysicalPoint C p₀
  let q := actualAdaptedExtRechart C p₀ a
  let e := extChartAt I4 a
  let z := q x
  have hQ : MDifferentiableAt I4 I4 q x :=
    ((actual_adapted_ext_rechart_smooth_at C p₀ a x hx).differentiableAt (by simp)).mdifferentiableAt
  have hz : z ∈ e.target := e.map_source hx.2
  have hI₀ : ContMDiffAt I4 I4 ∞ (originalInverseChart a) z :=
    (contMDiffOn_extChartAt_symm (I := I4) a).contMDiffAt ((isOpen_extChartAt_target a).mem_nhds hz)
  have hI := hI₀.mdifferentiableAt (by simp)
  have hE : F =ᶠ[𝓝 x] (originalInverseChart a) ∘ q := by
    filter_upwards [(actual_adapted_ext_overlap_open C p₀ a).mem_nhds hx] with y hy
    exact (actual_adapted_ext_rechart_inverse C p₀ a y hy).symm
  have hComp := mfderiv_comp x hI hQ
  have hDe : mfderiv I4 I4 q x = fderiv ℝ q x := mfderiv_eq_fderiv
  rw [hDe] at hComp
  change (mfderiv I4 I4 F x : N4 →L[ℝ] N4) = _
  rw [hE.mfderiv_eq,hComp]
  ext v
  rfl

private theorem chartFrame_matches_real_derivative_column (a : P) (z : N4) (i : Fin 4) :
    chartFrame a z i = originalRelativeNativeChartTangent a z (basis4 i) := by
  simp only [chartFrame,originalRelativeNativeChartTangent,originalInverseChart,EuclideanSpace.basisFun_apply]
  rfl

private theorem true_gram_by_change_of_ordered_columns
    (T : N4 →L[ℝ] N4 →L[ℝ] ℝ) (L Q : N4 →L[ℝ] N4) :
    Real.sqrt ((Matrix.of (fun i j : Fin 4 => T (L (Q (basis4 i))) (L (Q (basis4 j))))).det) =
      |LinearMap.det Q.toLinearMap| *
        Real.sqrt ((Matrix.of (fun i j : Fin 4 => T (L (basis4 i)) (L (basis4 j)))).det) := by
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let M := LinearMap.toMatrix B B Q.toLinearMap
  have hcol (i : Fin 4) : L (Q (basis4 i)) = ∑ k, M k i • L (basis4 k) := by
    have hR := congrArg L (B.sum_repr (Q (B i)))
    rw [map_sum] at hR
    symm
    calc
      _ = ∑ k, L ((B.repr (Q (B i)) k) • B k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [map_smul]
        change (LinearMap.toMatrix B B Q.toLinearMap) k i • L (B k) =
          (B.repr (Q (B i)) k) • L (B k)
        rw [LinearMap.toMatrix_apply]
        rfl
      _ = _ := hR
  have hG := gram_matrix_of_frame_change T (fun i => L (basis4 i)) (fun i => L (Q (basis4 i))) M hcol
  rw [hG,gram_sqrt_covariance,LinearMap.det_toMatrix]
  
theorem original_adapted_density_has_actual_local_metric_jacobian
    (g : ASDGeometry.Metric G) (C : ASDGeometry.AdaptedNormalChart G) (p₀ a : P)
    (x : N4) (hx : x ∈ actualAdaptedExtOverlap C p₀ a) :
    actualAdaptedMetricDensity g C p₀ x =
      |LinearMap.det (fderiv ℝ (actualAdaptedExtRechart C p₀ a) x).toLinearMap| *
        AdjointCoordinateDensity.density G g a (actualAdaptedExtRechart C p₀ a x) := by
  let q := actualAdaptedExtRechart C p₀ a
  let z := q x
  let L := originalRelativeNativeChartTangent a z
  let Q := fderiv ℝ q x
  let p := nativeAdaptedPhysicalPoint C p₀ x
  have he : (extChartAt I4 a).symm z = p := actual_adapted_ext_rechart_inverse C p₀ a x hx
  have hD := actual_native_adapted_ext_differential C p₀ a x hx
  have hCol (i : Fin 4) : (mfderiv I4 I4 (nativeAdaptedPhysicalPoint C p₀) x : N4 →L[ℝ] N4)
      (basis4 i) = L (Q (basis4 i)) :=
    congrArg (fun A : N4 →L[ℝ] N4 => A (basis4 i)) hD
  have hFirst : actualAdaptedGram (g := g) C p₀ x =
      Matrix.of (fun i j : Fin 4 => g.tensor p (L (Q (basis4 i))) (L (Q (basis4 j)))) := by
    ext i j
    change g.tensor p ((mfderiv I4 I4 (nativeAdaptedPhysicalPoint C p₀) x : N4 →L[ℝ] N4)
      (basis4 i)) ((mfderiv I4 I4 (nativeAdaptedPhysicalPoint C p₀) x : N4 →L[ℝ] N4) (basis4 j)) = _
    rw [hCol i,hCol j]
    rfl
  have hSecond : ASDGeometry.chartMetricGram G g a z =
      Matrix.of (fun i j : Fin 4 => g.tensor p (L (basis4 i)) (L (basis4 j))) := by
    ext i j
    change g.tensor ((extChartAt I4 a).symm z) (chartFrame a z i) (chartFrame a z j) = _
    rw [he,chartFrame_matches_real_derivative_column,chartFrame_matches_real_derivative_column]
    rfl
  change Real.sqrt (actualAdaptedGram (g := g) C p₀ x).det =
    |LinearMap.det Q.toLinearMap| * Real.sqrt (ASDGeometry.chartMetricGram G g a z).det
  rw [hFirst,hSecond]
  exact true_gram_by_change_of_ordered_columns (g.tensor p) L Q

private theorem original_adapted_orientation_reads_actual_local_det
    (C : ASDGeometry.AdaptedNormalChart G) (p₀ a : P)
    (x : N4) (hx : x ∈ actualAdaptedExtOverlap C p₀ a) :
    originalAdaptedOrientationCoefficient C x =
      genuineExtOrientationCoefficient a (actualAdaptedExtRechart C p₀ a x) *
        LinearMap.det (fderiv ℝ (actualAdaptedExtRechart C p₀ a) x).toLinearMap := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let q := actualAdaptedExtRechart C p₀ a
  let z := q x
  let L := originalRelativeNativeChartTangent a z
  let Q := fderiv ℝ q x
  let p := nativeAdaptedPhysicalPoint C p₀ x
  have he : (extChartAt I4 a).symm z = p := actual_adapted_ext_rechart_inverse C p₀ a x hx
  have hp := native_adapted_physical_point_original_value C p₀ x hx.1
  have hD := actual_native_adapted_ext_differential C p₀ a x hx
  let O : N4 [⋀^Fin 4]→L[ℝ] ℝ := (G.ambientOrientation.topForm p.val).compContinuousLinearMap L
  have hOld : genuineExtOrientationCoefficient a z = O rbasis := by
    unfold genuineExtOrientationCoefficient ASDGeometry.orientationForm
    rw [he,original_complement_inclusion_derivative_is_identity G p]
    change G.ambientOrientation.topForm p.val (fun i => (ContinuousLinearMap.id ℝ N4) (chartFrame a z i)) =
      G.ambientOrientation.topForm p.val (fun i => L (rbasis i))
    congr 1
    funext i
    change chartFrame a z i = L (rbasis i)
    simpa only [EuclideanSpace.basisFun_apply,rbasis] using chartFrame_matches_real_derivative_column a z i
  have hNew : originalAdaptedOrientationCoefficient C x = O (fun i => Q (rbasis i)) := by
    unfold originalAdaptedOrientationCoefficient
    rw [← hp,← original_native_adapted_chart_differential_reads_true_ambient C p₀ x hx.1,hD]
    rfl
  rw [hNew,hOld]
  exact actual_ordered_rank4_alternating_det O Q

end CoordinateCalculus
section NativeMeasureCells
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G
local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

private theorem same_native_ext_restrict_measure
    (hS : S.GeometryConditions) (a : P) (Z : Set N4)
    (hZ : MeasurableSet Z) (hZT : Z ⊆ (extChartAt I4 a).target) :
    Measure.map (extChartAt I4 a) (S.measure.restrict (nativeRankRegion a Z)) =
      ((volume : Measure N4).restrict Z).withDensity
        (fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G S.metricData.metric a z)) := by
  let e := extChartAt I4 a
  let μ := S.measure
  have he := MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ
  have hm := Measure.restrict_map_of_aemeasurable he hZ
  rw [Measure.restrict_restrict' (isOpen_extChartAt_source a).measurableSet, Set.inter_comm] at hm
  change Measure.map e (μ.restrict (e.source ∩ e ⁻¹' Z)) = _
  rw [← hm,AdjointCoordinateDensity.metricVolume_map_density S.metricData.metric a μ hS.volume,
    MeasureTheory.restrict_withDensity hZ,Measure.restrict_restrict_of_subset hZT]

/-- Both the actual finite Bochner read and its integrability, on an arbitrary
measurable part of a genuine compact native ext-chart window. -/
private theorem same_native_chart_local_integral_and_weighted_integrability
    (hS : S.GeometryConditions) (a : P) (Y Z : Set N4)
    (hY : IsCompact Y) (hYT : Y ⊆ (extChartAt I4 a).target)
    (hZY : Z ⊆ Y) (hZ : MeasurableSet Z) (f : P → ℝ)
    (hf : IntegrableOn f (nativeRankRegion a Z) S.measure) :
    MeasurableSet (nativeRankRegion a Z) ∧
    IntegrableOn (fun z => AdjointCoordinateDensity.density G S.metricData.metric a z *
      f ((extChartAt I4 a).symm z)) Z ∧
    (∫ p in nativeRankRegion a Z, f p ∂S.measure) =
      ∫ z in Z, AdjointCoordinateDensity.density G S.metricData.metric a z *
        f ((extChartAt I4 a).symm z) := by
  let e := extChartAt I4 a
  let W := nativeRankRegion a Z
  let μ := S.measure.restrict W
  let η := Measure.map e μ
  let ρ := AdjointCoordinateDensity.density G S.metricData.metric a
  have hZT := hZY.trans hYT
  have hW : MeasurableSet W := by
    rw [show W = e.symm '' Z from native_region_target_image a Z hZT]
    exact image_within_compact_measurable hY hZY hZ
      ((continuousOn_extChartAt_symm (I := I4) a).mono hYT) (e.symm.injOn.mono hYT)
  have hSrc : W ⊆ e.source := inter_subset_left
  have he : AEMeasurable e μ :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a S.measure).mono_measure
      (Measure.restrict_mono_set _ hSrc)
  have hT : ∀ᵐ z ∂η, z ∈ e.target := by
    apply (ae_map_iff he (p := fun z => z ∈ e.target) (isOpen_extChartAt_target a).measurableSet).2
    filter_upwards [ae_restrict_mem hW] with p hp
    exact e.map_source (hSrc hp)
  have heSymm : AEMeasurable e.symm η := by
    have h := chart_inverse_aemeasurable a η
    rw [Measure.restrict_eq_self_of_ae_mem hT] at h
    exact h
  have hBack : Measure.map e.symm η = μ := by
    rw [AEMeasurable.map_map_of_aemeasurable heSymm he]
    calc
      Measure.map (e.symm ∘ e) μ = Measure.map id μ := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem hW] with p hp
        exact e.left_inv (hSrc hp)
      _ = μ := Measure.map_id
  have hFMap : Integrable f (Measure.map e.symm η) := hBack.symm ▸ hf
  have hF : Integrable (f ∘ e.symm) η := hFMap.comp_aemeasurable heSymm
  have hρ : AEMeasurable ρ ((volume : Measure N4).restrict Z) :=
    ((AdjointCoordinateDensity.density_contDiffOn S.metricData.metric a).continuousOn.mono
      hZT).aemeasurable hZ
  have hPos : ∀ᵐ z ∂((volume : Measure N4).restrict Z), 0 ≤ ρ z := by
    filter_upwards [ae_restrict_mem hZ] with z hz
    exact (AdjointCoordinateDensity.density_pos S.metricData.metric a z (hZT hz)).le
  have hη : η = ((volume : Measure N4).restrict Z).withDensity (fun z => ENNReal.ofReal (ρ z)) :=
    same_native_ext_restrict_measure S hS a Z hZ hZT
  have hInt : IntegrableOn (fun z => ρ z * f (e.symm z)) Z := by
    rw [hη] at hF
    have h := (integrable_withDensity_iff_integrable_smul₀' hρ.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hF
    apply h.congr
    filter_upwards [hPos] with z hz
    rw [ENNReal.toReal_ofReal hz]
    rfl
  refine ⟨hW,hInt,?_⟩
  change (∫ p, f p ∂μ) = _
  rw [← hBack, integral_map heSymm hFMap.aestronglyMeasurable, hη]
  exact original_rank_integral_of_nonnegative_chart_density Z _ ρ hρ hPos

private theorem exact_adapted_native_cell_pullback
    (hS : S.GeometryConditions) (C : ASDGeometry.AdaptedNormalChart G) (p₀ a : P)
    (H D : Set N4) (hH : IsCompact H) (hD : MeasurableSet D)
    (hDH : D ⊆ H) (hHU : H ⊆ actualAdaptedExtOverlap C p₀ a)
    (f : P → ℝ) (hf : IntegrableOn f (nativeAdaptedPhysicalPoint C p₀ '' D) S.measure) :
    MeasurableSet (nativeAdaptedPhysicalPoint C p₀ '' D) ∧
    IntegrableOn (fun x => actualAdaptedMetricDensity S.metricData.metric C p₀ x *
      f (nativeAdaptedPhysicalPoint C p₀ x)) D ∧
    (∫ p in nativeAdaptedPhysicalPoint C p₀ '' D, f p ∂S.measure) =
      ∫ x in D, actualAdaptedMetricDensity S.metricData.metric C p₀ x *
        f (nativeAdaptedPhysicalPoint C p₀ x) := by
  let F := nativeAdaptedPhysicalPoint C p₀
  let U := actualAdaptedExtOverlap C p₀ a
  let q := actualAdaptedExtRechart C p₀ a
  let e := extChartAt I4 a
  let Y := q '' H
  let Z := q '' D
  have hDU : D ⊆ U := hDH.trans hHU
  have hQ : ContinuousOn q H := fun x hx =>
    (actual_adapted_ext_rechart_smooth_at C p₀ a x (hHU hx)).continuousAt.continuousWithinAt
  have hQinj := actual_adapted_ext_rechart_inj C p₀ a
  have hY : IsCompact Y := hH.image_of_continuousOn hQ
  have hYT : Y ⊆ e.target := by
    rintro z ⟨x,hx,rfl⟩
    exact e.map_source (hHU hx).2
  have hZ : MeasurableSet Z :=
    image_within_compact_measurable hH hDH hD hQ (hQinj.mono hHU)
  have hZY : Z ⊆ Y := image_mono hDH
  have hR : F '' D = nativeRankRegion a Z := by
    rw [native_region_target_image a Z (hZY.trans hYT)]
    rw [← Set.image_comp]
    exact Set.image_congr (fun x hx => (actual_adapted_ext_rechart_inverse C p₀ a x (hDU hx)).symm)
  have hRInt : IntegrableOn f (nativeRankRegion a Z) S.measure := hR ▸ hf
  obtain ⟨hMeas,hInt,hEq⟩ := same_native_chart_local_integral_and_weighted_integrability S hS
    a Y Z hY hYT hZY hZ f hRInt
  let u : N4 → ℝ := fun z => AdjointCoordinateDensity.density G S.metricData.metric a z * f (e.symm z)
  have hDer (x : N4) (hx : x ∈ D) : HasFDerivWithinAt q (fderiv ℝ q x) D x :=
    ((actual_adapted_ext_rechart_smooth_at C p₀ a x (hDU hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hI : InjOn q D := hQinj.mono hDU
  have hCOV := integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure N4) hD hDer hI u
  have hWint := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume : Measure N4) hD hDer hI u).mp hInt
  have hRead (x : N4) (hx : x ∈ D) :
    |LinearMap.det (fderiv ℝ q x).toLinearMap| • u (q x) =
      actualAdaptedMetricDensity S.metricData.metric C p₀ x * f (F x) := by
    have hDensity : actualAdaptedMetricDensity S.metricData.metric C p₀ x =
        |LinearMap.det (fderiv ℝ q x).toLinearMap| *
          AdjointCoordinateDensity.density G S.metricData.metric a (q x) :=
      original_adapted_density_has_actual_local_metric_jacobian S.metricData.metric C p₀ a x (hDU hx)
    have hBack : e.symm (q x) = F x := actual_adapted_ext_rechart_inverse C p₀ a x (hDU hx)
    change |LinearMap.det (fderiv ℝ q x).toLinearMap| *
      (AdjointCoordinateDensity.density G S.metricData.metric a (q x) * f (e.symm (q x))) = _
    rw [hBack,hDensity,mul_assoc]
  have heqAE : (fun x => |LinearMap.det (fderiv ℝ q x).toLinearMap| • u (q x)) =ᵐ[
      (volume : Measure N4).restrict D] (fun x =>
        actualAdaptedMetricDensity S.metricData.metric C p₀ x * f (F x)) :=
    (ae_restrict_mem hD).mono (fun x hx => hRead x hx)
  refine ⟨?_,hWint.congr heqAE,?_⟩
  · change MeasurableSet (F '' D)
    rwa [hR]
  · change (∫ p in F '' D, f p ∂S.measure) = _
    rw [hR]
    exact (hEq.trans hCOV).trans (integral_congr_ae heqAE)

private theorem finite_actual_adapted_cover_from_centered_native_charts
    (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P) (H : Set N4)
    (hH : IsCompact H) (hU : H ⊆ nativePositiveAdaptedDomain C) :
    ∃ (n : ℕ) (a : Fin n → P) (K : Fin n → Set N4),
      (∀ i, IsCompact (K i) ∧ K i ⊆ actualAdaptedExtOverlap C p₀ (a i)) ∧ H ⊆ ⋃ i, K i := by
  classical
  let a₀ : H → P := fun x => nativeAdaptedPhysicalPoint C p₀ x.val
  have hA (x : H) : x.val ∈ actualAdaptedExtOverlap C p₀ (a₀ x) :=
    ⟨hU x.property,mem_extChartAt_source (a₀ x)⟩
  have hBall (x : H) : ∃ e > 0, Metric.ball x.val e ⊆ actualAdaptedExtOverlap C p₀ (a₀ x) :=
    Metric.isOpen_iff.mp (actual_adapted_ext_overlap_open C p₀ (a₀ x)) x.val (hA x)
  choose e he hsub using hBall
  let balls : H → Set N4 := fun x => Metric.ball x.val (e x/2)
  have hB : H ⊆ ⋃ i, balls i := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (half_pos (he ⟨x,hx⟩))⟩
  obtain ⟨T,hT⟩ := hH.elim_finite_subcover balls (fun _ => Metric.isOpen_ball) hB
  let Q := {i : H // i ∈ T}
  let t := Fintype.equivFin Q
  let a := fun i => a₀ (t.symm i).val
  let B := fun i => Metric.closedBall (t.symm i).val.val (e (t.symm i).val/2)
  refine ⟨Fintype.card Q,a,B,?_,?_⟩
  · intro i
    exact ⟨isCompact_closedBall _ _,(Metric.closedBall_subset_ball (half_lt_self (he (t.symm i).val))).trans
      (hsub (t.symm i).val)⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hT hx)
    obtain ⟨hiT,hiBall⟩ := mem_iUnion.mp hi
    refine mem_iUnion.mpr ⟨t ⟨i,hiT⟩,?_⟩
    simpa only [B,Equiv.symm_apply_apply] using Metric.ball_subset_closedBall hiBall

/-- Derive the exact unsigned density law on each measurable subset of any
compact supported original adapted regular cell, by an actual finite atlas. -/
theorem the_same_native_adapted_volume_transports_its_positive_measurable_subregions
    (hS : S.GeometryConditions) (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P)
    (H D : Set N4) (hH : IsCompact H) (hD : MeasurableSet D)
    (hDH : D ⊆ H) (hU : H ⊆ nativePositiveAdaptedDomain C)
    (f : P → ℝ) (hf : IntegrableOn f (nativeAdaptedPhysicalPoint C p₀ '' D) S.measure) :
    MeasurableSet (nativeAdaptedPhysicalPoint C p₀ '' D) ∧
    IntegrableOn (fun x => actualAdaptedMetricDensity S.metricData.metric C p₀ x *
      f (nativeAdaptedPhysicalPoint C p₀ x)) D ∧
    (∫ p in nativeAdaptedPhysicalPoint C p₀ '' D, f p ∂S.measure) =
      ∫ x in D, actualAdaptedMetricDensity S.metricData.metric C p₀ x *
        f (nativeAdaptedPhysicalPoint C p₀ x) := by
  let F := nativeAdaptedPhysicalPoint C p₀
  let w : N4 → ℝ := fun x => actualAdaptedMetricDensity S.metricData.metric C p₀ x * f (F x)
  obtain ⟨n,a,Kc,hK,hHK⟩ := finite_actual_adapted_cover_from_centered_native_charts S C p₀ H hH hU
  let Pk := measuredPart D Kc
  obtain ⟨hUnion,hPair⟩ := exact_finite_partition D Kc (hDH.trans hHK)
  have hSub (i : Fin n) : Pk i ⊆ D := fun x hx => hx.1.1
  have hPm (i : Fin n) : MeasurableSet (Pk i) := measurable_part hD (fun j => (hK j).1.measurableSet) i
  have hWF (i : Fin n) := exact_adapted_native_cell_pullback S hS C p₀ (a i) (Kc i) (Pk i)
    (hK i).1 (hPm i) (fun x hx => hx.1.2) (hK i).2 f (hf.mono_set (image_mono (hSub i)))
  let I := fun i => F '' Pk i
  have hUi : (⋃ i, I i) = F '' D := by dsimp only [I]; rw [← image_iUnion,hUnion]
  have hIm (i : Fin n) : MeasurableSet (I i) := (hWF i).1
  have hIi : Pairwise (fun i j => Disjoint (I i) (I j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro y ⟨x,hx,rfl⟩ ⟨x',hx',h⟩
    have he := native_adapted_physical_point_injective C p₀ (hU (hDH (hSub j hx')))
      (hU (hDH (hSub i hx))) h
    exact Set.disjoint_left.mp (hPair hij) hx (he ▸ hx')
  have hInt : IntegrableOn w D := by
    rw [← hUnion]
    simpa only [Finset.mem_univ,Set.iUnion_true] using
      (integrableOn_finset_iUnion.mpr (fun i _ => (hWF i).2.1) :
        IntegrableOn w (⋃ i ∈ (Finset.univ : Finset (Fin n)), Pk i))
  refine ⟨?_,hInt,?_⟩
  · rw [← hUi]; exact MeasurableSet.iUnion hIm
  · calc
      (∫ p in F '' D, f p ∂S.measure) = ∑ i : Fin n, (∫ p in I i, f p ∂S.measure) :=
        actual_finite_disjoint_integral I hUi hIm hIi hf
      _ = ∑ i : Fin n, (∫ x in Pk i, w x) := Finset.sum_congr rfl (fun i _ => (hWF i).2.2)
      _ = ∫ x in D, w x := (actual_finite_disjoint_integral Pk hUnion hPm hPair hInt).symm

end NativeMeasureCells
section ExactPositivePolarBranch
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
local notation "P" => ASDGeometry.Complement G

/-- Underlying Cartesian adapted preimage of the original B2817 closed shell. -/
def nativeAdaptedCoordinateClosedShell (lo hi : Z2) (a b : ℝ) : Set N4 :=
  originalCoordinateTube lo hi b ∩ {x | a ≤ ‖ASDGeometry.normalProjection x‖}

def originalPositiveClosedPolarBox (lo hi : Z2) (a b : ℝ) : Set N4 :=
  bulkCoord₄.symm '' polarClosedBox lo hi a b

/-- BOTH radial endpoints are retained; only the duplicated negative
angular seam of the original positive polar parameter box is removed. -/
def originalPositivePolarAngularBranch (lo hi : Z2) (a b : ℝ) : Set N4 :=
  originalPositiveClosedPolarBox lo hi a b ∩ {x | -Real.pi < x 3}

private theorem actual_closed_polar_box_coordinate_iff
    (lo hi : Z2) (a b : ℝ) (x : N4) :
    x ∈ originalPositiveClosedPolarBox lo hi a b ↔
      (![x 0,x 1] : Z2) ∈ Icc lo hi ∧ x 2 ∈ Icc a b ∧ x 3 ∈ Icc (-Real.pi) Real.pi := by
  have h : x ∈ originalPositiveClosedPolarBox lo hi a b ↔ bulkCoord₄ x ∈ polarClosedBox lo hi a b := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hz
    · intro hx
      exact ⟨bulkCoord₄ x,hx,bulkCoord₄.symm_apply_apply x⟩
  rw [h,polar_box_mem_iff]
  rfl

theorem actual_closed_polar_box_is_compact (lo hi : Z2) (a b : ℝ) :
    IsCompact (originalPositiveClosedPolarBox lo hi a b) :=
  isCompact_Icc.image bulkCoord₄.symm.continuous

theorem actual_positive_polar_branch_is_measurable (lo hi : Z2) (a b : ℝ) :
    MeasurableSet (originalPositivePolarAngularBranch lo hi a b) :=
  (actual_closed_polar_box_is_compact lo hi a b).measurableSet.inter
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3)).measurableSet

private theorem actual_positive_closed_polar_box_maps_shell
    (lo hi : Z2) (a b : ℝ) (ha : 0 < a) :
    MapsTo polarEmbedding (originalPositiveClosedPolarBox lo hi a b)
      (nativeAdaptedCoordinateClosedShell lo hi a b) := by
  intro x hx
  have hr := ((actual_closed_polar_box_coordinate_iff lo hi a b x).1 hx).2.1.1
  exact ⟨polar_box_maps_to_same_tube lo hi a b ha.le hx,by
    change a ≤ ‖ASDGeometry.normalProjection (polarEmbedding x)‖
    rw [polar_normal_radius x (ha.le.trans hr)]
    exact hr⟩

private theorem actual_positive_closed_polar_branch_subset_wider_old
    (lo hi : Z2) (a b : ℝ) (ha : 0 < a) :
    originalPositivePolarAngularBranch lo hi a b ⊆ actualPolarSeamCut lo hi (a/2) b := by
  rintro x ⟨hx,hAng⟩
  obtain ⟨hTan,hRad,hAng'⟩ := (actual_closed_polar_box_coordinate_iff lo hi a b x).1 hx
  apply (polar_cut_mem_iff lo hi (a/2) b x).2
  exact ⟨hTan,⟨(half_lt_self ha).trans_le hRad.1,hRad.2⟩,⟨hAng,hAng'.2⟩⟩

theorem original_positive_polar_branch_maps_one_to_one_onto_closed_native_shell
    (lo hi : Z2) (a b : ℝ) (ha : 0 < a) :
    InjOn polarEmbedding (originalPositivePolarAngularBranch lo hi a b) ∧
      polarEmbedding '' originalPositivePolarAngularBranch lo hi a b =
        nativeAdaptedCoordinateClosedShell lo hi a b := by
  have hInc := actual_positive_closed_polar_branch_subset_wider_old lo hi a b ha
  refine ⟨(polar_cut_is_injective lo hi (a/2) b (half_pos ha)).mono hInc,?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact actual_positive_closed_polar_box_maps_shell lo hi a b ha hx.1
  · intro hy
    have hOld : y ∈ originalCoordinateAnnulus lo hi b (a/2) :=
      (annulus_membership lo hi b (a/2) y).2 ⟨hy.1,(half_lt_self ha).trans_le hy.2⟩
    rw [← exact_polar_image_of_original_annulus lo hi (a/2) b (half_pos ha)] at hOld
    obtain ⟨x,hx,he⟩ := hOld
    obtain ⟨hTan,hRad,hAng⟩ := (polar_cut_mem_iff lo hi (a/2) b x).1 hx
    have hTrue := polar_normal_radius x ((half_pos ha).trans hRad.1).le
    have hA : a ≤ x 2 := by rw [← hTrue,he]; exact hy.2
    exact ⟨x,⟨(actual_closed_polar_box_coordinate_iff lo hi a b x).2
      ⟨hTan,⟨hA,hRad.2⟩,⟨hAng.1.le,hAng.2⟩⟩,hAng.1⟩,he⟩

theorem actual_positive_polar_branch_is_ae_closed_box (lo hi : Z2) (a b : ℝ) :
    originalPositivePolarAngularBranch lo hi a b =ᵐ[(volume : Measure N4)]
      originalPositiveClosedPolarBox lo hi a b := by
  let N := {z ∈ polarClosedBox lo hi a b | z 3 = -Real.pi}
  have hNull : (volume : Measure Z4) N = 0 :=
    plane_inside_box_has_zero_volume (polarLo lo a) (polarHi hi b) 3 (-Real.pi)
  have he : ∀ᵐ z ∂(volume : Measure Z4), z ∉ N := by
    apply ae_iff.mpr
    have heq : {z : Z4 | ¬ z ∉ N} = N := by ext z; simp only [mem_ofPred_eq,not_not]
    rwa [heq]
  have hMp := PiLp.volume_preserving_ofLp (Fin 4)
  have hn : ∀ᵐ x ∂(volume : Measure N4), bulkCoord₄ x ∉ N := hMp.quasiMeasurePreserving.ae he
  filter_upwards [hn] with x hx
  apply propext
  constructor
  · exact fun h => h.1
  · intro h
    have hh := (actual_closed_polar_box_coordinate_iff lo hi a b x).1 h
    refine ⟨h,lt_of_le_of_ne hh.2.2.1 ?_⟩
    intro heq
    apply hx
    refine ⟨?_,heq.symm⟩
    exact (polar_box_mem_iff lo hi a b (bulkCoord₄ x)).2 hh

theorem native_adapted_closed_coordinate_shell_compact (lo hi : Z2) (a b : ℝ) :
    IsCompact (nativeAdaptedCoordinateClosedShell lo hi a b) :=
  (coordinate_tube_compact lo hi b).inter_right
    (isClosed_le continuous_const ASDGeometry.normalProjection.continuous.norm)

private theorem actual_adapted_coordinate_closed_shell_is_positive
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (a b : ℝ)
    (ha : 0 < a) (hC : originalCoordinateTube lo hi b ⊆ C.chart.source) :
    nativeAdaptedCoordinateClosedShell lo hi a b ⊆ nativePositiveAdaptedDomain C :=
  fun _ hx => ⟨hC hx.1,ha.trans_le hx.2⟩

theorem actual_closed_shell_image_is_its_original_physical_restriction
    (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P) (lo hi : Z2) (a b : ℝ)
    (ha : 0 < a) (hC : originalCoordinateTube lo hi b ⊆ C.chart.source) :
    nativeAdaptedPhysicalPoint C p₀ '' nativeAdaptedCoordinateClosedShell lo hi a b =
      actualAdaptedClosedShell C lo hi a b := by
  have hD := actual_adapted_coordinate_closed_shell_is_positive C lo hi a b ha hC
  ext p
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨x,hx,(native_adapted_physical_point_original_value C p₀ x (hD hx)).symm.trans
      (congrArg Subtype.val he)⟩
  · rintro ⟨x,hx,he⟩
    exact ⟨x,hx,Subtype.ext ((native_adapted_physical_point_original_value C p₀ x (hD hx)).trans he)⟩

/-- Supply a genuine physical point in the same chosen positive shell.
It is used only for arbitrary off-chart values of total functions. -/
def chosenOriginalPositiveShellPoint
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (a b : ℝ)
    (ha : 0 < a) (hle : lo ≤ hi) (hab : a ≤ b)
    (hC : originalCoordinateTube lo hi b ⊆ C.chart.source) : P := by
  let z : N4 := bulkCoord₄.symm ![lo 0,lo 1,a,0]
  have hz : z ∈ originalPositiveClosedPolarBox lo hi a b := by
    refine ⟨_,?_,rfl⟩
    apply (polar_box_mem_iff lo hi a b _).2
    refine ⟨?_,?_,?_⟩
    · change (![lo 0, lo 1] : Z2) ∈ Icc lo hi
      have hL : (![lo 0,lo 1] : Z2) = lo := by funext i; fin_cases i <;> rfl
      rw [hL]
      exact ⟨le_rfl,hle⟩
    · exact ⟨le_rfl,hab⟩
    · exact ⟨neg_nonpos.mpr Real.pi_pos.le,Real.pi_pos.le⟩
  have hIn := actual_positive_closed_polar_box_maps_shell lo hi a b ha hz
  exact ⟨C.chart (polarEmbedding z),(same_chart_normal_radius_positive C (hC hIn.1)).mpr
    (ha.trans_le hIn.2)⟩

end ExactPositivePolarBranch

section ProductMeasureRead
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
  (angularRectangle)

def nativePolarRadiusFirstSplit : N4 ≃ᵐ ℝ × Z3 :=
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 2)

def nativePolarRadiusFirstPack (rho : ℝ) (z : Z3) : N4 :=
  bulkCoord₄.symm ((2 : Fin 4).insertNth rho z)

private theorem actual_radius_first_split_preserves_original_product :
    MeasurePreserving nativePolarRadiusFirstSplit (volume : Measure N4) (volume : Measure (ℝ × Z3)) :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (2 : Fin 4)).comp
    (PiLp.volume_preserving_ofLp (Fin 4))

private theorem actual_radius_first_split_of_native_closed_box
    (lo hi : Z2) (a b : ℝ) :
    nativePolarRadiusFirstSplit ⁻¹' (Icc a b ×ˢ angularRectangle lo hi) =
      originalPositiveClosedPolarBox lo hi a b := by
  ext x
  rw [actual_closed_polar_box_coordinate_iff]
  change x 2 ∈ Icc a b ∧ (fun i : Fin 3 => x ((2 : Fin 4).succAbove i)) ∈ angularRectangle lo hi ↔ _
  have hA : (fun i : Fin 3 => x ((2 : Fin 4).succAbove i)) ∈ angularRectangle lo hi ↔
      (![x 0,x 1] : Z2) ∈ Icc lo hi ∧ x 3 ∈ Icc (-Real.pi) Real.pi := by
    change (fun i : Fin 3 => x ((2 : Fin 4).succAbove i)) ∈
      Icc ![lo 0,lo 1,-Real.pi] ![hi 0,hi 1,Real.pi] ↔ _
    simp only [mem_Icc,Pi.le_def,Fin.forall_fin_succ]
    simp
    tauto
  rw [hA]
  tauto

theorem actual_original_closed_polar_integral_splits_at_radial_coordinate
    (lo hi : Z2) (a b : ℝ) (f : N4 → ℝ)
    (hf : IntegrableOn f (originalPositiveClosedPolarBox lo hi a b)) :
    Integrable (fun x : ℝ × Z3 => f (nativePolarRadiusFirstPack x.1 x.2))
      (((volume : Measure ℝ).restrict (Icc a b)).prod
        ((volume : Measure Z3).restrict (angularRectangle lo hi))) ∧
    (∫ x in originalPositiveClosedPolarBox lo hi a b, f x) =
      ∫ r in Icc a b, ∫ z in angularRectangle lo hi, f (nativePolarRadiusFirstPack r z) := by
  let e := nativePolarRadiusFirstSplit
  let R := Icc a b
  let A := angularRectangle lo hi
  let φ : ℝ × Z3 → ℝ := fun x => f (e.symm x)
  have hA : MeasurableSet A := measurableSet_Icc
  have hR : MeasurableSet R := measurableSet_Icc
  have hMap := actual_radius_first_split_preserves_original_product.restrict_preimage (hR.prod hA)
  have hE : φ ∘ e = f := funext (fun x => congrArg f (e.symm_apply_apply x))
  rw [show nativePolarRadiusFirstSplit ⁻¹' (R ×ˢ A) = originalPositiveClosedPolarBox lo hi a b
    from actual_radius_first_split_of_native_closed_box lo hi a b] at hMap
  change MeasurePreserving e ((volume : Measure N4).restrict (originalPositiveClosedPolarBox lo hi a b))
    (((volume : Measure ℝ).prod (volume : Measure Z3)).restrict (R ×ˢ A)) at hMap
  rw [← Measure.prod_restrict] at hMap
  have hf' : Integrable φ (((volume : Measure ℝ).restrict R).prod ((volume : Measure Z3).restrict A)) :=
    (hMap.integrable_comp_emb e.measurableEmbedding).mp (hE.symm ▸ hf)
  have hRead : ∀ x : ℝ × Z3, φ x = f (nativePolarRadiusFirstPack x.1 x.2) := fun _ => rfl
  refine ⟨hf',?_⟩
  have h := hMap.integral_comp e.measurableEmbedding φ
  change (∫ x in originalPositiveClosedPolarBox lo hi a b, (φ ∘ e) x) =
      ∫ y, φ y ∂(((volume : Measure ℝ).restrict R).prod ((volume : Measure Z3).restrict A)) at h
  rw [hE] at h
  refine h.trans ?_
  rw [integral_prod φ hf']
  rfl

end ProductMeasureRead
section PhysicalPolarVolume
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
  (angularRectangle)
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G
local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

/-- The genuine polar Jacobian multiplies the original pulled metric
density, with no identification of native measure with unweighted volume. -/
def originalPositivePolarWeight (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P) (x : N4) : ℝ :=
  x 2 * actualAdaptedMetricDensity S.metricData.metric C p₀ (polarEmbedding x)

def originalPositivePolarValue (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P)
    (f : P → ℝ) (x : N4) : ℝ :=
  originalPositivePolarWeight S C p₀ x * f (nativeAdaptedPhysicalPoint C p₀ (polarEmbedding x))

theorem the_same_original_closed_positive_shell_has_actual_radial_angular_measure
    (hS : S.GeometryConditions) (C : ASDGeometry.AdaptedNormalChart G)
    (p₀ : P) (lo hi : Z2) (a b : ℝ) (ha : 0 < a)
    (hC : originalCoordinateTube lo hi b ⊆ C.chart.source)
    (f : P → ℝ) (hf : IntegrableOn f (actualAdaptedClosedShell C lo hi a b) S.measure) :
    let V := originalPositivePolarValue S C p₀ f
    let B := originalPositiveClosedPolarBox lo hi a b
    let D := originalPositivePolarAngularBranch lo hi a b
    (∀ x ∈ B, LinearMap.det (fderiv ℝ polarEmbedding x).toLinearMap = x 2 ∧ 0 < x 2) ∧
    (∀ x ∈ B, originalPositivePolarWeight S C p₀ x =
      |LinearMap.det (fderiv ℝ polarEmbedding x).toLinearMap| *
        actualAdaptedMetricDensity S.metricData.metric C p₀ (polarEmbedding x)) ∧
    MeasurableSet D ∧ D =ᵐ[(volume : Measure N4)] B ∧
    MeasurableSet (actualAdaptedClosedShell C lo hi a b) ∧ IntegrableOn V B ∧
    Integrable (fun x : ℝ × Z3 => V (nativePolarRadiusFirstPack x.1 x.2))
      (((volume : Measure ℝ).restrict (Icc a b)).prod
        ((volume : Measure Z3).restrict (angularRectangle lo hi))) ∧
    (∫ p in actualAdaptedClosedShell C lo hi a b, f p ∂S.measure) =
      (∫ x in B, V x) ∧
    (∫ p in actualAdaptedClosedShell C lo hi a b, f p ∂S.measure) =
      ∫ r in Icc a b, ∫ z in angularRectangle lo hi, V (nativePolarRadiusFirstPack r z) := by
  dsimp only
  let W := nativeAdaptedCoordinateClosedShell lo hi a b
  let F := nativeAdaptedPhysicalPoint C p₀
  let H := originalPositiveClosedPolarBox lo hi a b
  let D := originalPositivePolarAngularBranch lo hi a b
  let V := originalPositivePolarValue S C p₀ f
  let g : N4 → ℝ := fun x => actualAdaptedMetricDensity S.metricData.metric C p₀ x * f (F x)
  have hImage : F '' W = actualAdaptedClosedShell C lo hi a b :=
    actual_closed_shell_image_is_its_original_physical_restriction C p₀ lo hi a b ha hC
  have hW := native_adapted_closed_coordinate_shell_compact lo hi a b
  have hWU := actual_adapted_coordinate_closed_shell_is_positive C lo hi a b ha hC
  obtain ⟨hMeas,hG,hI⟩ := the_same_native_adapted_volume_transports_its_positive_measurable_subregions
    S hS C p₀ W W hW hW.measurableSet subset_rfl hWU f (hImage.symm ▸ hf)
  have hDm : MeasurableSet D := actual_positive_polar_branch_is_measurable lo hi a b
  have hDA : D =ᵐ[(volume : Measure N4)] H := actual_positive_polar_branch_is_ae_closed_box lo hi a b
  obtain ⟨hInj,hPolarW⟩ := original_positive_polar_branch_maps_one_to_one_onto_closed_native_shell lo hi a b ha
  have hDer (x : N4) (_hx : x ∈ D) :
      HasFDerivWithinAt polarEmbedding (fderiv ℝ polarEmbedding x) D x :=
    (polar_map_contDiff.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have hPositive (x : N4) (hx : x ∈ H) : 0 < x 2 :=
    ha.trans_le ((actual_closed_polar_box_coordinate_iff lo hi a b x).1 hx).2.1.1
  have hWeight (x : N4) (hx : x ∈ H) :
      originalPositivePolarWeight S C p₀ x =
        |LinearMap.det (fderiv ℝ polarEmbedding x).toLinearMap| *
          actualAdaptedMetricDensity S.metricData.metric C p₀ (polarEmbedding x) := by
    rw [originalPositivePolarWeight,polar_ordered_det,abs_of_pos (hPositive x hx)]
  have hVa : (fun x => |LinearMap.det (fderiv ℝ polarEmbedding x).toLinearMap| •
      g (polarEmbedding x)) =ᵐ[(volume : Measure N4).restrict D] V := by
    filter_upwards [ae_restrict_mem hDm] with x hx
    rw [show V x = originalPositivePolarWeight S C p₀ x * f (F (polarEmbedding x)) from rfl,
      hWeight x hx.1]
    simp [g,smul_eq_mul,mul_assoc]
  have hwInt := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume : Measure N4) hDm hDer hInj g).mp (hPolarW.symm ▸ hG)
  have hV := (integrableOn_congr_set_ae hDA).mp (hwInt.congr hVa)
  have hFinal : (∫ p in actualAdaptedClosedShell C lo hi a b, f p ∂S.measure) =
      ∫ x in H, V x := by
    have hWImage : polarEmbedding '' D = W := hPolarW
    have hf' : (∫ p in actualAdaptedClosedShell C lo hi a b, f p ∂S.measure) = ∫ x in W, g x :=
      hImage ▸ hI
    have hJ := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure N4) hDm hDer hInj g
    exact hf'.trans ((hWImage ▸ hJ).trans ((integral_congr_ae hVa).trans (setIntegral_congr_set hDA)))
  obtain ⟨hVI,hVF⟩ := actual_original_closed_polar_integral_splits_at_radial_coordinate lo hi a b V hV
  exact ⟨fun x hx => ⟨polar_ordered_det x,hPositive x hx⟩,hWeight,hDm,hDA,hImage ▸ hMeas,hV,hVI,hFinal,hFinal.trans hVF⟩

end PhysicalPolarVolume

section ActualUnsignedExpectedContract
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
  (angularRectangle)

def ExpectedUnsignedB2821ActualNativePositiveShellMeasure : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel P
    ∀ (C : ASDGeometry.AdaptedNormalChart G)
    (p₀ : P) (lo hi : Z2) (a b : ℝ), 0 < a →
    (originalCoordinateTube lo hi b ⊆ C.chart.source) →
    ∀ (f : P → ℝ), IntegrableOn f (actualAdaptedClosedShell C lo hi a b) S.measure →
    let V := originalPositivePolarValue S C p₀ f
    let B := originalPositiveClosedPolarBox lo hi a b
    let D := originalPositivePolarAngularBranch lo hi a b
    (∀ x ∈ B, LinearMap.det (fderiv ℝ polarEmbedding x).toLinearMap = x 2 ∧ 0 < x 2) ∧
    (∀ x ∈ B, originalPositivePolarWeight S C p₀ x =
      |LinearMap.det (fderiv ℝ polarEmbedding x).toLinearMap| *
        actualAdaptedMetricDensity S.metricData.metric C p₀ (polarEmbedding x)) ∧
    MeasurableSet D ∧ D =ᵐ[(volume : Measure N4)] B ∧
    MeasurableSet (actualAdaptedClosedShell C lo hi a b) ∧ IntegrableOn V B ∧
    Integrable (fun x : ℝ × Z3 => V (nativePolarRadiusFirstPack x.1 x.2))
      (((volume : Measure ℝ).restrict (Icc a b)).prod
        ((volume : Measure Z3).restrict (angularRectangle lo hi))) ∧
    (∫ p in actualAdaptedClosedShell C lo hi a b, f p ∂S.measure) =
      (∫ x in B, V x) ∧
    (∫ p in actualAdaptedClosedShell C lo hi a b, f p ∂S.measure) =
      ∫ r in Icc a b, ∫ z in angularRectangle lo hi, V (nativePolarRadiusFirstPack r z)

end ActualUnsignedExpectedContract
section PhysicalSignedEdge
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
  (angularRectangle)
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
  (originalRelativeNativeChartTangent originalGlobalNativeRelativeThreeForm)
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G
local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

/-- The genuinely signed test value after the original metric density,
before the separate polar Jacobian. -/
private theorem same_adapted_metric_restrict_reads_the_native_signed_top_form
    (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P) (x : N4)
    (hx : x ∈ nativePositiveAdaptedDomain C)
    (T : N4 [⋀^Fin 4]→L[ℝ] ℝ) :
    actualAdaptedMetricDensity S.metricData.metric C p₀ x *
      (T (ASDGeometry.tangentFrame G (nativeAdaptedPhysicalPoint C p₀ x)) /
        ASDGeometry.volumeCoefficient G S.metricData.metric (nativeAdaptedPhysicalPoint C p₀ x)) =
      nativeOrientationSign (originalAdaptedOrientationCoefficient C x) *
        T (fun i => mfderiv I4 I4 (nativeAdaptedPhysicalPoint C p₀) x (basis4 i)) := by
  let p := nativeAdaptedPhysicalPoint C p₀ x
  let q := actualAdaptedExtRechart C p₀ p
  let z := q x
  let Q := fderiv ℝ q x
  let L := originalRelativeNativeChartTangent p z
  let F := nativeAdaptedPhysicalPoint C p₀
  let J := LinearMap.det Q.toLinearMap
  let M := AdjointCoordinateDensity.density G S.metricData.metric p z
  let E := genuineExtOrientationCoefficient p z
  let e := extChartAt I4 p
  have hv : x ∈ actualAdaptedExtOverlap C p₀ p := ⟨hx,mem_extChartAt_source p⟩
  have hz : z ∈ e.target := e.map_source hv.2
  have hPt : originalInverseChart p z = p := actual_adapted_ext_rechart_inverse C p₀ p x hv
  have hDensity := original_adapted_density_has_actual_local_metric_jacobian S.metricData.metric C p₀ p x hv
  have hOrient := original_adapted_orientation_reads_actual_local_det C p₀ p x hv
  have hNZ := genuineExtOrientationCoefficient_nonzero_in_actual_chart p z hz
  have hSign :
      nativeOrientationSign E * |J| = nativeOrientationSign (originalAdaptedOrientationCoefficient C x) * J := by
    rw [hOrient]
    change nativeOrientationSign E * |J| = nativeOrientationSign (E * J) * J
    have hh := native_sign_abs_jacobian hNZ J
    rcases le_or_gt 0 J with hJ | hJ
    · rw [abs_of_nonneg hJ] at hh ⊢
      exact hh.symm
    · rw [abs_of_neg hJ,mul_neg] at hh ⊢
      linarith only [hh]
  have hR := actual_intrinsic_top_read_after_native_measure S p z hz T
  rw [hPt] at hR
  have hD := actual_native_adapted_ext_differential C p₀ p x hv
  have hAlt : T (fun i => mfderiv I4 I4 F x (basis4 i)) =
      T (chartFrame p z) * J := by
    have hD' : (mfderiv I4 I4 F x : N4 →L[ℝ] N4) = L.comp Q := hD
    have hVec (i : Fin 4) :
        (mfderiv I4 I4 F x : N4 →L[ℝ] N4) (basis4 i) = L (Q (rbasis i)) := by
      rw [hD']
      change L (Q (basis4 i)) = L (Q (rbasis i))
      exact congrArg (fun v : N4 => L (Q v)) (EuclideanSpace.basisFun_apply (Fin 4) ℝ i)
    calc
      _ = T (fun i => L (Q (rbasis i))) :=
        congrArg (fun k : Fin 4 → N4 => T k) (funext hVec)
      _ = T (chartFrame p z) * J := by
        have hFrame : (fun i => L (rbasis i)) = chartFrame p z := by
          funext i
          have hE : basis4 i = rbasis i := EuclideanSpace.basisFun_apply (Fin 4) ℝ i
          exact (congrArg (fun v : N4 => L v) hE).symm.trans
            (chartFrame_matches_real_derivative_column p z i).symm
        have h := actual_ordered_rank4_alternating_det (T.compContinuousLinearMap L) Q
        change T (fun i => L (Q (rbasis i))) =
          T (fun i => L (rbasis i)) * J at h
        rwa [hFrame] at h
  let j := T (ASDGeometry.tangentFrame G p) / ASDGeometry.volumeCoefficient G S.metricData.metric p
  change actualAdaptedMetricDensity S.metricData.metric C p₀ x * j =
    nativeOrientationSign (originalAdaptedOrientationCoefficient C x) *
      T (fun i => mfderiv I4 I4 F x (basis4 i))
  rw [hDensity,hAlt]
  change (|J| * M) * j =
    nativeOrientationSign (originalAdaptedOrientationCoefficient C x) * (T (chartFrame p z) * J)
  calc
    _ = |J| * (M * j) := by ring
    _ = |J| * (nativeOrientationSign E * T (chartFrame p z)) :=
      congrArg (fun y : ℝ => |J| * y) hR
    _ = (nativeOrientationSign E * |J|) * T (chartFrame p z) := by ring
    _ = _ := by rw [hSign]; ring

/-- The actual physical unit sign of the oriented adapted chart.
It is constant over the original connected coordinate tube, not stipulated. -/
def originalPositiveAdaptedShellSign (C : ASDGeometry.AdaptedNormalChart G) (lo : Z2) : ℝ :=
  nativeOrientationSign (originalAdaptedOrientationCoefficient C (adaptedAnchorOnAxis lo))

private theorem original_adapted_orientation_sign_is_constant_on_its_tube
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (b : ℝ) (hle : lo ≤ hi) (hb : 0 ≤ b)
    (hC : originalCoordinateTube lo hi b ⊆ C.chart.source) (x : N4)
    (hx : x ∈ originalCoordinateTube lo hi b) :
    nativeOrientationSign (originalAdaptedOrientationCoefficient C x) =
      originalPositiveAdaptedShellSign S C lo :=
  same_connected_nonzero_real_sign (originalAdaptedOrientationCoefficient C)
    ((original_coordinate_tube_convex lo hi b).isPreconnected)
    ((actual_adapted_orientation_coeff_is_continuous C).mono hC)
    (fun y hy => actual_adapted_orientation_coeff_ne_zero C y (hC hy))
    (adaptedAnchorOnAxis lo) (anchor_original_tube_and_normal_slots lo hi b hle hb).1 x hx

/-- Orientation of the actual original native ordered polar frame:
slot order (u₀,u₁,ρ,θ), using the true tangent lift and physical orientation. -/
def originalPositivePolarOrderedOrientation
    (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P) (z : N4) : ℝ :=
  let y := polarEmbedding z
  let p := nativeAdaptedPhysicalPoint C p₀ y
  let L := mfderiv I4 I4 (nativeAdaptedPhysicalPoint C p₀) y
  ASDGeometry.orientationForm G p (fun i => L (fderiv ℝ polarEmbedding z (basis4 i)))

theorem same_original_polar_orientation_reads_radius_and_ambient_sign
    (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P) (lo hi : Z2) (a b : ℝ)
    (ha : 0 < a) (hlo : lo ≤ hi) (hab : a ≤ b)
    (hC : originalCoordinateTube lo hi b ⊆ C.chart.source) (z : N4)
    (hz : z ∈ originalPositiveClosedPolarBox lo hi a b) :
    originalPositivePolarOrderedOrientation S C p₀ z =
      z 2 * originalAdaptedOrientationCoefficient C (polarEmbedding z) ∧
    nativeOrientationSign (originalPositivePolarOrderedOrientation S C p₀ z) =
      nativeOrientationSign (originalAdaptedOrientationCoefficient C (adaptedAnchorOnAxis lo)) ∧
    LinearMap.det (fderiv ℝ polarEmbedding z).toLinearMap = z 2 ∧ 0 < z 2 := by
  letI := (S.completion).ambientCharts
  letI := (S.completion).ambientManifold
  let y := polarEmbedding z
  let p := nativeAdaptedPhysicalPoint C p₀ y
  let L := mfderiv I4 I4 (nativeAdaptedPhysicalPoint C p₀) y
  let D := fderiv ℝ polarEmbedding z
  let W := originalAdaptedOrientationCoefficient C y
  let T := ASDGeometry.orientationForm G p
  have hY := actual_positive_closed_polar_box_maps_shell lo hi a b ha hz
  have hy := actual_adapted_coordinate_closed_shell_is_positive C lo hi a b ha hC hY
  have hr : 0 < z 2 := ha.trans_le ((actual_closed_polar_box_coordinate_iff lo hi a b z).1 hz).2.1.1
  have hj : LinearMap.det D.toLinearMap = z 2 := polar_ordered_det z
  have hCω : T (fun i => L (basis4 i)) = W := by
    change ASDGeometry.orientationForm G p (fun i => L (basis4 i)) =
      originalAdaptedOrientationCoefficient C y
    have hp := native_adapted_physical_point_original_value C p₀ y hy
    have hL : (L : N4 →L[ℝ] N4) = (mfderiv I4 (𝓡 4) C.chart y : N4 →L[ℝ] N4) :=
      original_native_adapted_chart_differential_reads_true_ambient C p₀ y hy
    unfold ASDGeometry.orientationForm originalAdaptedOrientationCoefficient
    rw [original_complement_inclusion_derivative_is_identity G p]
    change (S.completion).ambientOrientation.topForm p.val (fun i => (ContinuousLinearMap.id ℝ N4) (L (basis4 i))) =
      (S.completion).ambientOrientation.topForm (C.chart y) (fun i => mfderiv I4 (𝓡 4) C.chart y (rbasis i))
    rw [← hp]
    congr 1
    funext i
    change (L : N4 →L[ℝ] N4) (basis4 i) = mfderiv I4 (𝓡 4) C.chart y (rbasis i)
    have hE : basis4 i = rbasis i := EuclideanSpace.basisFun_apply (Fin 4) ℝ i
    exact (congrArg (fun v : N4 => L v) hE).trans
      (congrArg (fun L : N4 →L[ℝ] N4 => L (rbasis i)) hL)
  have hcol : T (fun i => L (D (basis4 i))) = T (fun i => L (basis4 i)) * z 2 := by
    have h := actual_ordered_rank4_alternating_det (T.compContinuousLinearMap L) D
    have hB (i : Fin 4) : basis4 i = rbasis i := EuclideanSpace.basisFun_apply (Fin 4) ℝ i
    simp_rw [hB]
    exact h.trans (by rw [hj]; rfl)
  have hWritten : originalPositivePolarOrderedOrientation S C p₀ z = z 2 * W := by
    change T (fun i => L (D (basis4 i))) = _
    rw [hcol,hCω,mul_comm]
  have hConst := original_adapted_orientation_sign_is_constant_on_its_tube S C lo hi b hlo
    (ha.le.trans hab) hC y hY.1
  refine ⟨hWritten,?_,hj,hr⟩
  change nativeOrientationSign (originalPositivePolarOrderedOrientation S C p₀ z) =
    originalPositiveAdaptedShellSign S C lo
  rw [hWritten,← hConst]
  change nativeOrientationSign (z 2 * W) = nativeOrientationSign W
  by_cases hw : 0 < W
  · simp [nativeOrientationSign,hw,mul_pos hr hw]
  · have hQ : ¬ 0 < z 2 * W := not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt hw))
    simp [nativeOrientationSign,hw,hQ]

/-- The genuine angular current in the original native tangent frame. The
three slots are exactly the two tangential axes and the physical positive
angular derivative; the radius never replaces angular length. -/
def originalPositiveNativeAngularCurrent (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P) (ψ : P → ℝ) (z : N4) : ℝ :=
  let y := polarEmbedding z
  let p := nativeAdaptedPhysicalPoint C p₀ y
  let L := mfderiv I4 I4 (nativeAdaptedPhysicalPoint C p₀) y
  ψ p * originalGlobalNativeRelativeThreeForm S.bundle A B p
    (fun i : Fin 3 => L (fderiv ℝ polarEmbedding z (basis4 ((2 : Fin 4).succAbove i))))

private theorem positive_native_polar_read_matches_B2817
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P) (ψ : P → ℝ) (z : N4)
    (hz : 0 < z 2) (hZ : polarEmbedding z ∈ C.chart.source) :
    let y := polarEmbedding z
    let p := nativeAdaptedPhysicalPoint C p₀ y
    let L := mfderiv I4 I4 (nativeAdaptedPhysicalPoint C p₀) y
    (actualAdaptedRadius C p = z 2) ∧
    ψ p * nativeDifferentialWedgedWithRelative S A B (actualAdaptedRadius C) p
      (fun i => L (fderiv ℝ polarEmbedding z (basis4 i))) =
      originalPositiveNativeAngularCurrent S A B C p₀ ψ z := by
  dsimp only
  let y := polarEmbedding z
  let p := nativeAdaptedPhysicalPoint C p₀ y
  let q := originalAdaptedPolarPoint S C z hZ hz
  letI := (S.completion).ambientCharts
  letI := (S.completion).ambientManifold
  have hy : y ∈ nativePositiveAdaptedDomain C := ⟨hZ,by
    change 0 < ‖ASDGeometry.normalProjection (polarEmbedding z)‖
    rw [polar_normal_radius z hz.le]
    exact hz⟩
  have hpq : p = q := Subtype.ext (native_adapted_physical_point_original_value C p₀ y hy)
  let L := mfderiv I4 I4 (nativeAdaptedPhysicalPoint C p₀) y
  let D := originalAdaptedPolarTangent S C z hZ hz
  have hD (v : N4) : (L (fderiv ℝ polarEmbedding z v) : N4) = D v := by
    change _ = ASDGeometry.normalChartVector G C y hZ _ (fderiv ℝ polarEmbedding z v)
    unfold ASDGeometry.normalChartVector
    rw [original_complement_inclusion_inverse_is_identity G]
    change (L : N4 →L[ℝ] N4) (fderiv ℝ polarEmbedding z v) =
      (mfderiv I4 (𝓡 4) C.chart y : N4 →L[ℝ] N4) (fderiv ℝ polarEmbedding z v)
    rw [show (L : N4 →L[ℝ] N4) = _ from
      original_native_adapted_chart_differential_reads_true_ambient C p₀ y hy]
    rfl
  have ho := the_same_native_radial_jet_reads_the_actual_positive_angular_face S A B C z hZ hz
  refine ⟨(congrArg (actualAdaptedRadius C) hpq).trans ho.1,?_⟩
  let B1 : Fin 4 → N4 := fun i => L (fderiv ℝ polarEmbedding z (basis4 i))
  let B2 : Fin 4 → N4 := fun i => D (basis4 i)
  have hB : B1 = B2 := funext (fun i => hD (basis4 i))
  change ψ p * (nativeDifferentialWedgedWithRelative S A B (actualAdaptedRadius C) p :
        N4 [⋀^Fin 4]→L[ℝ] ℝ) B1 =
    ψ p * (originalGlobalNativeRelativeThreeForm S.bundle A B p : N4 [⋀^Fin 3]→L[ℝ] ℝ)
      (fun i => B1 ((2 : Fin 4).succAbove i))
  have hQ :
      (nativeDifferentialWedgedWithRelative S A B (actualAdaptedRadius C) q :
        N4 [⋀^Fin 4]→L[ℝ] ℝ) B2 =
      (originalGlobalNativeRelativeThreeForm S.bundle A B q : N4 [⋀^Fin 3]→L[ℝ] ℝ)
        (fun i => B2 ((2 : Fin 4).succAbove i)) := ho.2.2
  rw [hB,hpq,hQ]

private theorem positive_native_signed_polar_value_is_radial_derivative_times_angular_current
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P) (lo hi : Z2)
    (a b : ℝ) (ha : 0 < a) (hle : lo ≤ hi) (hab : a ≤ b)
    (hC : originalCoordinateTube lo hi b ⊆ C.chart.source)
    (ψ : P → ℝ) (z : N4) (hz : z ∈ originalPositiveClosedPolarBox lo hi a b) :
    originalPositivePolarValue S C p₀ (originalAdaptedRadialEdgeDensity S A B C ψ a b) z =
      originalPositiveAdaptedShellSign S C lo *
        (deriv (actualRadialRamp a b) (z 2) * originalPositiveNativeAngularCurrent S A B C p₀ ψ z) := by
  let y := polarEmbedding z
  let p := nativeAdaptedPhysicalPoint C p₀ y
  let L := mfderiv I4 I4 (nativeAdaptedPhysicalPoint C p₀) y
  let D := fderiv ℝ polarEmbedding z
  let T := nativeDifferentialWedgedWithRelative S A B (actualAdaptedRadius C) p
  let m := ASDGeometry.volumeCoefficient G S.metricData.metric p
  let ρ := actualAdaptedMetricDensity S.metricData.metric C p₀ y
  have hy := actual_positive_closed_polar_box_maps_shell lo hi a b ha hz
  have hY := actual_adapted_coordinate_closed_shell_is_positive C lo hi a b ha hC hy
  have hRad : 0 < z 2 := ha.trans_le ((actual_closed_polar_box_coordinate_iff lo hi a b z).1 hz).2.1.1
  have hSigned := same_adapted_metric_restrict_reads_the_native_signed_top_form S C p₀ y hY T
  have hConst := original_adapted_orientation_sign_is_constant_on_its_tube S C lo hi b hle
    (ha.le.trans hab) hC y hy.1
  have hDet : LinearMap.det D.toLinearMap = z 2 := polar_ordered_det z
  have hP := positive_native_polar_read_matches_B2817 S A B C p₀ ψ z hRad hY.1
  have hAlt : T (fun i => L (D (basis4 i))) = T (fun i => L (basis4 i)) * z 2 := by
    have h := actual_ordered_rank4_alternating_det (T.compContinuousLinearMap L) D
    have hB (i : Fin 4) : basis4 i = rbasis i := EuclideanSpace.basisFun_apply (Fin 4) ℝ i
    simp_rw [hB]
    exact h.trans (by rw [hDet]; rfl)
  rw [hConst] at hSigned
  change ρ * (T (ASDGeometry.tangentFrame G p) / m) =
    originalPositiveAdaptedShellSign S C lo * T (fun i => L (basis4 i)) at hSigned
  change z 2 * ρ * ((ψ p * deriv (actualRadialRamp a b) (actualAdaptedRadius C p)) *
    (T (ASDGeometry.tangentFrame G p) / m)) = _
  rw [hP.1]
  calc
    _ = (ρ * (T (ASDGeometry.tangentFrame G p) / m)) * z 2 *
      (ψ p * deriv (actualRadialRamp a b) (z 2)) := by ring
    _ = originalPositiveAdaptedShellSign S C lo *
      (deriv (actualRadialRamp a b) (z 2) * (ψ p * T (fun i => L (D (basis4 i))))) := by
      rw [hSigned,hAlt]; ring
    _ = _ := by rw [hP.2]

end PhysicalSignedEdge
section ActualRadialCoarea
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
  (angularRectangle)
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G
local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

def originalPositiveNativeRadialBoundaryMean
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P) (lo hi : Z2) (ψ : P → ℝ)
    (a b r : ℝ) : ℝ :=
  deriv (actualRadialRamp a b) r *
    ∫ z in angularRectangle lo hi,
      originalPositiveNativeAngularCurrent S A B C p₀ ψ (nativePolarRadiusFirstPack r z)

private theorem positive_native_polar_pack_mem_actual_closed_box
    (lo hi : Z2) (a b : ℝ) (p : ℝ × Z3)
    (hp : p ∈ Icc a b ×ˢ angularRectangle lo hi) :
    nativePolarRadiusFirstPack p.1 p.2 ∈ originalPositiveClosedPolarBox lo hi a b := by
  rw [← actual_radius_first_split_of_native_closed_box]
  have he : nativePolarRadiusFirstPack p.1 p.2 = nativePolarRadiusFirstSplit.symm p := rfl
  rw [he]
  change nativePolarRadiusFirstSplit (nativePolarRadiusFirstSplit.symm p) ∈
    Icc a b ×ˢ angularRectangle lo hi
  rwa [MeasurableEquiv.apply_symm_apply]

/-- On the same physical positive test shell, express the original signed
edge density as the integral of the true angular boundary current averaged
by the derivative of the original real radial ramp. -/
theorem native_shell_radial_edge_integral_is_its_same_signed_angular_coarea
    (hS : S.GeometryConditions) (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P) (lo hi : Z2) (a b : ℝ)
    (ha : 0 < a) (hle : lo ≤ hi) (hab : a ≤ b)
    (hC : originalCoordinateTube lo hi b ⊆ C.chart.source)
    (ψ : P → ℝ)
    (hf : IntegrableOn (originalAdaptedRadialEdgeDensity S A B C ψ a b)
      (actualAdaptedClosedShell C lo hi a b) S.measure) :
    let ε := originalPositiveAdaptedShellSign S C lo
    let Amean := originalPositiveNativeRadialBoundaryMean S A B C p₀ lo hi ψ a b
    IntegrableOn Amean (Icc a b) ∧
      (∫ p in actualAdaptedClosedShell C lo hi a b,
        originalAdaptedRadialEdgeDensity S A B C ψ a b p ∂S.measure) =
        ε * (∫ r in Icc a b, Amean r) := by
  dsimp only
  let F := originalAdaptedRadialEdgeDensity S A B C ψ a b
  let V := originalPositivePolarValue S C p₀ F
  let ε := originalPositiveAdaptedShellSign S C lo
  let R := Icc a b
  let I := angularRectangle lo hi
  let Vp : ℝ × Z3 → ℝ := fun x => V (nativePolarRadiusFirstPack x.1 x.2)
  let W : ℝ × Z3 → ℝ := fun x =>
    deriv (actualRadialRamp a b) x.1 *
      originalPositiveNativeAngularCurrent S A B C p₀ ψ (nativePolarRadiusFirstPack x.1 x.2)
  let νR := (volume : Measure ℝ).restrict R
  let νI := (volume : Measure Z3).restrict I
  have hV := the_same_original_closed_positive_shell_has_actual_radial_angular_measure
    S hS C p₀ lo hi a b ha hC F hf
  obtain ⟨_,_,_,_,_,_,hVI,_,hVF⟩ := hV
  have hPack (x : ℝ × Z3) (hx : x ∈ R ×ˢ I) :
      Vp x = ε * W x := by
    exact positive_native_signed_polar_value_is_radial_derivative_times_angular_current
      S A B C p₀ lo hi a b ha hle hab hC ψ (nativePolarRadiusFirstPack x.1 x.2)
      (positive_native_polar_pack_mem_actual_closed_box lo hi a b x hx)
  have hP : ∀ᵐ x ∂(νR.prod νI), x ∈ R ×ˢ I := by
    change ∀ᵐ x ∂(((volume : Measure ℝ).restrict R).prod ((volume : Measure Z3).restrict I)),
      x ∈ R ×ˢ I
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod (measurableSet_Icc : MeasurableSet I))
  have heq : Vp =ᵐ[νR.prod νI] fun x => ε * W x :=
    hP.mono (fun x hx => hPack x hx)
  have hε : ε * ε = 1 := native_sign_square _
  have hWI : Integrable W (νR.prod νI) := by
    apply (hVI.const_mul ε).congr
    filter_upwards [heq] with x hx
    change ε * Vp x = W x
    rw [hx,← mul_assoc,hε,one_mul]
  have hMean : (fun r => ∫ z, W (r,z) ∂νI) =
      originalPositiveNativeRadialBoundaryMean S A B C p₀ lo hi ψ a b := by
    funext r
    change (∫ z, deriv (actualRadialRamp a b) r *
      originalPositiveNativeAngularCurrent S A B C p₀ ψ (nativePolarRadiusFirstPack r z) ∂νI) = _
    rw [integral_const_mul]
    rfl
  refine ⟨hMean ▸ hWI.integral_prod_left,?_⟩
  calc
    (∫ p in actualAdaptedClosedShell C lo hi a b, F p ∂S.measure) =
        ∫ r, ∫ z, Vp (r,z) ∂νI ∂νR := hVF
    _ = ∫ x, Vp x ∂(νR.prod νI) := (integral_prod Vp hVI).symm
    _ = ∫ x, ε * W x ∂(νR.prod νI) := integral_congr_ae heq
    _ = ε * (∫ x, W x ∂(νR.prod νI)) := integral_const_mul _ _
    _ = ε * (∫ r, originalPositiveNativeRadialBoundaryMean S A B C p₀ lo hi ψ a b r ∂νR) := by
      rw [integral_prod W hWI]
      exact congrArg (fun F0 : ℝ → ℝ => ε * (∫ r, F0 r ∂νR)) hMean

end ActualRadialCoarea
def ExpectedWholeB2821ActualOriginalPositivePolarRadialCoarea : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions →
    ∀ (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
      (FA FB : ASDClosedGraph.TwoForm S.bundle),
      ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA →
      ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB →
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI : MeasurableSpace P := borel P
      ∀ (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (a b c e : ℝ)
      (hlo : lo ≤ hi) (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hce : c < e)
      (hC : originalCoordinateTube lo hi e ⊆ C.chart.source)
      (ψ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ →
      actualAdaptedTangentialSupport C lo hi ψ →
      let p₀ := chosenOriginalPositiveShellPoint C lo hi a e ha hlo
        (hab.le.trans (hbc.trans hce.le)) hC
      let ε := nativeOrientationSign (originalAdaptedOrientationCoefficient C (adaptedAnchorOnAxis lo))
      let L := actualAdaptedClosedShell C lo hi a e
      let φ := actualAdaptedRadialTest C a b c e ψ
      let κ := nativeSignedCurvatureDifference S A B
      let J := originalAdaptedRadialEdgeDensity S A B C ψ
      let Side := originalAdaptedLateralTestDensity S A B C ψ a b c e
      let Rad := originalPositiveNativeRadialBoundaryMean S A B C p₀ lo hi ψ
      (ε = 1 ∨ ε = -1) ∧
      (∀ z ∈ originalPositiveClosedPolarBox lo hi a e,
        originalPositivePolarOrderedOrientation S C p₀ z =
          z 2 * originalAdaptedOrientationCoefficient C (polarEmbedding z) ∧
        nativeOrientationSign (originalPositivePolarOrderedOrientation S C p₀ z) = ε ∧
        LinearMap.det (fderiv ℝ polarEmbedding z).toLinearMap = z 2 ∧ 0 < z 2) ∧
      IntegrableOn (Rad a b) (Icc a b) ∧ IntegrableOn (Rad c e) (Icc c e) ∧
      (∫ p in actualAdaptedClosedShell C lo hi a b, J a b p ∂S.measure) =
        ε * (∫ r in Icc a b, Rad a b r) ∧
      (∫ p in actualAdaptedClosedShell C lo hi c e, J c e p ∂S.measure) =
        ε * (∫ r in Icc c e, Rad c e r) ∧
      (∫ p, φ p * κ p ∂S.measure) + (∫ p in L, Side p ∂S.measure) =
        ε * ((∫ r in Icc c e, Rad c e r) - (∫ r in Icc a b, Rad a b r))
theorem the_same_original_native_relative_pair_has_its_actual_positive_angular_coarea :
    ExpectedWholeB2821ActualOriginalPositivePolarRadialCoarea.{u} := by
  intro K d ν omega S hS A B FA FB hFA hFB
  dsimp only
  intro C lo hi a b c e hlo ha hab hbc hce hC ψ hψ hTan
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  let p₀ := chosenOriginalPositiveShellPoint C lo hi a e ha hlo
    (hab.le.trans (hbc.trans hce.le)) hC
  have hC₁ : originalCoordinateTube lo hi b ⊆ C.chart.source :=
    (coordinate_tubes_mono lo hi (hbc.trans hce.le)).trans hC
  have hc : 0 < c := ha.trans_le (hab.le.trans hbc)
  have hBridge := the_same_original_native_curvature_pair_has_its_actual_adapted_radial_shell
    S hS A B FA FB hFA hFB C lo hi a b c e ha hab hbc hce hC ψ hψ hTan
  obtain ⟨_,_,_,_,_,_,hI,hO,_,_,hSum⟩ := hBridge
  have hInner := native_shell_radial_edge_integral_is_its_same_signed_angular_coarea
    S hS A B C p₀ lo hi a b ha hlo hab.le hC₁ ψ hI
  have hOuter := native_shell_radial_edge_integral_is_its_same_signed_angular_coarea
    S hS A B C p₀ lo hi c e hc hlo hce.le hC ψ hO
  have hSign := fun z hz => same_original_polar_orientation_reads_radius_and_ambient_sign
    S C p₀ lo hi a e ha hlo (hab.le.trans (hbc.trans hce.le)) hC z hz
  refine ⟨native_sign_either _,hSign,hInner.1,hOuter.1,hInner.2,hOuter.2,?_⟩
  rw [hInner.2,hOuter.2] at hSum
  change _ = originalPositiveAdaptedShellSign S C lo *
    ((∫ r in Icc c e, originalPositiveNativeRadialBoundaryMean S A B C p₀ lo hi ψ c e r) -
      (∫ r in Icc a b, originalPositiveNativeRadialBoundaryMean S A B C p₀ lo hi ψ a b r))
  exact hSum.trans (mul_sub _ _ _).symm
end KnotHolonomy.ProofExecution20261113.OriginalNativeAdaptedRadialShellHasItsActualPolarMeasureTransport
