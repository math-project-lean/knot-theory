import KnotHolonomy.ProofExecution20261113.OriginalNativePositiveAdaptedAnnulusHasItsSharpRelativeStokes

noncomputable section
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff ENNReal MeasureTheory Manifold BigOperators Matrix InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113.OriginalNativePositiveAdaptedAnnulusHasItsSharpRelativeStokes
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalNativeAdaptedRadialShellHasItsActualPolarMeasureTransport
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
  (Z2 Z3 Z4 tangentPart bulkCoord₄ angularRectangle)
open KnotHolonomy.ProofExecution20261113.OriginalPolarAdaptedShellHasItsActualNativeSignedStokes
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactsHaveTheirActualFiniteVolume
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativePuncturedAnnulusHasItsActualRelativeAxisTrace
universe u
local notation "N4" => Model 4
local notation "I4" => 𝓘(ℝ, N4)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "basis4" => (EuclideanSpace.basisFun (Fin 4) ℝ)
open private coordinate_tubes_mono coordinate_tube_compact tube_membership
  dyadic_positive dyadic_below dyadic_to_zero from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk

section SamePuncturedNativeTube

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
local notation "P" => ASDGeometry.Complement G

/-- Literally the same B2824 tangential window, with both 0 and R excluded. -/
def actualNativePuncturedPositiveTube (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2)
    (R : ℝ) : Set P :=
  actualOpenRadialAnnulusOnSameTangentialWindow C lo hi 0 R

theorem actual_open_native_annulus_membership_has_its_true_radius
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (a b : ℝ) (hab : a < b)
    (hC : originalCoordinateTube lo hi b ⊆ C.chart.source) (p : P) :
    p ∈ actualOpenRadialAnnulusOnSameTangentialWindow C lo hi a b ↔
      p ∈ actualAdaptedRegularChart C ∧
      tangentPart (bulkCoord₄ (C.chart.symm p.val)) ∈ Icc lo hi ∧
      a < actualAdaptedRadius C p ∧ actualAdaptedRadius C p < b := by
  rw [actual_sharp_open_annulus_keeps_exact_same_tangential_coordinates C lo hi a b hab hC,
    actual_closed_shell_reads_its_same_tangential_row_and_radius C lo hi a b hC]
  constructor
  · rintro ⟨⟨hp,hT,_⟩,hl,hu⟩
    exact ⟨hp,hT,hl,hu⟩
  · rintro ⟨hp,hT,hl,hu⟩
    exact ⟨⟨hp,hT,hl.le,hu.le⟩,hl,hu⟩

theorem actual_punctured_positive_tube_has_its_original_chart_and_radius
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (R : ℝ) (hR : 0 < R)
    (hC : originalCoordinateTube lo hi R ⊆ C.chart.source) (p : P) :
    p ∈ actualNativePuncturedPositiveTube C lo hi R ↔
      p ∈ actualAdaptedRegularChart C ∧
      tangentPart (bulkCoord₄ (C.chart.symm p.val)) ∈ Icc lo hi ∧
      0 < actualAdaptedRadius C p ∧ actualAdaptedRadius C p < R :=
  actual_open_native_annulus_membership_has_its_true_radius C lo hi 0 R hR hC p

theorem same_actual_punctured_tube_is_exhausted_by_true_positive_inner_radii
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (R : ℝ) (hR : 0 < R)
    (hC : originalCoordinateTube lo hi R ⊆ C.chart.source) :
    actualNativePuncturedPositiveTube C lo hi R =
      ⋃ n : ℕ, actualOpenRadialAnnulusOnSameTangentialWindow C lo hi
        (originalPhysicalDyadicRadius (R/2) n) R := by
  have hd : 0 < R/2 := div_pos hR (by norm_num)
  have hlt (n : ℕ) : originalPhysicalDyadicRadius (R/2) n < R :=
    (dyadic_below (R/2) hd.le n).trans_lt (by linarith)
  ext p
  rw [mem_iUnion,actual_punctured_positive_tube_has_its_original_chart_and_radius C lo hi R hR hC]
  constructor
  · rintro ⟨hReg,hTan,hPos,hUp⟩
    obtain ⟨n,hn⟩ := ((dyadic_to_zero (R/2)).eventually (gt_mem_nhds hPos)).exists
    exact ⟨n,(actual_open_native_annulus_membership_has_its_true_radius C lo hi _ R
      (hlt n) hC p).2 ⟨hReg,hTan,hn,hUp⟩⟩
  · rintro ⟨n,hn⟩
    obtain ⟨hReg,hTan,hn,hUp⟩ :=
      (actual_open_native_annulus_membership_has_its_true_radius C lo hi _ R (hlt n) hC p).1 hn
    exact ⟨hReg,hTan,(dyadic_positive (R/2) hd n).trans hn,hUp⟩

theorem actual_original_puncture_band_is_the_identical_tube_minus_its_low_radius_part
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (R s : ℝ) (hs : s ∈ Ioo 0 R)
    (hC : originalCoordinateTube lo hi R ⊆ C.chart.source) (p : P) :
    p ∈ actualOpenRadialAnnulusOnSameTangentialWindow C lo hi s R ↔
      p ∈ actualNativePuncturedPositiveTube C lo hi R ∧ s < actualAdaptedRadius C p := by
  rw [actual_open_native_annulus_membership_has_its_true_radius C lo hi s R hs.2 hC,
    actual_punctured_positive_tube_has_its_original_chart_and_radius C lo hi R (hs.1.trans hs.2) hC]
  constructor
  · rintro ⟨hReg,hTan,hLo,hHi⟩
    exact ⟨⟨hReg,hTan,hs.1.trans hLo,hHi⟩,hLo⟩
  · rintro ⟨⟨hReg,hTan,_,hHi⟩,hLo⟩
    exact ⟨hReg,hTan,hLo,hHi⟩

def actualLowNativeTubeTail
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (R s : ℝ) : Set P :=
  actualNativePuncturedPositiveTube C lo hi R \
    actualOpenRadialAnnulusOnSameTangentialWindow C lo hi s R

end SamePuncturedNativeTube

section SameRelativePairedOriginalMeasure

variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G
local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

theorem actual_original_punctured_tube_has_finite_same_native_volume
    (hS : S.GeometryConditions) (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (R : ℝ)
    (hR : 0 < R) (hC : originalCoordinateTube lo hi R ⊆ C.chart.source) (p₀ : P) :
    MeasurableSet (actualNativePuncturedPositiveTube C lo hi R) ∧
      S.measure (actualNativePuncturedPositiveTube C lo hi R) < ⊤ := by
  constructor
  · rw [same_actual_punctured_tube_is_exhausted_by_true_positive_inner_radii C lo hi R hR hC]
    apply MeasurableSet.iUnion
    intro n
    have hd : 0 < R/2 := div_pos hR (by norm_num)
    let s := originalPhysicalDyadicRadius (R/2) n
    have hs : 0 < s := dyadic_positive (R/2) hd n
    have hsR : s < R := (dyadic_below (R/2) hd.le n).trans_lt (by linarith)
    obtain ⟨_,_,_,hMeas,_,_⟩ :=
      original_native_closed_sharp_annulus_drops_only_its_actual_null_radius_levels
        S hS C p₀ lo hi s R hs hsR hC
    exact hMeas
  · let Q := originalCoordinateTube lo hi R
    let X := C.chart '' Q
    let ι : P → Completion.Ambient d := Subtype.val
    have hX : IsCompact X :=
      (coordinate_tube_compact lo hi R).image_of_continuousOn (C.chart.continuousOn.mono hC)
    have hM : S.measure (ι ⁻¹' X) < ⊤ :=
      (the_original_asd_completed_compacts_have_their_actual_finite_volume S hS).2 X hX
    have hSub : actualNativePuncturedPositiveTube C lo hi R ⊆ ι ⁻¹' X := by
      intro p hp
      change p ∈ actualOpenRadialAnnulusOnSameTangentialWindow C lo hi 0 R at hp
      have hClosed := ((actual_sharp_open_annulus_keeps_exact_same_tangential_coordinates
        C lo hi 0 R hR hC p).1 hp).1
      have ⟨hReg,hCoord,_⟩ := (actual_adapted_closed_shell_mem_iff C lo hi 0 R hC p).1 hClosed
      exact ⟨C.chart.symm p.val,hCoord,C.chart.right_inv hReg⟩
    exact (measure_mono hSub).trans_lt hM

/-- Actual original physical density (the retained lateral term is not set to zero). -/
def originalAxisTraceNativePhysicalIntegrand
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle) (ψ : P → ℝ) (p : P) : ℝ :=
  ψ p * nativeSignedCurvatureDifference S A B p + nativeRelativeDerivativeDensity S A B ψ p

/-- An explicit trace formula; existence/independence are proved below under actual L¹. -/
def originalNativePositiveTubeRelativeTrace
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle) (C : ASDGeometry.AdaptedNormalChart G)
    (p₀ : P) (lo hi : Z2) (R : ℝ) (ψ : P → ℝ) : ℝ :=
  let ε := nativeOrientationSign
    (originalAdaptedOrientationCoefficient C (adaptedAnchorOnAxis lo))
  originalSharpNativeAngularFlux S A B C p₀ lo hi ψ R -
    ε * (∫ p in actualNativePuncturedPositiveTube C lo hi R,
      originalAxisTraceNativePhysicalIntegrand S A B ψ p ∂S.measure)

private theorem actual_native_orientation_sign_abs (v : ℝ) :
    |nativeOrientationSign v| = 1 := by
  unfold nativeOrientationSign
  split <;> norm_num

theorem actual_positive_native_flux_increment_is_the_same_density_integral
    (hS : S.GeometryConditions) (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA FB : ASDClosedGraph.TwoForm S.bundle)
    (hFA : ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA)
    (hFB : ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB)
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (a b : ℝ) (hlo : lo ≤ hi)
    (ha : 0 < a) (hab : a < b) (hC : originalCoordinateTube lo hi b ⊆ C.chart.source)
    (ψ : P → ℝ) (hψ : ContMDiff I4 IR ∞ ψ) (hTan : actualAdaptedTangentialSupport C lo hi ψ) (p₀ : P) :
    let D := actualOpenRadialAnnulusOnSameTangentialWindow C lo hi a b
    let F := originalSharpNativeAngularFlux S A B C p₀ lo hi ψ
    let ε := nativeOrientationSign (originalAdaptedOrientationCoefficient C (adaptedAnchorOnAxis lo))
    let g := originalAxisTraceNativePhysicalIntegrand S A B ψ
    (∫ p in D, g p ∂S.measure) = ε * (F b-F a) ∧
    |F b-F a| ≤ ∫ p in D, |g p| ∂S.measure := by
  let D := actualOpenRadialAnnulusOnSameTangentialWindow C lo hi a b
  let H := actualAdaptedClosedShell C lo hi a b
  let F := originalSharpNativeAngularFlux S A B C p₀ lo hi ψ
  let ε := nativeOrientationSign (originalAdaptedOrientationCoefficient C (adaptedAnchorOnAxis lo))
  let g := originalAxisTraceNativePhysicalIntegrand S A B ψ
  obtain ⟨_,_,_,_,_,_,_,hF,hK,hJ,hSet,_⟩ :=
    the_same_original_positive_native_annulus_has_its_sharp_relative_stokes
      S hS A B FA FB hFA hFB C lo hi a b hlo ha hab hC ψ hψ hTan
  rw [← hF p₀ b ⟨hab.le,le_rfl⟩,← hF p₀ a ⟨le_rfl,hab.le⟩] at hSet
  have hDH : D ⊆ H := sdiff_subset
  have hK' := hK.mono_set hDH
  have hJ' := hJ.mono_set hDH
  have hEq : (∫ p in D, g p ∂S.measure) = ε * (F b-F a) := by
    change (∫ p in D, ψ p * nativeSignedCurvatureDifference S A B p +
        nativeRelativeDerivativeDensity S A B ψ p ∂S.measure) = ε * (F b-F a)
    exact (integral_add hK' hJ').trans hSet
  refine ⟨hEq,?_⟩
  have hs : |ε| = 1 := actual_native_orientation_sign_abs _
  have hd : |(∫ p in D, g p ∂S.measure)| = |F b-F a| := by rw [hEq,abs_mul,hs,one_mul]
  rw [← hd]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := S.measure.restrict D) g)

end SameRelativePairedOriginalMeasure

section NativeAbsoluteTail

variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G
local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

theorem actual_low_native_tube_tail_reads_the_true_closed_radius_bound
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (R s : ℝ) (hs : s ∈ Ioo 0 R)
    (hC : originalCoordinateTube lo hi R ⊆ C.chart.source) (p : P) :
    p ∈ actualLowNativeTubeTail C lo hi R s ↔
      p ∈ actualNativePuncturedPositiveTube C lo hi R ∧ actualAdaptedRadius C p ≤ s := by
  change (p ∈ actualNativePuncturedPositiveTube C lo hi R ∧
    p ∉ actualOpenRadialAnnulusOnSameTangentialWindow C lo hi s R) ↔ _
  rw [actual_original_puncture_band_is_the_identical_tube_minus_its_low_radius_part C lo hi R s hs hC]
  constructor
  · rintro ⟨hp,hN⟩
    exact ⟨hp,le_of_not_gt (fun h => hN ⟨hp,h⟩)⟩
  · rintro ⟨hp,hLE⟩
    exact ⟨hp,fun h => (not_lt_of_ge hLE) h.2⟩

private theorem actual_positive_axis_right_nhds_is_eventually_inside
    (R : ℝ) (hR : 0 < R) : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r ∈ Ioo 0 R := by
  have hp : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  have hq : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r < R :=
    nhdsWithin_le_nhds (gt_mem_nhds hR)
  exact hp.and hq

theorem actual_original_absolute_integrable_density_has_vanishing_native_small_radius_tails
    (hS : S.GeometryConditions) (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (R : ℝ)
    (hR : 0 < R) (hC : originalCoordinateTube lo hi R ⊆ C.chart.source) (p₀ : P)
    (g : P → ℝ) (hg : IntegrableOn g (actualNativePuncturedPositiveTube C lo hi R) S.measure) :
    Tendsto (fun s => ∫ p in actualLowNativeTubeTail C lo hi R s, g p ∂S.measure)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let T := actualNativePuncturedPositiveTube C lo hi R
  let μ := S.measure.restrict T
  let D := actualOpenRadialAnnulusOnSameTangentialWindow C lo hi
  let L := actualLowNativeTubeTail C lo hi R
  let f : ℝ → P → ℝ := fun s => (L s).indicator g
  have hT := (actual_original_punctured_tube_has_finite_same_native_volume S hS C lo hi R hR hC p₀).1
  have hD (s : ℝ) (hs : s ∈ Ioo 0 R) : MeasurableSet (D s R) := by
    obtain ⟨_,_,_,hm,_,_⟩ :=
      original_native_closed_sharp_annulus_drops_only_its_actual_null_radius_levels
        S hS C p₀ lo hi s R hs.1 hs.2 hC
    exact hm
  have hL (s : ℝ) (hs : s ∈ Ioo 0 R) : MeasurableSet (L s) := hT.diff (hD s hs)
  have hr := actual_positive_axis_right_nhds_is_eventually_inside R hR
  have hF : ∀ᶠ s in 𝓝[>] (0:ℝ), AEStronglyMeasurable (f s) μ :=
    hr.mono (fun s hs => hg.aestronglyMeasurable.indicator (hL s hs))
  have hB : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᵐ p ∂μ, ‖f s p‖ ≤ ‖g p‖ := by
    apply Eventually.of_forall
    intro s
    apply Eventually.of_forall
    intro p
    change ‖(L s).indicator g p‖ ≤ ‖g p‖
    by_cases hp : p ∈ L s
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp,norm_zero]
      exact norm_nonneg _
  have hPt : ∀ᵐ p ∂μ, Tendsto (fun s => f s p) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    filter_upwards [ae_restrict_mem hT] with p hp
    have hp0 := ((actual_punctured_positive_tube_has_its_original_chart_and_radius C lo hi R
      hR hC p).1 hp).2.2.1
    have hpEventually : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), s < actualAdaptedRadius C p :=
      nhdsWithin_le_nhds (gt_mem_nhds hp0)
    have he : (fun s => f s p) =ᶠ[𝓝[>] (0:ℝ)] fun _ => 0 := by
      filter_upwards [hr,hpEventually] with s hs hsp
      have hNot : p ∉ L s := fun h =>
        (not_lt_of_ge ((actual_low_native_tube_tail_reads_the_true_closed_radius_bound
          S C lo hi R s hs hC p).1 h).2) hsp
      exact indicator_of_notMem hNot g
    exact tendsto_const_nhds.congr' he.symm
  have hh := tendsto_integral_filter_of_dominated_convergence
    (F := f) (f := fun _ : P => (0 : ℝ)) (fun p => ‖g p‖) hF hB hg.norm hPt
  simp only [integral_zero] at hh
  have hEq : (fun s => ∫ p in L s, g p ∂S.measure) =ᶠ[𝓝[>] (0:ℝ)]
      fun s => ∫ p, f s p ∂μ := by
    filter_upwards [hr] with s hs
    change (∫ p in L s, g p ∂S.measure) = ∫ p, (L s).indicator g p ∂μ
    rw [integral_indicator (hL s hs)]
    change (∫ p in L s, g p ∂S.measure) = ∫ p, g p ∂((S.measure.restrict T).restrict (L s))
    rw [Measure.restrict_restrict (hL s hs), inter_eq_left.2 (show L s ⊆ T from sdiff_subset)]
  exact (tendsto_congr' hEq).mpr hh

end NativeAbsoluteTail

section NativePunctureTrace

variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G
local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

theorem actual_original_low_tube_integral_splits_off_the_true_positive_annulus
    (hS : S.GeometryConditions) (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (R : ℝ)
    (hR : 0 < R) (hC : originalCoordinateTube lo hi R ⊆ C.chart.source) (p₀ : P)
    (g : P → ℝ) (hg : IntegrableOn g (actualNativePuncturedPositiveTube C lo hi R) S.measure)
    (s : ℝ) (hs : s ∈ Ioo 0 R) :
    let T := actualNativePuncturedPositiveTube C lo hi R
    let D := actualOpenRadialAnnulusOnSameTangentialWindow C lo hi s R
    let L := actualLowNativeTubeTail C lo hi R s
    (∫ p in T, g p ∂S.measure) = (∫ p in L, g p ∂S.measure) + ∫ p in D, g p ∂S.measure := by
  let T := actualNativePuncturedPositiveTube C lo hi R
  let D := actualOpenRadialAnnulusOnSameTangentialWindow C lo hi s R
  let L := actualLowNativeTubeTail C lo hi R s
  have hD : MeasurableSet D := by
    obtain ⟨_,_,_,hm,_,_⟩ :=
      original_native_closed_sharp_annulus_drops_only_its_actual_null_radius_levels
        S hS C p₀ lo hi s R hs.1 hs.2 hC
    exact hm
  have hSub : D ⊆ T := fun p hp =>
    ((actual_original_puncture_band_is_the_identical_tube_minus_its_low_radius_part
      C lo hi R s hs hC p).1 hp).1
  have hUnion : L ∪ D = T := by
    ext p
    change (p ∈ T \ D ∪ D) ↔ p ∈ T
    rw [mem_union,Set.mem_sdiff]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact hSub h
    · intro h
      by_cases hp : p ∈ D
      · exact Or.inr hp
      · exact Or.inl ⟨h,hp⟩
  change (∫ p in T, g p ∂S.measure) = (∫ p in L, g p ∂S.measure) + ∫ p in D, g p ∂S.measure
  calc
    _ = (∫ p in L ∪ D, g p ∂S.measure) :=
      congrArg (fun X : Set P => ∫ p in X, g p ∂S.measure) hUnion.symm
    _ = _ := setIntegral_union Set.disjoint_sdiff_left hD (hg.mono_set sdiff_subset) (hg.mono_set hSub)

theorem actual_original_native_axis_trace_has_its_exact_signed_and_absolute_tails
    (hS : S.GeometryConditions) (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA FB : ASDClosedGraph.TwoForm S.bundle)
    (hFA : ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA)
    (hFB : ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB)
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (R : ℝ) (hlo : lo ≤ hi) (hR : 0 < R)
    (hC : originalCoordinateTube lo hi R ⊆ C.chart.source)
    (ψ : P → ℝ) (hψ : ContMDiff I4 IR ∞ ψ) (hTan : actualAdaptedTangentialSupport C lo hi ψ)
    (p₀ : P) (hInt : IntegrableOn (originalAxisTraceNativePhysicalIntegrand S A B ψ)
      (actualNativePuncturedPositiveTube C lo hi R) S.measure) :
    let F := originalSharpNativeAngularFlux S A B C p₀ lo hi ψ
    let Tr := originalNativePositiveTubeRelativeTrace S A B C p₀ lo hi R ψ
    let ε := nativeOrientationSign (originalAdaptedOrientationCoefficient C (adaptedAnchorOnAxis lo))
    let L := actualLowNativeTubeTail C lo hi R
    let g := originalAxisTraceNativePhysicalIntegrand S A B ψ
    Tendsto F (𝓝[>] (0:ℝ)) (𝓝 Tr) ∧
    (∀ q₀ : P, originalNativePositiveTubeRelativeTrace S A B C q₀ lo hi R ψ = Tr) ∧
    (∀ s ∈ Ioo 0 R, F s - Tr = ε * (∫ p in L s, g p ∂S.measure) ∧
      |F s - Tr| ≤ ∫ p in L s, |g p| ∂S.measure) ∧
    Tendsto (fun s => ∫ p in L s, |g p| ∂S.measure) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let T := actualNativePuncturedPositiveTube C lo hi R
  let F := originalSharpNativeAngularFlux S A B C p₀ lo hi ψ
  let Tr := originalNativePositiveTubeRelativeTrace S A B C p₀ lo hi R ψ
  let ε := nativeOrientationSign (originalAdaptedOrientationCoefficient C (adaptedAnchorOnAxis lo))
  let L := actualLowNativeTubeTail C lo hi R
  let g := originalAxisTraceNativePhysicalIntegrand S A B ψ
  have hEC : ε = 1 ∨ ε = -1 := by
    dsimp only [ε, nativeOrientationSign]
    split <;> simp
  have hTR : Tr = F R - ε * (∫ p in T, g p ∂S.measure) := rfl
  have hId (s : ℝ) (hs : s ∈ Ioo 0 R) :
      F s - Tr = ε * (∫ p in L s, g p ∂S.measure) := by
    have hEq := (actual_positive_native_flux_increment_is_the_same_density_integral
      S hS A B FA FB hFA hFB C lo hi s R hlo hs.1 hs.2 hC ψ hψ hTan p₀).1
    have hSplit := actual_original_low_tube_integral_splits_off_the_true_positive_annulus
      S hS C lo hi R hR hC p₀ g hInt s hs
    change _ = (∫ p in L s, g p ∂S.measure) + _ at hSplit
    have hEq' : (∫ p in actualOpenRadialAnnulusOnSameTangentialWindow C lo hi s R,
        g p ∂S.measure) = ε * (F R - F s) := hEq
    rw [hEq'] at hSplit
    rcases hEC with hE|hE
    · simp only [hTR,hE,one_mul]
      simp only [hE,one_mul] at hSplit
      linarith only [hSplit]
    · simp only [hTR,hE,neg_one_mul]
      simp only [hE,neg_one_mul] at hSplit
      linarith only [hSplit]
  have hAbs (s : ℝ) (hs : s ∈ Ioo 0 R) :
      |F s - Tr| ≤ ∫ p in L s, |g p| ∂S.measure := by
    have hε : |ε| = 1 := actual_native_orientation_sign_abs _
    rw [hId s hs,abs_mul,hε,one_mul]
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := S.measure.restrict (L s)) g)
  have hLim := actual_original_absolute_integrable_density_has_vanishing_native_small_radius_tails
    S hS C lo hi R hR hC p₀ g hInt
  have hLimAbs := actual_original_absolute_integrable_density_has_vanishing_native_small_radius_tails
    S hS C lo hi R hR hC p₀ (fun p => |g p|) hInt.abs
  have hLim' : Tendsto (fun s => Tr + ε * (∫ p in L s, g p ∂S.measure))
      (𝓝[>] (0:ℝ)) (𝓝 Tr) := by
    simpa only [mul_zero,add_zero] using tendsto_const_nhds.add (hLim.const_mul ε) (a := Tr)
  have hEvt : F =ᶠ[𝓝[>] (0:ℝ)] fun s => Tr + ε * (∫ p in L s, g p ∂S.measure) := by
    filter_upwards [actual_positive_axis_right_nhds_is_eventually_inside R hR] with s hs
    linarith only [hId s hs]
  refine ⟨(tendsto_congr' hEvt).mpr hLim',?_,fun s hs => ⟨hId s hs,hAbs s hs⟩,hLimAbs⟩
  intro q₀
  have hd : 0 < R/2 := div_pos hR (by norm_num)
  have hMid : R/2 < R := by linarith
  obtain ⟨_,_,_,_,_,_,_,hF,_,_,_,_⟩ :=
    the_same_original_positive_native_annulus_has_its_sharp_relative_stokes
      S hS A B FA FB hFA hFB C lo hi (R/2) R hlo hd hMid hC ψ hψ hTan
  have he := (hF q₀ R ⟨hMid.le,le_rfl⟩).trans (hF p₀ R ⟨hMid.le,le_rfl⟩).symm
  change originalSharpNativeAngularFlux S A B C q₀ lo hi ψ R - ε * _ =
    F R - ε * _
  exact congrArg (fun x => x - ε * (∫ p in T, g p ∂S.measure)) he

end NativePunctureTrace

section ActualCompactNativeTest

open private same_chart_normal_radius_positive from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open private positive_native_polar_pack_mem_actual_closed_box actual_positive_closed_polar_box_maps_shell
  actual_adapted_coordinate_closed_shell_is_positive from
  KnotHolonomy.ProofExecution20261113.OriginalNativeAdaptedRadialShellHasItsActualPolarMeasureTransport
open private polar_normal_radius from
  KnotHolonomy.ProofExecution20261113.OriginalPolarAdaptedShellHasItsActualNativeSignedStokes

variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G
local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

private theorem compact_positive_continuous_read_has_uniform_lower_bound
    {X : Type} [TopologicalSpace X] {U : Set X} {r : X → ℝ}
    (hU : IsCompact U) (hR : ContinuousOn r U) (hPos : ∀ x ∈ U, 0 < r x) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ U, a ≤ r x := by
  classical
  by_cases hne : U.Nonempty
  · obtain ⟨x,hx,hMin⟩ := hU.exists_isMinOn hne hR
    refine ⟨r x,hPos x hx,?_⟩
    intro y hy
    exact hMin hy
  · refine ⟨1,by norm_num,?_⟩
    intro y hy
    exact False.elim (hne ⟨y,hy⟩)

private theorem original_compact_regular_test_on_chart_has_strictly_positive_support_radius
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (R : ℝ)
    (hC : originalCoordinateTube lo hi R ⊆ C.chart.source)
    (ψ : P → ℝ) (hψc : HasCompactSupport ψ) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ originalCoordinateTube lo hi R,
      C.chart x ∈ (Subtype.val : P → Completion.Ambient d) '' tsupport ψ →
      a ≤ ‖ASDGeometry.normalProjection x‖ := by
  classical
  let Q := originalCoordinateTube lo hi R
  have hQ : IsCompact Q := coordinate_tube_compact lo hi R
  letI : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let ι : P → Completion.Ambient d := Subtype.val
  let f : Q → Completion.Ambient d := fun x => C.chart x.val
  let Z : Set Q := f ⁻¹' (ι '' tsupport ψ)
  let r : Q → ℝ := fun x => ‖ASDGeometry.normalProjection x.val‖
  have hf : Continuous f :=
    continuousOn_iff_continuous_domRestrict.mp (C.chart.continuousOn.mono hC)
  have hr : Continuous r := (ASDGeometry.normalProjection.continuous.comp continuous_subtype_val).norm
  letI := S.completion.ambientT2
  have hCψ : IsCompact (tsupport ψ) := hψc
  have hImg : IsCompact (ι '' tsupport ψ) := hCψ.image continuous_subtype_val
  have hZ : IsCompact Z := (hImg.isClosed.preimage hf).isCompact
  have hPos (x : Q) (hx : x ∈ Z) : 0 < r x := by
    obtain ⟨p,_,he⟩ := hx
    apply (same_chart_normal_radius_positive C (hC x.property)).mp
    change C.chart x.val ∉ range (Completion.surfaceMap d)
    have he' : p.val = C.chart x.val := he
    rw [← he']
    exact p.property
  obtain ⟨b,hb,hm⟩ := compact_positive_continuous_read_has_uniform_lower_bound hZ
    hr.continuousOn hPos
  refine ⟨b,hb,?_⟩
  intro y hy hY
  let z : Q := ⟨y,hy⟩
  have hz : z ∈ Z := hY
  have hLow : b ≤ r z := hm z hz
  exact hLow

theorem genuine_original_compact_regular_test_has_zero_flux_on_its_small_positive_tube
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle) (C : ASDGeometry.AdaptedNormalChart G)
    (lo hi : Z2) (R : ℝ) (hR : 0 < R) (hC : originalCoordinateTube lo hi R ⊆ C.chart.source)
    (ψ : P → ℝ) (hψc : HasCompactSupport ψ) (p₀ : P) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), originalSharpNativeAngularFlux S A B C p₀ lo hi ψ r = 0 := by
  obtain ⟨a,ha,hBound⟩ := original_compact_regular_test_on_chart_has_strictly_positive_support_radius
    S C lo hi R hC ψ hψc
  have haNear : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r < a :=
    nhdsWithin_le_nhds (gt_mem_nhds ha)
  filter_upwards [actual_positive_axis_right_nhds_is_eventually_inside R hR,haNear] with r hr hlt
  unfold originalSharpNativeAngularFlux
  have hRead (z : Z3) (hz : z ∈ angularRectangle lo hi) :
      originalPositiveNativeAngularCurrent S A B C p₀ ψ (nativePolarRadiusFirstPack r z) = 0 := by
    let x := nativePolarRadiusFirstPack r z
    let y := polarEmbedding x
    have hBox := positive_native_polar_pack_mem_actual_closed_box lo hi r R (r,z)
      ⟨⟨le_rfl,hr.2.le⟩,hz⟩
    have hY := actual_positive_closed_polar_box_maps_shell lo hi r R hr.1 hBox
    have hDom := actual_adapted_coordinate_closed_shell_is_positive C lo hi r R hr.1 hC hY
    let p := nativeAdaptedPhysicalPoint C p₀ y
    have hp : p.val = C.chart y := native_adapted_physical_point_original_value C p₀ y hDom
    have hRad : x 2 = r := by
      change ((2 : Fin 4).insertNth r z : Z4) 2 = r
      simp only [Fin.insertNth_apply_same]
    have hψzero : ψ p = 0 := by
      by_contra h
      have hSupport : p ∈ tsupport ψ := subset_tsupport ψ h
      have hy : y ∈ originalCoordinateTube lo hi R := hY.1
      have hB := hBound y hy ⟨p,hSupport,hp⟩
      rw [polar_normal_radius x (show 0 ≤ x 2 by rw [hRad]; exact hr.1.le),hRad] at hB
      exact (not_le_of_gt hlt) hB
    change ψ p * _ = _
    rw [hψzero,zero_mul]
  calc
    _ = ∫ z in angularRectangle lo hi, (0:ℝ) :=
      setIntegral_congr_fun measurableSet_Icc hRead
    _ = 0 := by simp

theorem genuine_original_compact_regular_test_supplies_its_own_vanishing_axis_trace
    (hS : S.GeometryConditions) (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA FB : ASDClosedGraph.TwoForm S.bundle)
    (hFA : ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA)
    (hFB : ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB)
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (R : ℝ) (hlo : lo ≤ hi) (hR : 0 < R)
    (hC : originalCoordinateTube lo hi R ⊆ C.chart.source)
    (ψ : P → ℝ) (hψ : ContMDiff I4 IR ∞ ψ) (hTan : actualAdaptedTangentialSupport C lo hi ψ)
    (hψc : HasCompactSupport ψ) (p₀ : P) :
    let T := actualNativePuncturedPositiveTube C lo hi R
    let F := originalSharpNativeAngularFlux S A B C p₀ lo hi ψ
    let ε := nativeOrientationSign (originalAdaptedOrientationCoefficient C (adaptedAnchorOnAxis lo))
    let g := originalAxisTraceNativePhysicalIntegrand S A B ψ
    IntegrableOn g T S.measure ∧
    originalNativePositiveTubeRelativeTrace S A B C p₀ lo hi R ψ = 0 ∧
    (∫ p in T, g p ∂S.measure) = ε * F R := by
  let T := actualNativePuncturedPositiveTube C lo hi R
  let g := originalAxisTraceNativePhysicalIntegrand S A B ψ
  let F := originalSharpNativeAngularFlux S A B C p₀ lo hi ψ
  let ε := nativeOrientationSign (originalAdaptedOrientationCoefficient C (adaptedAnchorOnAxis lo))
  have hGlob := (the_same_original_native_curvature_pair_has_its_global_compact_test_stokes
    S hS A B FA FB hFA hFB).1 ψ hψ hψc
  have hg : IntegrableOn g T S.measure := (hGlob.1.add hGlob.2.1).integrableOn
  have hZero := genuine_original_compact_regular_test_has_zero_flux_on_its_small_positive_tube
    S A B C lo hi R hR hC ψ hψc p₀
  have hZeroEq : F =ᶠ[𝓝[>] (0:ℝ)] (fun _ : ℝ => 0) := hZero
  have hLim0 : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' hZeroEq.symm
  have hLim := (actual_original_native_axis_trace_has_its_exact_signed_and_absolute_tails
    S hS A B FA FB hFA hFB C lo hi R hlo hR hC ψ hψ hTan p₀ hg).1
  have hTr := tendsto_nhds_unique hLim hLim0
  refine ⟨hg,hTr,?_⟩
  change F R - ε * (∫ p in T, g p ∂S.measure) = 0 at hTr
  change (∫ p in T, g p ∂S.measure) = ε * F R
  have hε : ε = 1 ∨ ε = -1 := by
    dsimp only [ε,nativeOrientationSign]
    split <;> simp
  rcases hε with he|he
  · simp only [he,one_mul] at hTr ⊢
    linarith
  · simp only [he,neg_one_mul] at hTr ⊢
    linarith

end ActualCompactNativeTest


section ActualConeAngularMetric

open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
  (sourceCoord₂ normalUnit)

open private original_polar_columns polar_as_axis_normal from
  KnotHolonomy.ProofExecution20261113.OriginalPolarAdaptedShellHasItsActualNativeSignedStokes
open private actual_slot_coord normal_unit_slots from
  KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open private positive_polar_ne_normal_zero from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell

variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G

private theorem true_polar_normal_coordinates (x : N4) :
    polarEmbedding x 2 = x 2 * Real.cos (x 3) ∧
    polarEmbedding x 3 = x 2 * Real.sin (x 3) := by
  rw [polar_as_axis_normal]
  have h := actual_slot_coord (sourceCoord₂.symm ![x 0,x 1]) (x 2 • normalUnit (x 3))
  simpa [normal_unit_slots] using h.2.2

private theorem true_polar_angular_column_has_unit_angular_and_zero_radial_parts
    (x : N4) (hx : 0 < x 2) :
    let y := polarEmbedding x
    let u := fderiv ℝ polarEmbedding x (basis4 3)
    ASDGeometry.baseCoordinates u = 0 ∧
    ASDGeometry.normalRadius y = x 2 ∧
    ASDGeometry.radialCoefficient y u = 0 ∧ ASDGeometry.angularCoefficient y u = 1 := by
  let y := polarEmbedding x
  let u := fderiv ℝ polarEmbedding x (basis4 3)
  let b := KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary.rbasis
  have hb (i : Fin 4) : basis4 i = b i := EuclideanSpace.basisFun_apply (Fin 4) ℝ i
  have h : u = (-(x 2 * Real.sin (x 3))) • basis4 2 +
      (x 2 * Real.cos (x 3)) • basis4 3 := by
    dsimp only [u]
    simp_rw [hb]
    exact (original_polar_columns x).2.2.2
  obtain ⟨hy2,hy3⟩ := true_polar_normal_coordinates x
  have hu0 : u 0 = 0 := by
    rw [h]
    simp [EuclideanSpace.basisFun_apply]
  have hu1 : u 1 = 0 := by
    rw [h]
    simp [EuclideanSpace.basisFun_apply]
  have hu2 : u 2 = -(x 2 * Real.sin (x 3)) := by
    rw [h]
    simp [EuclideanSpace.basisFun_apply]
  have hu3 : u 3 = x 2 * Real.cos (x 3) := by
    rw [h]
    simp [EuclideanSpace.basisFun_apply]
  have hSq : (y 2)^2+(y 3)^2=(x 2)^2 := by
    change (polarEmbedding x 2)^2+(polarEmbedding x 3)^2=(x 2)^2
    rw [hy2,hy3]
    nlinarith only [congrArg (fun k : ℝ => (x 2)^2*k) (Real.sin_sq_add_cos_sq (x 3))]
  have hyR : ASDGeometry.normalRadius y = x 2 := by
    unfold ASDGeometry.normalRadius
    rw [hSq,Real.sqrt_sq_eq_abs,abs_of_pos hx]
  refine ⟨?_,hyR,?_,?_⟩
  · unfold ASDGeometry.baseCoordinates
    rw [hu0,hu1]
    simp
  · unfold ASDGeometry.radialCoefficient
    change (polarEmbedding x 2 * u 2 + polarEmbedding x 3 * u 3) / _ = 0
    rw [hy2,hy3,hu2,hu3,show x 2 * Real.cos (x 3) * -(x 2 * Real.sin (x 3)) +
      x 2 * Real.sin (x 3) * (x 2 * Real.cos (x 3)) = 0 by ring,zero_div]
  · unfold ASDGeometry.angularCoefficient
    rw [hSq]
    apply (div_eq_iff (pow_ne_zero 2 hx.ne')).2
    change polarEmbedding x 2 * u 3 - polarEmbedding x 3 * u 2 = _
    rw [hy2,hy3,hu2,hu3]
    nlinarith only [congrArg (fun k : ℝ => (x 2)^2*k) (Real.sin_sq_add_cos_sq (x 3))]

/-- Exact actual angular tangent length in the native cone metric, on the same chart as the axes.
This decides the shrinking geometric factor, not regularity of A/B or vanishing by itself. -/
theorem original_positive_polar_angular_tangent_has_its_actual_cone_metric_square
    (hS : S.GeometryConditions) (s : Completion.Surface d) (x : N4)
    (hx : 0 < x 2)
    (hC : polarEmbedding x ∈ (S.metricData.normalCharts s).chart.source) :
    let C := S.metricData.normalCharts s
    let p := originalAdaptedPolarPoint S C x hC hx
    let v := originalAdaptedPolarTangent S C x hC hx (basis4 3)
    S.metricData.metric.tensor p v v = (x 2)^2 / (ν : ℝ)^2 := by
  let C := S.metricData.normalCharts s
  let y := polarEmbedding x
  let u := fderiv ℝ polarEmbedding x (basis4 3)
  have hy : ¬ (y 2 = 0 ∧ y 3 = 0) := positive_polar_ne_normal_zero x hx
  have hLaw := hS.metric.2.1.2.2 s y hC hy u u
  have ⟨hU,hR,hDr,hDθ⟩ := true_polar_angular_column_has_unit_angular_and_zero_radial_parts x hx
  change ASDGeometry.baseCoordinates u = 0 at hU
  change ASDGeometry.normalRadius y = x 2 at hR
  change ASDGeometry.radialCoefficient y u = 0 at hDr
  change ASDGeometry.angularCoefficient y u = 1 at hDθ
  change S.metricData.metric.tensor _ _ _ = _
  rw [show S.metricData.metric.tensor
    (originalAdaptedPolarPoint S C x hC hx)
    (originalAdaptedPolarTangent S C x hC hx (basis4 3))
    (originalAdaptedPolarTangent S C x hC hx (basis4 3)) =
    ASDGeometry.coneTensor ν (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) y u u from hLaw]
  simp [ASDGeometry.coneTensor,hU,hR,hDr,hDθ]

end ActualConeAngularMetric


section ActualBoundedPairDecay

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open private positive_native_polar_pack_mem_actual_closed_box actual_positive_closed_polar_box_maps_shell
  actual_adapted_coordinate_closed_shell_is_positive from
  KnotHolonomy.ProofExecution20261113.OriginalNativeAdaptedRadialShellHasItsActualPolarMeasureTransport
open private polar_normal_radius from
  KnotHolonomy.ProofExecution20261113.OriginalPolarAdaptedShellHasItsActualNativeSignedStokes

variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G
local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

private theorem same_native_polar_angular_current_reads_the_actual_three_tangent_slots
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P) (ψ : P → ℝ) (x : N4)
    (hx : 0 < x 2) (hC : polarEmbedding x ∈ C.chart.source) :
    originalPositiveNativeAngularCurrent S A B C p₀ ψ x =
      ψ (originalAdaptedPolarPoint S C x hC hx) * originalAdaptedPolarRadialFaceRead S A B C x hC hx := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let y := polarEmbedding x
  let p := nativeAdaptedPhysicalPoint C p₀ y
  let q := originalAdaptedPolarPoint S C x hC hx
  let D := originalAdaptedPolarTangent S C x hC hx
  let L := mfderiv I4 I4 (nativeAdaptedPhysicalPoint C p₀) y
  have hy : y ∈ nativePositiveAdaptedDomain C := ⟨hC,by
    change 0 < ‖ASDGeometry.normalProjection (polarEmbedding x)‖
    rwa [polar_normal_radius x hx.le]⟩
  have hpq : p = q :=
    Subtype.ext (native_adapted_physical_point_original_value C p₀ y hy)
  have hD (v : N4) : (L (fderiv ℝ polarEmbedding x v) : N4) = D v := by
    change _ = ASDGeometry.normalChartVector G C y hC _ (fderiv ℝ polarEmbedding x v)
    unfold ASDGeometry.normalChartVector
    rw [original_complement_inclusion_inverse_is_identity G]
    change (L : N4 →L[ℝ] N4) (fderiv ℝ polarEmbedding x v) =
      (mfderiv I4 (𝓡 4) C.chart y : N4 →L[ℝ] N4) (fderiv ℝ polarEmbedding x v)
    rw [show (L : N4 →L[ℝ] N4) = _ from
      original_native_adapted_chart_differential_reads_true_ambient C p₀ y hy]
    rfl
  have hV : (fun i : Fin 3 => (L (fderiv ℝ polarEmbedding x (basis4 ((2 : Fin 4).succAbove i))) : N4)) =
       ![D (basis4 0),D (basis4 1),D (basis4 3)] := by
    funext i
    fin_cases i
    · exact hD (basis4 0)
    · exact hD (basis4 1)
    · exact hD (basis4 3)
  change ψ p * (originalGlobalNativeRelativeThreeForm S.bundle A B p : N4 [⋀^Fin 3]→L[ℝ] ℝ) _ = _
  rw [hV,hpq]
  have hT : (fun i : Fin 3 => (D (basis4 ((2 : Fin 4).succAbove i)) : N4)) =
      ![D (basis4 0),D (basis4 1),D (basis4 3)] := by
    funext i
    fin_cases i <;> rfl
  change _ = ψ q * (originalGlobalNativeRelativeThreeForm S.bundle A B q : N4 [⋀^Fin 3]→L[ℝ] ℝ) _
  rw [hT]

/-- Original normal geometry turns a pointwise bound on the actual two-tangential-slot
relative tensor and the actual scalar multiplier into a signed flux magnitude bound.
No bounds for arbitrary punctured smooth data are presumed. -/
theorem actual_native_metric_bounds_give_true_linear_positive_radius_flux_decay
    (hS : S.GeometryConditions) (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA FB : ASDClosedGraph.TwoForm S.bundle)
    (hFA : ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA)
    (hFB : ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB)
    (s : Completion.Surface d) (lo hi : Z2) (R : ℝ) (hlo : lo ≤ hi) (hR : 0 < R)
    (hC : originalCoordinateTube lo hi R ⊆ (S.metricData.normalCharts s).chart.source)
    (ψ : P → ℝ) (hψ : ContMDiff I4 IR ∞ ψ)
    (hTan : actualAdaptedTangentialSupport (S.metricData.normalCharts s) lo hi ψ)
    (p₀ : P) (Mψ Mα : ℝ) (hMψ : 0 ≤ Mψ) (hMα : 0 ≤ Mα)
    (hBounds : ∀ (x : N4) (hx : 0 < x 2), polarEmbedding x ∈ originalCoordinateTube lo hi R →
      ∀ hz : polarEmbedding x ∈ (S.metricData.normalCharts s).chart.source,
      let C := S.metricData.normalCharts s
      let p := originalAdaptedPolarPoint S C x hz hx
      let D := originalAdaptedPolarTangent S C x hz hx
      |ψ p| ≤ Mψ ∧ ∀ v : TangentSpace I4 p,
        |originalGlobalNativeRelativeThreeForm S.bundle A B p ![D (basis4 0),D (basis4 1),v]| ≤
          Mα * Real.sqrt (S.metricData.metric.tensor p v v)) :
    let C := S.metricData.normalCharts s
    let F := originalSharpNativeAngularFlux S A B C p₀ lo hi ψ
    let K := ((volume : Measure Z3) (angularRectangle lo hi)).toReal * (Mψ*Mα/(ν:ℝ))
    0 ≤ K ∧ (∀ r ∈ Ioo 0 R, |F r| ≤ K*r) ∧
      Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let C := S.metricData.normalCharts s
  let F := originalSharpNativeAngularFlux S A B C p₀ lo hi ψ
  let Z := angularRectangle lo hi
  let μ := (volume : Measure Z3).restrict Z
  let N := Mψ*Mα/(ν:ℝ)
  let K' := ((volume : Measure Z3) Z).toReal * N
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hS.metric.1
  have hN : 0 ≤ N := div_nonneg (mul_nonneg hMψ hMα) hν.le
  have hK : 0 ≤ K' := mul_nonneg ENNReal.toReal_nonneg hN
  have hI : IsCompact Z := isCompact_Icc
  letI : IsFiniteMeasure μ := ⟨by
    change (volume : Measure Z3).restrict Z univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hI.measure_lt_top⟩
  have hE (r : ℝ) (hr : r ∈ Ioo 0 R) : |F r| ≤ K' * r := by
    let f : Z3 → ℝ := fun z => originalPositiveNativeAngularCurrent S A B C p₀ ψ (nativePolarRadiusFirstPack r z)
    have hFI : Integrable f μ :=
      (original_native_angular_read_has_continuous_radius_flux
        S A B C p₀ lo hi r R hr.1 hC ψ hψ).2.1 r ⟨le_rfl,hr.2.le⟩
    have hB (z : Z3) (hz : z ∈ Z) : |f z| ≤ N * r := by
      let x := nativePolarRadiusFirstPack r z
      have hrX : x 2 = r := by
        change ((2 : Fin 4).insertNth r z : Z4) 2 = r
        simp only [Fin.insertNth_apply_same]
      have hp : 0 < x 2 := hrX.symm ▸ hr.1
      have hBox := positive_native_polar_pack_mem_actual_closed_box lo hi r R (r,z)
        ⟨⟨le_rfl,hr.2.le⟩,hz⟩
      have hy := actual_positive_closed_polar_box_maps_shell lo hi r R hr.1 hBox
      have hc : polarEmbedding x ∈ C.chart.source := hC hy.1
      let p := originalAdaptedPolarPoint S C x hc hp
      let D := originalAdaptedPolarTangent S C x hc hp
      have hMetric := original_positive_polar_angular_tangent_has_its_actual_cone_metric_square S hS s x hp hc
      have hSquare : S.metricData.metric.tensor p (D (basis4 3)) (D (basis4 3)) = (r/(ν:ℝ))^2 := by
        change _ = _
        have he : S.metricData.metric.tensor p (D (basis4 3)) (D (basis4 3)) = (x 2)^2/(ν:ℝ)^2 := hMetric
        rw [he,hrX,div_pow]
      obtain ⟨hψb,hαb⟩ := hBounds x hp hy.1 hc
      have hT := hαb (D (basis4 3))
      change |originalGlobalNativeRelativeThreeForm S.bundle A B p
        ![D (basis4 0),D (basis4 1),D (basis4 3)]| ≤
          Mα * Real.sqrt (S.metricData.metric.tensor p (D (basis4 3)) (D (basis4 3))) at hT
      rw [hSquare,Real.sqrt_sq_eq_abs,abs_of_nonneg (div_nonneg hr.1.le hν.le)] at hT
      change |originalPositiveNativeAngularCurrent S A B C p₀ ψ x| ≤ _
      rw [same_native_polar_angular_current_reads_the_actual_three_tangent_slots S A B C p₀ ψ x hp hc,
        abs_mul]
      have hSlots : (fun i : Fin 3 => (D (basis4 ((2 : Fin 4).succAbove i)) : N4)) =
          ![D (basis4 0),D (basis4 1),D (basis4 3)] := by
        funext i
        fin_cases i <;> rfl
      have hFace : originalAdaptedPolarRadialFaceRead S A B C x hc hp =
          originalGlobalNativeRelativeThreeForm S.bundle A B p
            ![D (basis4 0),D (basis4 1),D (basis4 3)] := by
        change (originalGlobalNativeRelativeThreeForm S.bundle A B p : N4 [⋀^Fin 3]→L[ℝ] ℝ)
          (fun i => D (basis4 ((2 : Fin 4).succAbove i))) = _
        rw [hSlots]
      rw [hFace]
      change |ψ p| * |originalGlobalNativeRelativeThreeForm S.bundle A B p
        ![D (basis4 0),D (basis4 1),D (basis4 3)]| ≤ N * r
      calc
        _ ≤ Mψ * (Mα * (r/(ν:ℝ))) :=
          mul_le_mul hψb hT (abs_nonneg _) hMψ
        _ = N*r := by unfold N; ring
    have hIntC : IntegrableOn (fun _ : Z3 => N*r) Z := integrable_const _
    change |(∫ z in Z, f z)| ≤ _
    calc
      _ ≤ ∫ z in Z, |f z| := by simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ) f)
      _ ≤ ∫ _ in Z, N*r := setIntegral_mono_on hFI.abs hIntC hI.measurableSet hB
      _ = K'*r := by simp only [setIntegral_const,smul_eq_mul,Measure.real]; unfold K'; ring
  refine ⟨hK,hE,?_⟩
  have hb := actual_positive_axis_right_nhds_is_eventually_inside R hR
  have hn : Tendsto (fun r : ℝ => K'*r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : Tendsto (fun r : ℝ => K'*r) (𝓝[>] (0:ℝ)) (𝓝 (K' * 0)) :=
      tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa only [mul_zero] using hh
  apply squeeze_zero_norm'
  · exact hb.mono (fun r hr => by simpa only [Real.norm_eq_abs] using hE r hr)
  · exact hn

end ActualBoundedPairDecay


/-- Original native conditional trace: same strictly punctured physical tube and original angular current. -/
def ExpectedWholeB2829ActualOriginalNativePunctureTrace : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions →
    ∀ (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
      (FA FB : ASDClosedGraph.TwoForm S.bundle),
      ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA →
      ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB →
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI : MeasurableSpace P := borel P
      ∀ (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (R : ℝ), lo ≤ hi → 0 < R →
        originalCoordinateTube lo hi R ⊆ C.chart.source →
        ∀ (ψ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ →
          actualAdaptedTangentialSupport C lo hi ψ →
        ∀ p₀ : P,
          let T := actualNativePuncturedPositiveTube C lo hi R
          let g := originalAxisTraceNativePhysicalIntegrand S A B ψ
          IntegrableOn g T S.measure →
          let L := actualLowNativeTubeTail C lo hi R
          let F := originalSharpNativeAngularFlux S A B C p₀ lo hi ψ
          let ε := nativeOrientationSign (originalAdaptedOrientationCoefficient C (adaptedAnchorOnAxis lo))
          let Tr := originalNativePositiveTubeRelativeTrace S A B C p₀ lo hi R ψ
          MeasurableSet T ∧ S.measure T < ⊤ ∧
          Tendsto F (𝓝[>] (0:ℝ)) (𝓝 Tr) ∧
          (∀ q₀ : P, originalNativePositiveTubeRelativeTrace S A B C q₀ lo hi R ψ = Tr) ∧
          (∀ s ∈ Ioo 0 R,
            F s - Tr = ε * (∫ p in L s, g p ∂S.measure) ∧
            |F s - Tr| ≤ ∫ p in L s, |g p| ∂S.measure) ∧
          Tendsto (fun s => ∫ p in L s, |g p| ∂S.measure) (𝓝[>] (0:ℝ)) (𝓝 0)

/-- Actual compact regular tests themselves supply L¹ and zero trace, not an axis hypothesis. -/
def ExpectedB2829ActualCompactRegularSourceSuppliesZeroNativeTrace : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions →
    ∀ (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
      (FA FB : ASDClosedGraph.TwoForm S.bundle),
      ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA →
      ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel P
    ∀ (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (R : ℝ),
      lo ≤ hi → 0 < R → originalCoordinateTube lo hi R ⊆ C.chart.source →
      ∀ (ψ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ →
        actualAdaptedTangentialSupport C lo hi ψ → HasCompactSupport ψ →
        ∀ p₀ : P,
          let T := actualNativePuncturedPositiveTube C lo hi R
          let F := originalSharpNativeAngularFlux S A B C p₀ lo hi ψ
          let ε := nativeOrientationSign (originalAdaptedOrientationCoefficient C (adaptedAnchorOnAxis lo))
          let f := originalAxisTraceNativePhysicalIntegrand S A B ψ
          IntegrableOn f T S.measure ∧
          originalNativePositiveTubeRelativeTrace S A B C p₀ lo hi R ψ = 0 ∧
          (∫ p in T, f p ∂S.measure) = ε * F R

/-- The same actual positive angular vector on the original native normal chart. -/
def ExpectedB2829ActualNativeConeAngularTangentSquare : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions →
      ∀ (s : Completion.Surface d) (x : Model 4) (hr : 0 < x 2)
        (hC : polarEmbedding x ∈ (S.metricData.normalCharts s).chart.source),
        let C := S.metricData.normalCharts s
        let q := originalAdaptedPolarPoint S C x hC hr
        let V := originalAdaptedPolarTangent S C x hC hr (EuclideanSpace.basisFun (Fin 4) ℝ 3)
        S.metricData.metric.tensor q V V = (x 2)^2 / (ν:ℝ)^2

/-- Physical last-slot bound implies actual flux rate; neither pointwise bound is assumed universal. -/
def ExpectedB2829ActualOriginalMetricBoundGivesPositiveRadiusFluxRate : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions →
      ∀ (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
        (FA FB : ASDClosedGraph.TwoForm S.bundle),
        ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA →
        ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB →
        let G := S.completion
        let P := ASDGeometry.Complement G
        let CFor := S.metricData.normalCharts
        ∀ (s : Completion.Surface d) (lo hi : Z2) (R : ℝ), lo ≤ hi → 0 < R →
          originalCoordinateTube lo hi R ⊆ (CFor s).chart.source →
          ∀ (ψ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ →
            actualAdaptedTangentialSupport (CFor s) lo hi ψ →
            ∀ (p₀ : P) (Mψ Mα : ℝ), 0 ≤ Mψ → 0 ≤ Mα →
              (∀ (x : Model 4) (hρ : 0 < x 2), polarEmbedding x ∈ originalCoordinateTube lo hi R →
                ∀ hz : polarEmbedding x ∈ (CFor s).chart.source,
                  let q := originalAdaptedPolarPoint S (CFor s) x hz hρ
                  let D := originalAdaptedPolarTangent S (CFor s) x hz hρ
                  |ψ q| ≤ Mψ ∧ ∀ v : TangentSpace (𝓡 4) q,
                    |originalGlobalNativeRelativeThreeForm S.bundle A B q
                      ![D (EuclideanSpace.basisFun (Fin 4) ℝ 0),
                        D (EuclideanSpace.basisFun (Fin 4) ℝ 1),v]| ≤
                      Mα * Real.sqrt (S.metricData.metric.tensor q v v)) →
              let F := originalSharpNativeAngularFlux S A B (CFor s) p₀ lo hi ψ
              let L := ((volume : Measure Z3) (angularRectangle lo hi)).toReal * (Mψ*Mα/(ν:ℝ))
              0 ≤ L ∧ (∀ r ∈ Ioo 0 R, |F r| ≤ L*r) ∧
                Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0)

theorem the_same_original_native_puncture_has_its_relative_axis_trace :
    ExpectedWholeB2829ActualOriginalNativePunctureTrace.{u} := by
  intro K d ν omega S hS A B FA FB hFA hFB
  dsimp only
  intro C lo hi R hlo hR hC ψ hψ hTan p₀ hInt
  obtain ⟨hT,hM⟩ := actual_original_punctured_tube_has_finite_same_native_volume S hS C lo hi R hR hC p₀
  exact ⟨hT,hM,actual_original_native_axis_trace_has_its_exact_signed_and_absolute_tails
    S hS A B FA FB hFA hFB C lo hi R hlo hR hC ψ hψ hTan p₀ hInt⟩

end KnotHolonomy.ProofExecution20261113.OriginalNativePuncturedAnnulusHasItsActualRelativeAxisTrace
