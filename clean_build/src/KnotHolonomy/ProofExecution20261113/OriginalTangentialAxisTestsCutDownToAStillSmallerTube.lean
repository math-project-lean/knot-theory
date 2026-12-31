import KnotHolonomy.ProofExecution20261113.OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.ProofExecution20261113.OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open KnotHolonomy.ProofExecution20261113.OriginalNativePuncturedAnnulusHasItsActualRelativeAxisTrace
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
open KnotHolonomy.ProofExecution20261113.OriginalNativePositiveAdaptedAnnulusHasItsSharpRelativeStokes
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open scoped _root_.Topology ContDiff ENNReal Manifold BigOperators Pointwise Matrix MatrixOrder InnerProductSpace
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux
open OriginalNativeAdaptedRadialShellHasItsActualPolarMeasureTransport OriginalPolarAdaptedShellHasItsActualNativeSignedStokes
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
open private metricOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
open OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis

namespace KnotHolonomy.ProofExecution20261113.OriginalTangentialAxisTestsCutDownToAStillSmallerTube

universe u

open private tube_membership coordinate_tube_compact coordinate_tubes_mono from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open private normal_proj_eq from
  KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open private originalSquaredRadiusPlateau original_plateau_is_smooth original_plateau_positive_bounds
  original_plateau_eq_zero_outer original_plateau_eq_one_inner nativeBaseCoordsLinear
  nativeBaseCoordsLinear_apply original_tangential_rectangle_coordinates from
  KnotHolonomy.ProofExecution20261113.OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux
open KnotHolonomy.Dots.Development.FlatCorrespondence (mvfderiv_eq_of_eventuallyEq)

theorem the_same_tangential_axis_tests_cut_down_to_a_still_smaller_tube :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    S.GeometryConditions →
    ∀ s : Completion.Surface d,
    let C := S.metricData.normalCharts s
    let x₀ := Completion.surfaceMap d s
    let z₀ := C.chart.symm x₀
    x₀ ∈ C.chart.target → z₀ ∈ C.chart.source → z₀ 2 = 0 → z₀ 3 = 0 →
    ∀ (lo hi : Z2) (R r : ℝ) (η : Model 2 → ℝ),
      (lo ≤ hi ∧ 0 < r ∧ r < R ∧ originalCoordinateTube lo hi R ⊆ C.chart.source ∧
      ContDiff ℝ ∞ η ∧
      tsupport η ⊆ (WithLp.ofLp : Model 2 → Z2) ⁻¹' Set.Icc lo hi ∧
      (∀ᶠ y in 𝓝 (ASDGeometry.baseCoordinates z₀), η y = 1)) →
    ∃ (U : Set (Completion.Ambient d)) (χ : P → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ (∀ p : P, p.val ∈ U → χ p = 1) ∧
      tsupport χ ⊆ actualNativePuncturedPositiveTube C lo hi r ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ ∧
      ∃ M : ℝ, 0 ≤ M ∧ (∀ p, |χ p| ≤ M) ∧
      ∃ L : Set P, IsCompact L ∧ ∀ p ∉ L, ∀ i : Fin 4,
        |mvfderiv (𝓡 4) χ p (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ M := by
  classical
  intro K d ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hS s C x₀ z₀ hx hz₀ h₂ h₃ lo hi R r η h
  obtain ⟨hlo,hr,hrR,hC,hη,hsupp,hOne⟩ := h
  have ha : 0 < r/4 := by linarith
  have hab : r/4 < r/2 := by linarith
  have hb : 0 < r/2 := ha.trans hab
  have hbr : r/2 < r := by linarith
  have hCr : originalCoordinateTube lo hi r ⊆ C.chart.source :=
    (coordinate_tubes_mono lo hi hrR.le).trans hC
  have hCb : originalCoordinateTube lo hi (r/2) ⊆ C.chart.source :=
    (coordinate_tubes_mono lo hi hbr.le).trans hCr
  obtain ⟨ψ,A,B,hψ,hT,hA,hB,hbound,hder,hread⟩ :=
    the_original_closed_native_tube_supplies_its_own_tangential_bump_with_bounded_metric_derivative
      S hS s lo hi (r/2) r hlo hb hbr hCr η hη hsupp
  let z : P → Model 4 := fun p => C.chart.symm p.val
  let w := originalSquaredRadiusPlateau (r/4) (r/2)
  let χ : P → ℝ := fun p => w (z p) * ψ p
  let Q := originalCoordinateTube lo hi (r/2)
  let H : Set P := (Subtype.val : P → Completion.Ambient d) ⁻¹' (C.chart '' Q)
  have hc : IsClosed H := by
    have hk := (coordinate_tube_compact lo hi (r/2)).image_of_continuousOn
      (C.chart.continuousOn.mono hCb)
    letI := G.ambientT2
    exact hk.isClosed.preimage continuous_subtype_val
  have hsub : tsupport χ ⊆ H := by
    apply closure_minimal _ hc
    intro p hp
    change w (z p) * ψ p ≠ 0 at hp
    obtain ⟨hv,ht⟩ := hT p (right_ne_zero_of_mul hp)
    have hrad : ‖ASDGeometry.normalProjection (z p)‖ < r/2 := by
      by_contra! hge
      exact (left_ne_zero_of_mul hp) (original_plateau_eq_zero_outer ha hab hge)
    exact ⟨z p,(tube_membership lo hi (r/2) _).2 ⟨ht,hrad.le⟩,C.chart.right_inv hv⟩
  have hcoords (p : P) (hp : p ∈ H) :
      p ∈ actualAdaptedRegularChart C ∧ z p ∈ Q := by
    obtain ⟨y,hy,he⟩ := hp
    change C.chart y = p.val at he
    change p.val ∈ C.chart.target ∧ C.chart.symm p.val ∈ Q
    rw [← he,C.chart.left_inv (hCb hy)]
    exact ⟨C.chart.map_source (hCb hy),hy⟩
  have hzero (p : P) (hp : p ∉ H) : χ =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
    filter_upwards [hc.isOpen_compl.mem_nhds (show p ∈ Hᶜ from hp)] with q hq
    by_contra hne
    exact hq (hsub (subset_closure hne))
  have hsmall (p : P) (hp : actualAdaptedRadius C p ≤ r/4) : χ p = ψ p := by
    have hw : w (z p) = 1 := original_plateau_eq_one_inner ha hab hp
    exact show w (z p) * ψ p = ψ p by rw [hw,one_mul]
  have hnear : ∀ᶠ y in 𝓝 x₀, y ∈ C.chart.target ∧
      ‖ASDGeometry.normalProjection (C.chart.symm y)‖ < r/4 ∧
      η (ASDGeometry.baseCoordinates (C.chart.symm y)) = 1 := by
    have hinv := C.chart.continuousAt_symm hx
    have hn : ‖ASDGeometry.normalProjection z₀‖ < r/4 := by
      rw [normal_proj_eq,h₂,h₃,zero_smul,zero_smul,add_zero,norm_zero]
      exact ha
    have he : ∀ᶠ y in 𝓝 (nativeBaseCoordsLinear z₀), η y = 1 := by
      rw [nativeBaseCoordsLinear_apply]
      exact hOne
    filter_upwards [C.chart.open_target.mem_nhds hx,
      hinv.eventually (ASDGeometry.normalProjection.continuous.continuousAt.norm.eventually
        (gt_mem_nhds hn)),hinv.eventually (nativeBaseCoordsLinear.continuous.continuousAt.eventually he)]
        with y hy hny hey
    change η (nativeBaseCoordsLinear (C.chart.symm y)) = 1 at hey
    rw [nativeBaseCoordsLinear_apply] at hey
    exact ⟨hy,hny,hey⟩
  obtain ⟨U,hU,ho,hxU⟩ := mem_nhds_iff.mp hnear
  refine ⟨U,χ,ho,hxU,?_,?_,?_,max A B,hA.trans (le_max_left _ _),?_,
    actualAdaptedClosedShell C lo hi (r/4) (r/2),
    actual_adapted_closed_shell_compact C lo hi _ _ ha hCb,?_⟩
  · intro p hp
    obtain ⟨hv,hl,he⟩ := hU (show p.val ∈ U from hp)
    change η (ASDGeometry.baseCoordinates (z p)) = 1 at he
    change ‖ASDGeometry.normalProjection (z p)‖ < r/4 at hl
    have ht : (ASDGeometry.baseCoordinates (z p)).ofLp ∈ Icc lo hi :=
      hsupp (subset_closure (show η (ASDGeometry.baseCoordinates (z p)) ≠ 0 by rw [he]; norm_num))
    rw [original_tangential_rectangle_coordinates] at ht
    have hq := (tube_membership lo hi (r/2) (z p)).2 ⟨ht,(hl.trans hab).le⟩
    have hn : ¬ ((z p) 2 = 0 ∧ (z p) 3 = 0) := by
      have hpos : 0 < ‖ASDGeometry.normalProjection (z p)‖ :=
        actual_adapted_radius_positive_at C (p := p) hv
      rintro ⟨h2,h3⟩
      rw [normal_proj_eq,h2,h3,zero_smul,zero_smul,add_zero,norm_zero] at hpos
      exact lt_irrefl _ hpos
    have heq : ASDGeometry.normalChartPoint G C (z p) (hCb hq) hn = p :=
      Subtype.ext (C.chart.right_inv hv)
    have hval := hread (z p) hq (hCb hq) hn
    rw [heq] at hval
    exact (hsmall p hl.le).trans (hval.trans he)
  · intro p hp
    obtain ⟨hv,hq⟩ := hcoords p (hsub hp)
    obtain ⟨ht,hl⟩ := (tube_membership lo hi (r/2) (z p)).1 hq
    exact (actual_punctured_positive_tube_has_its_original_chart_and_radius C lo hi r hr hCr p).2
      ⟨hv,ht,actual_adapted_radius_positive_at C hv,hl.trans_lt hbr⟩
  · intro p
    by_cases hp : p ∈ H
    · have hv := (hcoords p hp).1
      have hz : ContMDiffAt (𝓡 4) (𝓡 4) ∞ z p :=
        ((C.smooth_inverse p.val hv).contMDiffAt (C.chart.open_target.mem_nhds hv)).comp p
          (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).contMDiffAt
      exact ((original_plateau_is_smooth (r/4) (r/2)).contMDiff.contMDiffAt.comp p hz).mul (hψ p)
    · exact (contMDiffAt_const : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun _ : P => (0 : ℝ)) p
        ).congr_of_eventuallyEq (hzero p hp)
  · intro p
    obtain ⟨hw,hw'⟩ := original_plateau_positive_bounds (r/4) (r/2) (z p)
    change |originalSquaredRadiusPlateau (r/4) (r/2) (z p) * ψ p| ≤ _
    rw [abs_mul,abs_of_nonneg hw]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw').trans ((hbound p).trans (le_max_left _ _))
  · intro p hp i
    by_cases hh : p ∈ H
    · obtain ⟨hv,hq⟩ := hcoords p hh
      have hlt : actualAdaptedRadius C p < r/4 := lt_of_not_ge fun hge =>
        hp ((actual_adapted_closed_shell_mem_iff C lo hi _ _ hCb p).2 ⟨hv,hq,hge⟩)
      have hg : χ =ᶠ[𝓝 p] ψ := by
        filter_upwards [(actual_adapted_radius_smooth_at C hv).continuousAt.eventually
          (gt_mem_nhds hlt)] with q hq'
        exact hsmall q (le_of_lt hq')
      have ht := ((tube_membership lo hi (r/2) (z p)).1 hq).1
      have hi' := (actual_punctured_positive_tube_has_its_original_chart_and_radius
        C lo hi (r/2) hb hCb p).2 ⟨hv,ht,actual_adapted_radius_positive_at C hv,hlt.trans hab⟩
      rw [mvfderiv_eq_of_eventuallyEq (𝓡 4) hg]
      exact (hder p hi' i).trans (le_max_right _ _)
    · rw [mvfderiv_eq_of_eventuallyEq (𝓡 4) (hzero p hh),mvfderiv_const,
        _root_.zero_apply,abs_zero]
      exact hB.trans (le_max_right _ _)

end KnotHolonomy.ProofExecution20261113.OriginalTangentialAxisTestsCutDownToAStillSmallerTube
