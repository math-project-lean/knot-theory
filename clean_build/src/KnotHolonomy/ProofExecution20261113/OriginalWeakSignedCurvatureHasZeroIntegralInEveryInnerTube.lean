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

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakSignedCurvatureHasZeroIntegralInEveryInnerTube

universe u

open private coordinate_tubes_mono from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open private positive_native_polar_pack_mem_actual_closed_box
  actual_positive_closed_polar_box_maps_shell actual_adapted_coordinate_closed_shell_is_positive from
  KnotHolonomy.ProofExecution20261113.OriginalNativeAdaptedRadialShellHasItsActualPolarMeasureTransport

theorem the_actual_weak_signed_curvature_density_has_zero_integral_in_every_inner_tube :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega) (hν : 0 < ν) (hS : S.GeometryConditions)
      (x y : S.Configuration) (Fref Fa Fb : ASDClosedGraph.TwoForm S.bundle),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Z := Model 4
    (∀ a : P,
      @Measurable P (Z →L[ℝ] Z) (borel P) (borel (Z →L[ℝ] Z))
        (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt Z Tan q).symmL ℝ q))) →
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref →
    MemLp (readOriginalFullCurvature S Fref) 2 S.measure →
    sameNativeWeakCurvature S x Fa → sameNativeWeakCurvature S y Fb →
    ∀ (a b : ASDAdjoint.CovariantTensor S.bundle 1),
    originalPairOneRealization S x a → originalPairOneRealization S y b →
    ∀ (surface : Completion.Surface d) (lo hi : Z2) (R r : ℝ),
    let C := S.metricData.normalCharts surface
    lo ≤ hi → 0 < r → r < R → originalCoordinateTube lo hi R ⊆ C.chart.source →
    ∀ (ψ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ →
    tsupport ψ ⊆ actualNativePuncturedPositiveTube C lo hi r →
    ∀ (Mψ Md : ℝ), 0 ≤ Mψ → 0 ≤ Md → (∀ p, |ψ p| ≤ Mψ) →
    (∀ p ∈ actualNativePuncturedPositiveTube C lo hi R, ∀ i : Fin 4,
      |mvfderiv (𝓡 4) ψ p (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ Md) →
    let g := originalWeakSameNativeTubeDensity S a b Fa Fb ψ
    Integrable g S.measure ∧ (∫ p, g p ∂S.measure) = 0 := by
  classical
  intro K d ν omega S hν hS x y Fref Fa Fb G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro Tan Z hBorel hFref iFref hx hy a b ha hb surface lo hi R r C hlo hr hrR hC
    ψ hψ hSupp Mψ Md hMψ hMd hψb hDb g
  by_cases hP : Nonempty P
  case neg =>
    have hg : g = fun _ : P => (0 : ℝ) := funext fun p => (hP ⟨p⟩).elim
    rw [hg]
    exact ⟨by apply integrable_zero, by apply integral_zero⟩
  obtain ⟨p₀⟩ := hP
  have hR := hr.trans hrR
  have hCr : originalCoordinateTube lo hi r ⊆ C.chart.source :=
    (coordinate_tubes_mono lo hi hrR.le).trans hC
  have hInner := actual_punctured_positive_tube_has_its_original_chart_and_radius
    C lo hi r hr hCr
  have hTan : actualAdaptedTangentialSupport C lo hi ψ := by
    intro p hp
    obtain ⟨hreg,ht,_⟩ := (hInner p).mp (hSupp (subset_tsupport ψ hp))
    exact ⟨hreg,ht⟩
  let L := actualLowNativeTubeTail C lo hi R r
  have hLow : tsupport ψ ⊆ L := by
    intro p hp
    obtain ⟨hreg,ht,hpos,hu⟩ := (hInner p).mp (hSupp hp)
    refine ⟨(actual_punctured_positive_tube_has_its_original_chart_and_radius
      C lo hi R hR hC p).mpr ⟨hreg,ht,hpos,hu.trans hrR⟩, ?_⟩
    intro hband
    exact (not_lt_of_ge hu.le) ((actual_open_native_annulus_membership_has_its_true_radius
      C lo hi r R hrR hC p).mp hband).2.2.1
  have hZero (p : P) (hp : p ∉ L) : g p = 0 := by
    have hout : p ∉ tsupport ψ := fun h => hp (hLow h)
    have he : ψ =ᶠ[𝓝 p] (fun _ : P => (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp hout
    have hd : mvfderiv (𝓡 4) ψ p = 0 := by
      calc
        _ = mvfderiv (𝓡 4) (fun _ : P => (0 : ℝ)) p := by
          unfold mvfderiv
          rw [he.mfderiv_eq]
          apply ContinuousLinearMap.ext
          intro v
          rfl
        _ = 0 := by rw [mvfderiv_const]
    have hp0 : ψ p = 0 := image_eq_zero_of_notMem_tsupport hout
    simp only [g, originalWeakSameNativeTubeDensity, hp0, hd, zero_apply,
      zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
  obtain ⟨an,bn,A,B,F,H,_,_,_,_,hG,_,_,_,_,hUniform,_⟩ :=
    the_same_original_native_weak_pair_has_its_anchored_uniform_axis_flux
      S hν hS x y Fref Fa Fb hBorel hFref iFref hx hy a b ha hb surface lo hi R
      hlo hR hC ψ hψ hTan Mψ Md hMψ hMd hψb hDb p₀
  have hGL : IntegrableOn g L S.measure := hG.mono_set Set.sdiff_subset
  have hsupport : Function.support g ⊆ L := by
    intro p hp
    by_contra h
    exact hp (hZero p h)
  refine ⟨(integrableOn_iff_integrable_of_support_subset hsupport).mp hGL, ?_⟩
  have hFlux (n : ℕ) : originalSharpNativeAngularFlux S (A n) (B n) C p₀ lo hi ψ r = 0 := by
    unfold originalSharpNativeAngularFlux
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro z hz
    let w := polarEmbedding (nativePolarRadiusFirstPack r z)
    have hBox := positive_native_polar_pack_mem_actual_closed_box lo hi r R (r,z)
      ⟨⟨le_rfl,hrR.le⟩,hz⟩
    have hShell := actual_positive_closed_polar_box_maps_shell lo hi r R hr hBox
    have hw : w ∈ nativePositiveAdaptedDomain C :=
      actual_adapted_coordinate_closed_shell_is_positive C lo hi r R hr hC hShell
    have hrad : r ≤ actualAdaptedRadius C (nativeAdaptedPhysicalPoint C p₀ w) := by
      unfold actualAdaptedRadius
      rw [native_adapted_physical_point_original_value C p₀ w hw, C.chart.left_inv hw.1]
      exact hShell.2
    have hval : ψ (nativeAdaptedPhysicalPoint C p₀ w) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact (not_lt_of_ge hrad) ((hInner _).mp (hSupp h)).2.2.2
    exact mul_eq_zero_of_left hval _
  let ε := nativeOrientationSign (originalAdaptedOrientationCoefficient C (adaptedAnchorOnAxis lo))
  have hε : ε ≠ 0 := by
    dsimp only [ε,nativeOrientationSign]
    split <;> norm_num
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hZero]
  refine (mul_eq_zero.mp (show ε * (∫ p in L, g p ∂S.measure) = 0 from ?_)).resolve_left hε
  by_contra hn
  obtain ⟨n,hn'⟩ := (hUniform _ (abs_pos.mpr hn)).exists
  have hlt := hn' r ⟨hr,hrR⟩
  change |originalSharpNativeAngularFlux S (A n) (B n) C p₀ lo hi ψ r -
    ε * (∫ p in L, g p ∂S.measure)| < |ε * (∫ p in L, g p ∂S.measure)| at hlt
  rw [hFlux n,zero_sub,abs_neg] at hlt
  exact (lt_irrefl _ hlt)

end KnotHolonomy.ProofExecution20261113.OriginalWeakSignedCurvatureHasZeroIntegralInEveryInnerTube
