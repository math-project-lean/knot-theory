import KnotHolonomy.ProofExecution20261113.OriginalHeightSlabsDisintegrateInTheTwoActualUncutEndCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalSignedHeightTestsHaveTheirActualPhysicalFirstDerivative
import KnotHolonomy.ProofExecution20261113.OriginalHeightFluxDeterminesAlmostEveryActualSignedTail
import KnotHolonomy.ProofExecution20261113.OriginalWeakSignedTailsHaveTheirActualHeightCurrent
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002HigherSigmaFinite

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
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open KnotHolonomy.ProofExecution20261113.OriginalHeightSlabsDisintegrateInTheTwoActualUncutEndCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalSignedHeightTestsHaveTheirActualPhysicalFirstDerivative
open KnotHolonomy.ProofExecution20261113.OriginalHeightFluxDeterminesAlmostEveryActualSignedTail
open KnotHolonomy.ProofExecution20261113.OriginalWeakSignedTailsHaveTheirActualHeightCurrent

namespace KnotHolonomy.ProofExecution20261113.OriginalRelativeChargeTailsAreTheNegativeOfTheTwoHeightFluxes

universe u

private theorem local_integrability_of_height_tests (J : ℝ → ℝ)
    (htest : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioi 2 →
      Integrable (fun t => g t * J t) volume) :
    LocallyIntegrableOn J (Ioi 2) volume := by
  intro x hx
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_Ioi.mem_nhds hx)
  let b : ContDiffBump x := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  have hb : tsupport (⇑b) ⊆ Ioi 2 := by
    rw [b.tsupport_eq]
    exact hsub
  have hi := htest b b.contDiff b.hasCompactSupport hb
  refine ⟨Metric.closedBall x (R / 2),
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x (half_pos hR)), ?_⟩
  refine hi.integrableOn.congr_fun ?_ Metric.isClosed_closedBall.measurableSet
  intro y hy
  exact (congrArg (fun r : ℝ => r * J y) (b.one_of_mem_closedBall hy)).trans (one_mul _)

theorem the_same_two_physical_end_currents_are_the_negative_of_almost_every_actual_relative_charge_tail :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    0 < ν → S.GeometryConditions →
    let h := fun p : P => actualCompletedHeight d p.val
    ∃ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
      (∀ e, ActualUncutEndRead S e (c e)) ∧
      let pt := fun (e : Bool) (t : ℝ) (y : EndBase K e) => (c e (endTimeCylinder K e (t,y))).val
      let slice := fun (f : P → ℝ) (e : Bool) (t : ℝ) => ∫ y, f (pt e t y) ∂endBaseVolume K ν e
      (∀ e t y, 1 < t → h (pt e t y) = t) ∧
      (∀ A : P → Prop, (∀ᵐ p ∂S.measure, A p) →
        ∀ᵐ t : ℝ, 1 < t → ∀ e, ∀ᵐ y ∂endBaseVolume K ν e, A (pt e t y)) ∧
      (∀ (H : P → ℝ) (g : ℝ → ℝ), (∀ t ≤ 1, g t = 0) →
        Integrable (fun p => g (h p) * H p) S.measure →
        (∀ e, Integrable (fun t => g t * slice H e t) volume) ∧
        (∫ p, g (h p) * H p ∂S.measure) =
          ∫ t, g t * (slice H false t + slice H true t)) ∧
      ∀ (x y : S.Configuration) (Fref Fa Fb : ASDClosedGraph.TwoForm S.bundle),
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
    let ka := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric Fa
    let kb := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric Fb
    Integrable ka S.measure → Integrable kb S.measure →
    let D := fun p => ka p - kb p
    let H := fun p : P => originalWeakSameNativeTubeDensity S a b Fa Fb h p - h p * D p
    let J := fun t => slice H false t + slice H true t
    LocallyIntegrableOn J (Ioi 2) volume ∧
    ∀ᵐ t : ℝ, 2 < t → (∫ p in {p | t ≤ h p}, D p ∂S.measure) = -J t := by
  intro K d ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro hν hS h
  obtain ⟨c, hc, htime, hae, hsplit⟩ :=
    the_original_physical_height_tests_disintegrate_on_the_two_actual_uncut_ends S hS
  refine ⟨c, hc, ?_⟩
  intro pt slice
  refine ⟨htime, hae, hsplit, ?_⟩
  intro x y Fref Fa Fb Tan Z hBorel hFref iFref hx hy a b ha hb ka kb ika ikb D H J
  obtain ⟨iD, hzero, hcurrent⟩ :=
    the_same_original_weak_signed_pair_has_its_actual_height_current_under_every_right_test
      S hν hS x y Fref Fa Fb hBorel hFref iFref hx hy a b ha hb ika ikb
  have hflux (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hcpt : HasCompactSupport g)
      (hs : tsupport g ⊆ Ioi 2) :
      let φ := fun t : ℝ => ∫ s in Ioi t, g s
      Integrable (fun t => g t * J t) volume ∧
      (∫ p, φ (h p) * D p ∂S.measure) = ∫ t, g t * J t := by
    intro φ
    obtain ⟨Q, hQ, hoff, hsmooth, hderiv⟩ :=
      the_original_right_height_primitives_are_valid_ambient_tests_with_the_actual_signed_derivative
        S hS g hg hcpt hs
    obtain ⟨_, hi, heq⟩ :=
      hcurrent Q hQ (fun p => φ (h p)) g hsmooth hoff hderiv
    have hlow (t : ℝ) (ht : t ≤ 1) : g t = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm =>
        (not_lt_of_ge (ht.trans (by norm_num : (1 : ℝ) ≤ 2))) (hs hm)
    obtain ⟨hside, hread⟩ := hsplit H g hlow hi
    refine ⟨?_, heq.trans hread⟩
    have hsum := (hside false).add (hside true)
    apply hsum.congr
    exact Eventually.of_forall fun t => (mul_add (g t) (slice H false t) (slice H true t)).symm
  have hJ : LocallyIntegrableOn J (Ioi 2) volume :=
    local_integrability_of_height_tests J (fun g hg hcpt hs => (hflux g hg hcpt hs).1)
  let _ : SigmaFinite S.measure := pro002_same_original_measure_is_sigmaFinite S hS
  have hh : Continuous h := (actualCompletedHeight_continuous d).comp continuous_subtype_val
  exact ⟨hJ, (the_actual_signed_tail_is_the_negative_of_its_outward_flux_at_almost_every_height
    S.measure h D hh.measurable iD hzero).2 J hJ hflux⟩

end KnotHolonomy.ProofExecution20261113.OriginalRelativeChargeTailsAreTheNegativeOfTheTwoHeightFluxes
