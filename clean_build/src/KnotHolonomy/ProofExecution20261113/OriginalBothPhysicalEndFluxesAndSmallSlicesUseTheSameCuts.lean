import KnotHolonomy.ProofExecution20261113.OriginalTwoEndedUnitDropsHaveAnInteriorGoodHeight
import KnotHolonomy.ProofExecution20261113.OriginalRelativeChargeTailsAreTheNegativeOfTheTwoHeightFluxes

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
open KnotHolonomy.ProofExecution20261113.OriginalTwoEndedUnitDropsHaveAnInteriorGoodHeight
open KnotHolonomy.ProofExecution20261113.OriginalRelativeChargeTailsAreTheNegativeOfTheTwoHeightFluxes

namespace KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalEndFluxesAndSmallSlicesUseTheSameCuts

universe u

theorem one_actual_pair_of_end_coordinates_reads_the_relative_flux_and_both_small_energy_slices :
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
      (∀ (x y : S.Configuration) (Fref Fa Fb : ASDClosedGraph.TwoForm S.bundle),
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
    ∀ᵐ t : ℝ, 2 < t → (∫ p in {p | t ≤ h p}, D p ∂S.measure) = -J t) ∧
      ∀ A : P → ℝ, Integrable A S.measure → (∀ p, 0 ≤ A p) →
        let B := slice A
        let T := fun t : ℝ => ∫ p in {p | t ≤ h p}, A p ∂S.measure
        Antitone T ∧
        ∀ a : ℝ, 2 ≤ a →
          IntegrableOn (fun t => B false t + B true t) (Ico a (a+1)) ∧
          T a - T (a+1) = (∫ t in Ico a (a+1), B false t + B true t) ∧
          ∀ (G : ℝ → Prop) (θ : ℝ), 0 < θ →
            (∀ᵐ t : ℝ, 2 < t → G t) → T a - T (a+1) ≤ θ →
            ∃ t ∈ Ioo a (a+1), G t ∧
              B false t + B true t ≤ 2 * θ ∧ (∀ e, B e t ≤ 2 * θ) ∧
              T (a+1) ≤ T t ∧ T t ≤ T a := by
  intro K d ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro hν hS h
  obtain ⟨c, hc, htime, hae, hsplit, hflux⟩ :=
    the_same_two_physical_end_currents_are_the_negative_of_almost_every_actual_relative_charge_tail
      S hν hS
  refine ⟨c, hc, ?_⟩
  intro pt slice
  refine ⟨htime, hae, hsplit, hflux, ?_⟩
  intro A hA hA0
  have hh : Continuous h := (actualCompletedHeight_continuous d).comp continuous_subtype_val
  have hB (e : Bool) (t : ℝ) : 0 ≤ slice A e t :=
    integral_nonneg fun y => hA0 (pt e t y)
  exact the_same_original_two_end_drop_has_an_interior_height_good_on_both_sides
    S.measure h A (slice A) hh.measurable hA hA0 hB (hsplit A)

end KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalEndFluxesAndSmallSlicesUseTheSameCuts
