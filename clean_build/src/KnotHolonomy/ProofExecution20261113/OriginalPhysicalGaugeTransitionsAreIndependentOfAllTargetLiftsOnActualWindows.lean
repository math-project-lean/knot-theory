import KnotHolonomy.ProofExecution20261113.OriginalPhysicalFrameComparisonsIgnoreTheChoiceOfTargetLift
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugesDescendOnTheSameFullMeasureSetOfNormalizedLifts
import KnotHolonomy.ProofExecution20261113.OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm

open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 21000
set_option maxHeartbeats 37000000
set_option synthInstance.maxHeartbeats 1500000
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerLift)
open OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient
open OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
open OriginalNormalizedPhysicalLiftsShareOneDeckComparisonForAllSamples OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalPhysicalGaugesDescendOnTheSameFullMeasureSetOfNormalizedLifts OriginalPhysicalFrameComparisonsIgnoreTheChoiceOfTargetLift OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugeTransitionsAreIndependentOfAllTargetLiftsOnActualWindows

universe u

/-- The small physical window supplies both source inclusions for
the change of variables, including the boundary of the test domain. -/
private theorem window_inclusions
    (F : OpenPartialHomeomorph (Model 4) (Model 4))
    (O : Set (Model 4))
    (h : closure O ⊆ Metric.ball (0 : Model 4) (1 / 8 : ℝ) ∩ F.source) :
    O ⊆ Ball ∧ closure O ⊆ F.source := by
  have small : Metric.ball (0 : Model 4) (1 / 8 : ℝ) ⊆ Ball :=
    Metric.ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1)
  constructor
  · intro z hz
    exact small (h (subset_closure hz)).1
  · intro z hz
    exact (h hz).2

/-- Pull the entire quantified predicate back at once so that the
exceptional set does not change when a competing lift is chosen. -/
private theorem transfer_window
    (F : OpenPartialHomeomorph (Model 4) (Model 4))
    (O : Set (Model 4))
    (hF : ContDiffOn ℝ ∞ F F.source)
    (hI : ContDiffOn ℝ ∞ F.symm F.target)
    (hO : IsOpen O)
    (h : closure O ⊆ Metric.ball (0 : Model 4) (1 / 8 : ℝ) ∩ F.source)
    (p : Model 4 → Prop)
    (hp : ∀ᵐ w ∂(volume : Measure (Model 4)).restrict (F '' closure O), p w) :
    ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O, z ∈ O ∧ p (F z) := by
  obtain ⟨hball, hsource⟩ := window_inclusions F O h
  have transfer :=
    one_smooth_four_dimensional_overlap_pulls_back_the_actual_null_sets_lp_rows_and_weighted_test_limits
      F O hF hI hO hball hsource
  have pulled := transfer.2.2.2.1 p hp
  have mem : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O, z ∈ O :=
    ae_restrict_mem hO.measurableSet
  exact mem.and pulled


theorem one_smooth_overlap_reads_the_same_gauges_and_comparisons_as_every_compatible_lift_simultaneously :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let ord := fun i : I => Sum.elim (fun _ => 1) (fun _ => ν) i
    let ell := fun i : I => Sum.elim (fun _ => 0) (fun s => (C s).ell) i
    0 < ν → S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → Model 4 → V)
      (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4) (U : ℕ → Model 4 → SU2),
      let Ω := Metric.ball (ctr i) R
      let B := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      SameOriginalChartRows S x i R A →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) → α '' ClosedBall ⊆ Ω →
      (∀ (k : ℤ) z, α (integerDeck (ord i) k z) =
        ctr i + integerDeck (ord i) k (α z - ctr i)) →
      (∀ n (k : ℤ), (fun z => U n (integerDeck (ord i) k z)) =ᵐ[μ]
        fun z => integerLift (ord i) (ell i) k * U n z * (integerLift (ord i) (ell i) k)⁻¹) →
      ∀ (F : OpenPartialHomeomorph (Model 4) (Model 4)) (O : Set (Model 4))
        (a : ASDAdjoint.Section E → Model 4 → V) (τ : Model 4 → V ≃ₗᵢ[ℝ] V)
        (T₁ : Model 4 → Matrix2 →L[ℝ] Matrix2) (Ψ : Model 4 → SU2 → SU2),
        ContDiffOn ℝ ∞ F F.source → ContDiffOn ℝ ∞ F.symm F.target →
        IsOpen O → closure O ⊆ B ∩ F.source → F '' closure O ⊆ B →
        (∀ z ∈ O, ∀ γ, a γ z = τ z (obs i γ (α (F z)))) →
        (∀ z v, T₁ z (matrixRead v) = matrixRead (τ z v)) →
        (∀ z ∈ O, (∀ g : SU2, T₁ z (g : Matrix2) = (Ψ z g : Matrix2)) ∧
          ∀ M N : Matrix2, T₁ z (M * N) = T₁ z M * T₁ z N) →
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
          z ∈ O ∧ F z ∈ B ∧ proj i (α (F z)) ∉ range (Completion.surfaceMap disk) ∧
          ∀ y ∈ B, proj i (α y) = proj i (α (F z)) →
            ∀ (σ : V ≃ₗᵢ[ℝ] V) (T₂ : Matrix2 →L[ℝ] Matrix2) (Φ : SU2 → SU2),
            (∀ γ, a γ z = σ (obs i γ (α y))) →
            (∀ v, T₂ (matrixRead v) = matrixRead (σ v)) →
            (∀ g : SU2, T₂ (g : Matrix2) = (Φ g : Matrix2)) →
            (∀ M N, T₂ (M * N) = T₂ M * T₂ N) →
            (∀ n, Φ (U n y) = Ψ z (U n (F z))) ∧
            (∀ m n, T₂ (star (U m y : Matrix2) * (U n y : Matrix2)) =
              T₁ z (star (U m (F z) : Matrix2) * (U n (F z) : Matrix2))) ∧
            ∀ (A₀ : ℕ → SU2) (m n : ℕ),
              let h := fun j => (A₀ j : Matrix2) * star (Ψ z (U j (F z)) : Matrix2)
              let g := fun j => (A₀ j : Matrix2) * star (Φ (U j y) : Matrix2)
              g m = h m ∧ g m * star (g n) = h m * star (h n) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs valid ord ell hν hG
  intro x i R A L t α U Ω B hrows ht hα himage hnorm hU
  intro F O a τ T₁ Ψ hF hI hO hsource htarget ha hT₁ hΨ
  have allLifts :=
    almost_every_actual_lift_reads_all_adjoint_values_and_compares_every_other_lift_by_the_same_deck_word
      S hν hG x i R A L t α U hrows ht hα himage hnorm hU
  have imageLifts := allLifts.2.2 (F '' closure O) htarget
  have window := transfer_window F O hF hI hO hsource _ imageLifts
  filter_upwards [window] with z hz
  obtain ⟨hzO, hzB, hoff, hsurj, hcompare⟩ := hz
  refine ⟨hzO, hzB, hoff, ?_⟩
  intro y hy hproj σ T₂ Φ hσ hT₂ hΦ hmul₂
  obtain ⟨D, hdeck, hwords, _⟩ := hcompare y hy hproj
  obtain ⟨hgroup₁, hmul₁⟩ := hΨ z hzO
  have agreement :=
    two_transports_of_all_the_same_sections_give_the_same_special_unitary_and_pair_values_on_every_deck_word
      (fun γ => a γ z)
      (fun γ => obs i γ (α (F z)))
      (fun γ => obs i γ (α y))
      (τ z) σ (T₁ z) T₂ (Ψ z) Φ D
      (fun n => U n (F z)) (fun n => U n y)
      hsurj (ha z hzO) hσ hdeck
      (hT₁ z) hgroup₁ hmul₁ hT₂ hΦ hmul₂ hwords
  refine ⟨agreement.2.1, agreement.2.2.1, ?_⟩
  intro A₀ m n
  exact agreement.2.2.2 A₀ m n

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugeTransitionsAreIndependentOfAllTargetLiftsOnActualWindows
