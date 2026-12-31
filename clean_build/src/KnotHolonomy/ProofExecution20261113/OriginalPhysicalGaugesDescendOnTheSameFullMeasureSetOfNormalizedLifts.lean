import KnotHolonomy.ProofExecution20261113.OriginalNormalizedPhysicalLiftsShareOneDeckComparisonForAllSamples
import KnotHolonomy.ProofExecution20261113.OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore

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

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugesDescendOnTheSameFullMeasureSetOfNormalizedLifts

universe u

private theorem normalized_window
    (α : Model 4 ≃ₜ Model 4) (Ω : Set (Model 4))
    (h : α '' ClosedBall ⊆ Ω) :
    let B := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    B ⊆ Ball ∧ α '' B ⊆ Ω := by
  intro B
  have hsmall : B ⊆ Ball :=
    Metric.ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1)
  have hclosed : B ⊆ ClosedBall :=
    hsmall.trans Metric.ball_subset_closedBall
  exact ⟨hsmall, (Set.image_mono hclosed).trans h⟩

private theorem simultaneous_words
    (q l : ℕ) (U : ℕ → Model 4 → SU2)
    (h : ∀ n (k : ℤ), (fun z => U n (integerDeck q k z)) =ᵐ[μ]
        fun z => integerLift q l k * U n z * (integerLift q l k)⁻¹) :
    ∀ᵐ z ∂μ, ∀ n (k : ℤ), U n (integerDeck q k z) =
      integerLift q l k * U n z * (integerLift q l k)⁻¹ := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro k
  exact h n k

private theorem restrict_to_arbitrary_core
    (B Z : Set (Model 4)) (hopen : IsOpen B) (hB : B ⊆ Ball) (hZ : Z ⊆ B)
    (p : Model 4 → Prop) (hp : ∀ᵐ z ∂μ, p z) :
    ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Z, z ∈ B ∧ p z := by
  have hmem : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict B, z ∈ B :=
    ae_restrict_mem hopen.measurableSet
  have hmemZ : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Z, z ∈ B :=
    ae_mono (Measure.restrict_mono hZ le_rfl) hmem
  have hpZ : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Z, p z :=
    ae_mono (Measure.restrict_mono (hZ.trans hB) le_rfl) hp
  exact hmemZ.and hpZ

theorem almost_every_actual_lift_reads_all_adjoint_values_and_compares_every_other_lift_by_the_same_deck_word :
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
      α '' B ⊆ valid i ∧
      (∀ z ∈ B, proj i (α z) ∉ range (Completion.surfaceMap disk) →
        Function.Surjective (fun γ => obs i γ (α z))) ∧
      ∀ Z : Set (Model 4), Z ⊆ B →
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Z,
          z ∈ B ∧ proj i (α z) ∉ range (Completion.surfaceMap disk) ∧
          Function.Surjective (fun γ => obs i γ (α z)) ∧
          ∀ y ∈ B, proj i (α y) = proj i (α z) →
            ∃ D : SU2,
              (∀ γ, matrixRead (obs i γ (α y)) =
                (D : Matrix2) * matrixRead (obs i γ (α z)) * star (D : Matrix2)) ∧
              (∀ n, U n y = D * U n z * D⁻¹) ∧
              ∀ m n, (U m y)⁻¹ * U n y = D * ((U m z)⁻¹ * U n z) * D⁻¹ := by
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
  obtain ⟨hsmall, hwindow⟩ := normalized_window α Ω himage
  have hvalid : Ω ⊆ valid i := by
    cases i with
    | inl a =>
      obtain ⟨_, hclosed, _⟩ := hrows
      intro w hw
      exact (hclosed (Metric.ball_subset_closedBall hw)).1
    | inr s =>
      obtain ⟨_, _, hclosed, _⟩ := hrows
      intro w hw
      exact hclosed (Metric.ball_subset_closedBall hw)
  have hcenter : ∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0 := by
    intro s hi
    subst i
    obtain ⟨_, hnormal, _⟩ := hrows
    exact hnormal
  have htarget : α '' B ⊆ valid i := hwindow.trans hvalid
  obtain ⟨hread, _, _, _, hcore⟩ :=
    the_actual_section_evaluation_reads_every_adjoint_value_on_the_normalized_regular_and_axis_cores
      S hG x i R A hrows L t α ht hα himage
  refine ⟨htarget, ?_, ?_⟩
  · intro z hz hoff
    have hzΩ : α z ∈ Ω := hwindow ⟨z, hz, rfl⟩
    exact hread (α z) hzΩ hoff
  · intro Z hZ
    let p := fun z : Model 4 => ∀ n (k : ℤ), U n (integerDeck (ord i) k z) =
      integerLift (ord i) (ell i) k * U n z * (integerLift (ord i) (ell i) k)⁻¹
    have hp : ∀ᵐ z ∂μ, p z := simultaneous_words (ord i) (ell i) U hU
    have hwords := restrict_to_arbitrary_core B Z Metric.isOpen_ball hsmall hZ p hp
    filter_upwards [hwords, hcore Z hZ] with z hz hreadz
    refine ⟨hz.1, hreadz.1, hreadz.2, ?_⟩
    exact any_two_actual_lifts_of_the_same_off_axis_point_differ_by_one_deck_word_in_the_section_and_all_gauges
      S hν i α U htarget hcenter hnorm z hz.1 hreadz.1 hz.2

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugesDescendOnTheSameFullMeasureSetOfNormalizedLifts
