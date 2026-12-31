import KnotHolonomy.ProofExecution20261113.OriginalComparisonPatchesReadOneUniqueSpecialUnitaryValueThroughoutTheirInteriors
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugeTransitionsAreIndependentOfAllTargetLiftsOnActualWindows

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
open OriginalPhysicalGaugeTransitionsAreIndependentOfAllTargetLiftsOnActualWindows OriginalComparisonPatchesReadOneUniqueSpecialUnitaryValueThroughoutTheirInteriors
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapWeakDerivative)
set_option maxHeartbeats 42000000

namespace KnotHolonomy.ProofExecution20261113.OriginalActualChartPairsReadOneComparisonAndOneClassicalProductOnAllLifts

universe u v

private theorem quotient_matrix_of_unitaries (p q : SU2) :
    ((p⁻¹ * q : SU2) : Matrix2) =
      star (p : Matrix2) * (q : Matrix2) := by
  have hleft : ((p⁻¹ : SU2) : Matrix2) * (p : Matrix2) = 1 := by
    change ((p⁻¹ * p : SU2) : Matrix2) = 1
    exact congrArg (fun u : SU2 => (u : Matrix2)) (inv_mul_cancel p)
  have hright : (p : Matrix2) * star (p : Matrix2) = 1 :=
    Unitary.mul_star_self_of_mem p.property.1
  have hinverse : ((p⁻¹ : SU2) : Matrix2) = star (p : Matrix2) :=
    left_inv_eq_right_inv hleft hright
  exact congrArg (fun M : Matrix2 => M * (q : Matrix2)) hinverse

private theorem transported_quotient_matrix
    (T : Matrix2 →L[ℝ] Matrix2) (Ψ : SU2 → SU2)
    (hT : ∀ u : SU2, T (u : Matrix2) = (Ψ u : Matrix2))
    (p q : SU2) :
    (Ψ (p⁻¹ * q) : Matrix2) =
      T (star (p : Matrix2) * (q : Matrix2)) := by
  calc
    (Ψ (p⁻¹ * q) : Matrix2) =
        T ((p⁻¹ * q : SU2) : Matrix2) := (hT _).symm
    _ = T (star (p : Matrix2) * (q : Matrix2)) :=
      congrArg T (quotient_matrix_of_unitaries p q)

private theorem unique_from_one_branch
    (P : SU2 → Prop) (g : SU2) (M : Matrix2)
    (hP : P g) (hg : (g : Matrix2) = M)
    (htest : ∀ g' : SU2, P g' → (g' : Matrix2) = M) :
    ∃! u : SU2, P u := by
  refine ⟨g, hP, ?_⟩
  intro g' hg'
  have heq : (g' : Matrix2) = (g : Matrix2) :=
    (htest g' hg').trans hg.symm
  exact Subtype.ext heq

theorem all_buffered_changes_between_the_same_actual_frames_read_one_unitary_quotient_and_one_differentiable_product :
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
      ∀ {ι : Type v} [Countable ι] (O K : ι → Set E4)
        (F : ι → OpenPartialHomeomorph E4 E4)
        (q₀ : E4 → Completion.Ambient disk) (b : ASDAdjoint.Section E → E4 → V) (τ : ι → E4 → V ≃ₗᵢ[ℝ] V)
        (T₁ : ι → E4 → Matrix2 →L[ℝ] Matrix2) (Ψ : ι → E4 → SU2 → SU2)
        (m n : ℕ) (L₀ R₀ : E4 → SU2)
        (f : ι → E4 → Matrix2) (d : ι → Fin 4 → E4 → Matrix2)
        (w : ∀ j, ↥(K j) → Matrix2) (a : ∀ j, Fin 4 → ↥(K j) → Matrix2),
        let q := fun y => proj i (α y)
        let r := fun y => star (U m y : Matrix2) * (U n y : Matrix2)
        let Reads := fun (z : E4) (g : SU2) =>
          ∀ y ∈ B, q y = q₀ z →
          ∀ (σ : V ≃ₗᵢ[ℝ] V) (T₂ : Matrix2 →L[ℝ] Matrix2) (Φ : SU2 → SU2),
            (∀ γ, b γ z = σ (obs i γ (α y))) →
            (∀ v, T₂ (matrixRead v) = matrixRead (σ v)) →
            (∀ u : SU2, T₂ (u : Matrix2) = (Φ u : Matrix2)) →
            (∀ M N, T₂ (M * N) = T₂ M * T₂ N) →
            (g : Matrix2) = T₂ (r y)
        (∀ j, ContDiffOn ℝ ∞ (F j) (F j).source ∧ ContDiffOn ℝ ∞ (F j).symm (F j).target ∧
          IsOpen (O j) ∧ closure (O j) ⊆ B ∩ (F j).source ∧ F j '' closure (O j) ⊆ B ∧
          (∀ z ∈ O j, ∀ γ, b γ z = τ j z (obs i γ (α (F j z)))) ∧
          (∀ z v, T₁ j z (matrixRead v) = matrixRead (τ j z v)) ∧
          (∀ z ∈ O j, (∀ g : SU2, T₁ j z (g : Matrix2) = (Ψ j z g : Matrix2)) ∧
            ∀ M N, T₁ j z (M * N) = T₁ j z M * T₁ j z N) ∧
          ∀ z ∈ O j, f j z = (L₀ z : Matrix2) * T₁ j z (r (F j z)) * (R₀ z : Matrix2)) →
        (∀ j z, z ∈ O j → q₀ z = q (F j z)) →
        let W := ⋃ i, interior (K i)
        (∀ i, K i ⊆ O i) →
        (∀ i, MemLp (f i) ⊤ ((volume : Measure E4).restrict (O i)) ∧
          (∀ k, MemLp (d i k) 6 ((volume : Measure E4).restrict (O i)) ∧
            overlapWeakDerivative (O i) (f i) (d i k) k) ∧
          Continuous (w i) ∧ (∀ k, Continuous (a i k)) ∧
          ∀ᵐ x ∂(volume : Measure E4).restrict (K i), ∀ hx : x ∈ K i,
            w i ⟨x,hx⟩ = f i x ∧ ∀ k, a i k ⟨x,hx⟩ = d i k x) →
        ∃ (G : E4 → SU2) (H : E4 → Matrix2), ContDiffOn ℝ 1 H W ∧
          (∀ i x, ∀ hx : x ∈ interior (K i),
            H x = w i ⟨x,interior_subset hx⟩ ∧
            ∀ k, fderiv ℝ H x (S4StereographicMetric.basis k) = a i k ⟨x,interior_subset hx⟩) ∧
          (∀ i, ∀ᵐ x ∂(volume : Measure E4).restrict (interior (K i)),
            H x = f i x ∧ ∀ k, fderiv ℝ H x (S4StereographicMetric.basis k) = d i k x) ∧
          (∀ᵐ x ∂(volume : Measure E4).restrict W,
            (∀ g, Reads x g ↔ g = G x) ∧ H x = (L₀ x : Matrix2) * (G x : Matrix2) * (R₀ x : Matrix2)) ∧
          ∀ G' : E4 → SU2, (∀ᵐ x ∂(volume : Measure E4).restrict W, Reads x (G' x)) →
            G' =ᵐ[(volume : Measure E4).restrict W] G := by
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
  intro I C χ T ctr proj obs ord ell hν hG
  intro x i R A L t α U Ω B hrows ht hα himage hnorm hU
  intro ι inst O K F q₀ b τ T₁ Ψ m n L₀ R₀ f d w a
  intro q r Reads hwindows hq W hKO hdata
  have hlocal (j : ι) :
      ∀ᵐ z ∂(volume : Measure E4).restrict (interior (K j)),
        (∃! g : SU2, Reads z g) ∧
        ∃ g : SU2, Reads z g ∧
          f j z = (L₀ z : Matrix2) * (g : Matrix2) * (R₀ z : Matrix2) := by
    obtain ⟨hF, hI, hO, hsource, htarget, hb, hT, hΨ, hf⟩ :=
      hwindows j
    have hwindow :=
      one_smooth_overlap_reads_the_same_gauges_and_comparisons_as_every_compatible_lift_simultaneously
        S hν hG x i R A L t α U hrows ht hα himage hnorm hU
        (F j) (O j) b (τ j) (T₁ j) (Ψ j)
        hF hI hO hsource htarget hb hT hΨ
    have hsub : interior (K j) ⊆ O j :=
      interior_subset.trans (hKO j)
    have hcore := ae_restrict_of_ae_restrict_of_subset hsub hwindow
    filter_upwards [hcore] with z hz
    obtain ⟨hzO, hzB, _, hcompare⟩ := hz
    obtain ⟨hgroup, hmul⟩ := hΨ z hzO
    let g : SU2 := Ψ j z ((U m (F j z))⁻¹ * U n (F j z))
    have hg : (g : Matrix2) = T₁ j z (r (F j z)) :=
      transported_quotient_matrix (T₁ j z) (Ψ j z) hgroup
        (U m (F j z)) (U n (F j z))
    have hpoint : q₀ z = q (F j z) :=
      hq j z hzO
    -- Compare against every admissible lift on the same full-measure set.
    have hread : Reads z g := by
      intro y hy hyq σ T₂ Φ hσ hT₂ hΦ hmul₂
      have hsame : q y = q (F j z) :=
        hyq.trans hpoint
      have hvalues :=
        hcompare y hy hsame σ T₂ Φ hσ hT₂ hΦ hmul₂
      have hpair : T₂ (r y) = T₁ j z (r (F j z)) :=
        hvalues.2.1 m n
      exact hg.trans hpair.symm
    -- Testing against the actual branch determines any other reading.
    have htest (g' : SU2) (hread' : Reads z g') :
        (g' : Matrix2) = T₁ j z (r (F j z)) :=
      hread' (F j z) hzB hpoint.symm
        (τ j z) (T₁ j z) (Ψ j z)
        (hb z hzO) (hT z) hgroup hmul
    have hunique : ∃! u : SU2, Reads z u :=
      unique_from_one_branch (Reads z) g (T₁ j z (r (F j z)))
        hread hg htest
    refine ⟨hunique, g, hread, ?_⟩
    calc
      f j z = (L₀ z : Matrix2) * T₁ j z (r (F j z)) * (R₀ z : Matrix2) :=
        hf z hzO
      _ = (L₀ z : Matrix2) * (g : Matrix2) * (R₀ z : Matrix2) :=
        congrArg (fun M : Matrix2 => (L₀ z : Matrix2) * M * (R₀ z : Matrix2))
          hg.symm
  exact
    a_common_unique_unitary_reading_on_all_patches_glues_the_same_classical_comparison_and_its_first_rows
      O K f d w a L₀ R₀ Reads hKO hdata hlocal

end KnotHolonomy.ProofExecution20261113.OriginalActualChartPairsReadOneComparisonAndOneClassicalProductOnAllLifts
