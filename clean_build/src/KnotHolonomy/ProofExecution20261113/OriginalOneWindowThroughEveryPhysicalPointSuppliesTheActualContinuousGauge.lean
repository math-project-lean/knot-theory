import KnotHolonomy.ProofExecution20261113.OriginalPointwisePhysicalReadingsControlBothActionsThroughoutTheCoveredRegion

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale
open scoped Matrix Matrix.Norms.Elementwise Classical
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference
open OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
open OriginalEveryLiftOverAnOrdinaryPointHasASmoothSectionReadingAndExactNullTransport OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame
open OriginalOrdinaryInverseWindowsSupplyEveryActualLiftAndCanonicalFiberFrame OriginalInverseSectionChangeOnAnOrdinaryWindowCarriesTheSamePhysicalAction
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalSmoothInverseWindowsReadTheSameSpecialUnitaryActionInTheOrdinaryFrame OriginalCoherentOrdinaryGermsGiveBothContinuousActionsOnTheCoveredOpenSet
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalOrdinaryFrameRecoversItsActualReferenceOneForm
set_option maxHeartbeats 180000000

open OriginalPointwisePhysicalReadingsControlBothActionsThroughoutTheCoveredRegion

namespace KnotHolonomy.ProofExecution20261113.OriginalOneWindowThroughEveryPhysicalPointSuppliesTheActualContinuousGauge

universe u

theorem one_window_through_every_physical_point_supplies_the_actual_continuous_gauge :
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
    let M := Completion.Ambient disk
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Reads := fun (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model)
      (Y : Matrix2) (f : E.Fiber p ≃L[ℂ] E.Fiber p) => ∀ v, op Y (A v) = A (f v)
    let B₂ := Metric.ball (0 : E4) (1 / 8)
    let Z := ASDWeightedGauge.OriginalTotal E
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) {ι : Type} (j : ι → I)
      (R : ι → ℝ) (A₀ : ι → ℕ → Fin 4 → E4 → V)
      (L : ι → E4 ≃L[ℝ] E4) (t : ι → ℝ) (α : ι → E4 ≃ₜ E4) (O : ι → Set M),
      let q := fun k => proj (j k) ∘ α k
      let lifts := fun (k : ι) (K : Set M) => (α k ⁻¹' valid (j k)) ∩ q k ⁻¹' K
      (∀ k, SameOriginalChartRows S x (j k) (R k) (A₀ k)) →
      (∀ k, 0 < t k ∧ (∀ z, α k z = L k ((L k).symm (ctr (j k)) + t k • z)) ∧
        α k '' ClosedBall ⊆ Metric.ball (ctr (j k)) (R k)) →
      (∀ k, IsCompact (O k) ∧ lifts k (O k) ⊆ B₂ ∧ q k '' lifts k (O k) = O k) →
      ∀ (Y : ι → E4 → Matrix2) (g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
        let W := fun k => interior (O k)
        let X := fun k => lifts k (W k)
        let U := {p : P | ∃ k, p.val ∈ W k}
        let _Z₀ := (fun z : Z => z.proj) ⁻¹' U
        (∀ k, IsOpen (X k)) →
        (∀ k, ContDiffOn ℝ 1 (Y k) (X k) ∧
          (∀ z ∈ X k, Y k z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
          ∀ z ∈ X k, ∀ p : P, q k z = p.val →
            ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame (j k) (α k z) p A →
              Reads p A (Y k z) (g p)) →
        (∀ p : P, ∃ k, p.val ∈ interior (O k)) →
        ∃ γ : ASDWeightedGauge.ContinuousGauge E, ∀ p : P, γ.map p = g p := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs valid M Frame op Reads B₂ Z hG x ι j R A₀ L t α O q lifts
    hrows hscale hcompact Y g W X U Z₀ hopen hmatrices hcover
  obtain ⟨_, hHerm, hDet, hf, hb⟩ :=
    pointwise_physical_readings_control_both_actions_throughout_the_covered_region
      S hG x j R A₀ L t α O hrows hscale hcompact Y g hopen hmatrices
  have hall : ∀ p : P, p ∈ U := hcover
  have htotal : Z₀ = (Set.univ : Set Z) := by
    apply Set.eq_univ_of_forall
    intro z
    exact hall z.proj
  have hforward : Continuous (fun z : Z => (⟨z.proj, g z.proj z.snd⟩ : Z)) := by
    apply continuousOn_univ.mp
    rw [← htotal]
    exact hf
  have hbackward : Continuous (fun z : Z => (⟨z.proj, (g z.proj).symm z.snd⟩ : Z)) := by
    apply continuousOn_univ.mp
    rw [← htotal]
    exact hb
  let γ : ASDWeightedGauge.ContinuousGauge E := {
    map := g
    hermitian := fun p => hHerm p (hall p)
    determinant := fun p => hDet p (hall p)
    continuous := hforward
    inverse_continuous := hbackward
  }
  exact ⟨γ, fun _ => rfl⟩

private theorem checkedExpected :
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
    let M := Completion.Ambient disk
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Reads := fun (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model)
      (Y : Matrix2) (f : E.Fiber p ≃L[ℂ] E.Fiber p) => ∀ v, op Y (A v) = A (f v)
    let B₂ := Metric.ball (0 : E4) (1 / 8)
    let Z := ASDWeightedGauge.OriginalTotal E
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) {ι : Type} (j : ι → I)
      (R : ι → ℝ) (A₀ : ι → ℕ → Fin 4 → E4 → V)
      (L : ι → E4 ≃L[ℝ] E4) (t : ι → ℝ) (α : ι → E4 ≃ₜ E4) (O : ι → Set M),
      let q := fun k => proj (j k) ∘ α k
      let lifts := fun (k : ι) (K : Set M) => (α k ⁻¹' valid (j k)) ∩ q k ⁻¹' K
      (∀ k, SameOriginalChartRows S x (j k) (R k) (A₀ k)) →
      (∀ k, 0 < t k ∧ (∀ z, α k z = L k ((L k).symm (ctr (j k)) + t k • z)) ∧
        α k '' ClosedBall ⊆ Metric.ball (ctr (j k)) (R k)) →
      (∀ k, IsCompact (O k) ∧ lifts k (O k) ⊆ B₂ ∧ q k '' lifts k (O k) = O k) →
      ∀ (Y : ι → E4 → Matrix2) (g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
        let W := fun k => interior (O k)
        let X := fun k => lifts k (W k)
        let U := {p : P | ∃ k, p.val ∈ W k}
        let _Z₀ := (fun z : Z => z.proj) ⁻¹' U
        (∀ k, IsOpen (X k)) →
        (∀ k, ContDiffOn ℝ 1 (Y k) (X k) ∧
          (∀ z ∈ X k, Y k z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
          ∀ z ∈ X k, ∀ p : P, q k z = p.val →
            ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame (j k) (α k z) p A →
              Reads p A (Y k z) (g p)) →
        (∀ p : P, ∃ k, p.val ∈ interior (O k)) →
        ∃ γ : ASDWeightedGauge.ContinuousGauge E, ∀ p : P, γ.map p = g p := one_window_through_every_physical_point_supplies_the_actual_continuous_gauge.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneWindowThroughEveryPhysicalPointSuppliesTheActualContinuousGauge
