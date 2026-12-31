import KnotHolonomy.ProofExecution20261113.OriginalOneWindowThroughEveryPhysicalPointSuppliesTheActualContinuousGauge
import KnotHolonomy.ProofExecution20261113.OriginalTheTrueEscapingSlotKeepsTheVerySameGlobalActingGaugeAtBothPhysicalEnds
import KnotHolonomy.ProofExecution20261113.OriginalCountableCoreCoverHasItsCompactNormalizedOverlapFibers

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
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

open OriginalPointwisePhysicalReadingsControlBothActionsThroughoutTheCoveredRegion

open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open OriginalOneWindowThroughEveryPhysicalPointSuppliesTheActualContinuousGauge
open private physical_projection_domains from
  KnotHolonomy.ProofExecution20261113.OriginalCountableCoreCoverHasItsCompactNormalizedOverlapFibers
set_option maxHeartbeats 1950000000
set_option maxRecDepth 195000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalOneReadingOnEachIndividualWindowGivesTheSameContinuousGauge

universe u

theorem one_reading_on_each_individual_window_gives_the_same_continuous_gauge :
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
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
      (∀ p₀ : M, ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → E4 → V)
          (L₀ : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (Z : Set M) (O : Set E4) (Y : E4 → Matrix2),
        let b₀ := ctr i
        let Z₀ := (α ⁻¹' valid i) ∩ (proj i ∘ α) ⁻¹' Z
        p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O ∧
        SameOriginalChartRows S x i R A ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : E4) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : E4) 1 ⊆ Metric.ball b₀ R ∧
        (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
        (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∀ s, op (Y z) (F s) = F (g p s)) →
      ∃ γ : ASDWeightedGauge.ContinuousGauge E, (∀ p : P, γ.map p = g p) ∧
      (∀ p₀ : M, ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → E4 → V)
          (L₀ : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (Z : Set M) (O : Set E4) (Y : E4 → Matrix2),
        let b₀ := ctr i
        let Z₀ := (α ⁻¹' valid i) ∩ (proj i ∘ α) ⁻¹' Z
        p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O ∧
        SameOriginalChartRows S x i R A ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : E4) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : E4) 1 ⊆ Metric.ball b₀ R ∧
        (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
        ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∀ s, op (Y z) (F s) = F (γ.map p s)) := by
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
  intro I C χ T ctr proj obs valid M Frame op hG x g hwindows
  -- The index records a covered point, with no condition on the center.
  choose i R A L t α Z O Y hlocal using fun p : P => hwindows p.val
  let D := fun p : P => α p ⁻¹' valid (i p)
  let q := fun p : P => proj (i p) ∘ α p
  let K := fun p : P => D p ∩ q p ⁻¹' Z p
  let U := fun p : P => D p ∩ q p ⁻¹' interior (Z p)
  have hdomains : ∀ p, IsOpen (D p) ∧ ContinuousOn (q p) (D p) := by
    intro p
    obtain ⟨hu, hp⟩ := physical_projection_domains S (i p)
    have hmaps : MapsTo (α p) (D p) (valid (i p)) := fun _ hz => hz
    exact ⟨hu.preimage (α p).continuous,
      hp.comp (α p).continuous.continuousOn hmaps⟩
  have hcuts : ∀ p, IsCompact (Z p) ∧ K p ⊆ Metric.ball (0 : E4) (1/8) ∧
      q p '' K p = Z p := by
    intro p
    obtain ⟨_, hK, himage, hsub, _, _, hsmall, _⟩ := hlocal p
    have he : q p '' K p = Z p := himage
    refine ⟨?_, hsub.trans hsmall, he⟩
    rw [← he]
    exact IsCompact.image_of_continuousOn (show IsCompact (K p) from hK)
      ((hdomains p).2.mono Set.inter_subset_left)
  have hopen : ∀ p, IsOpen (U p) := by
    intro p
    obtain ⟨hd, hq⟩ := hdomains p
    exact hq.isOpen_inter_preimage hd isOpen_interior
  have hinside : ∀ p, U p ⊆ O p := by
    intro p z hz
    have hsub : K p ⊆ O p := (hlocal p).2.2.2.1
    exact hsub ⟨hz.1, show q p z ∈ Z p from interior_subset hz.2⟩
  have hrows : ∀ p, SameOriginalChartRows S x (i p) (R p) (A p) := by
    intro p
    obtain ⟨_, _, _, _, hr, _⟩ := hlocal p
    exact hr
  have hscale : ∀ p, 0 < t p ∧
      (∀ z, α p z = L p ((L p).symm (ctr (i p)) + t p • z)) ∧
      α p '' Metric.closedBall (0 : E4) 1 ⊆ Metric.ball (ctr (i p)) (R p) := by
    intro p
    obtain ⟨_, _, _, _, _, _, _, ht, ha, hb, _⟩ := hlocal p
    exact ⟨ht, ha, hb⟩
  have hcover : ∀ p : P, ∃ k, p.val ∈ interior (Z k) :=
    fun p => ⟨p, (hlocal p).1⟩
  -- Restrict only for the gluing step. StrongWithRowsAt supplies a
  -- neighborhood of each queried lift on which the constant family is C¹.
  have hglobal : ∃ γ : ASDWeightedGauge.ContinuousGauge E, ∀ p : P, γ.map p = g p := by
    refine one_window_through_every_physical_point_supplies_the_actual_continuous_gauge
      S hG x i R A L t α Z hrows hscale hcuts Y g hopen ?_ hcover
    intro k
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hs, hsu, hread⟩ := hlocal k
    refine ⟨?_, fun z hz => hsu z (hinside k hz), ?_⟩
    · intro z hz
      obtain ⟨W, hW, hzW, hc⟩ := (hs z (hinside k hz)).1
      exact ((hc 0).contDiffAt (hW.mem_nhds hzW)).contDiffWithinAt
    · intro z hz p hproj F hF
      exact hread z (hinside k hz) p hproj F hF
  obtain ⟨γ, heq⟩ := hglobal
  -- Keep the original open reading domains, including windows at axis points.
  refine ⟨γ, heq, ?_⟩
  intro p₀
  obtain ⟨j, r, B, L₀, s, β, Z₀, O₀, Y₀, hi, hk, him, hsub, hr, ho, hb,
    ht, ha, hball, hs, _, hread⟩ := hwindows p₀
  refine ⟨j, r, B, L₀, s, β, Z₀, O₀, Y₀, hi, hk, him, hsub, hr, ho, hb,
    ht, ha, hball, hs, ?_⟩
  intro z hz p hp F hF v
  rw [heq p]
  exact hread z hz p hp F hF v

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
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
      (∀ p₀ : M, ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → E4 → V)
          (L₀ : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (Z : Set M) (O : Set E4) (Y : E4 → Matrix2),
        let b₀ := ctr i
        let Z₀ := (α ⁻¹' valid i) ∩ (proj i ∘ α) ⁻¹' Z
        p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O ∧
        SameOriginalChartRows S x i R A ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : E4) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : E4) 1 ⊆ Metric.ball b₀ R ∧
        (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
        (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∀ s, op (Y z) (F s) = F (g p s)) →
      ∃ γ : ASDWeightedGauge.ContinuousGauge E, (∀ p : P, γ.map p = g p) ∧
      (∀ p₀ : M, ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → E4 → V)
          (L₀ : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (Z : Set M) (O : Set E4) (Y : E4 → Matrix2),
        let b₀ := ctr i
        let Z₀ := (α ⁻¹' valid i) ∩ (proj i ∘ α) ⁻¹' Z
        p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O ∧
        SameOriginalChartRows S x i R A ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : E4) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : E4) 1 ⊆ Metric.ball b₀ R ∧
        (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
        ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∀ s, op (Y z) (F s) = F (γ.map p s)) := one_reading_on_each_individual_window_gives_the_same_continuous_gauge.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneReadingOnEachIndividualWindowGivesTheSameContinuousGauge
