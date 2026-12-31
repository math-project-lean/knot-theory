import KnotHolonomy.ProofExecution20261113.OriginalOnEachInjectivePhysicalWindowTheActualGaugeAndAllCutColumnVelocitiesHaveOneClassicalReading
import KnotHolonomy.ProofExecution20261113.OriginalTheTrueTwoFormOnBothPhysicalChartsIsOneSmoothGaugeObservationOfTheActualAtom
import KnotHolonomy.ProofExecution20261113.OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V E4)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalRegularSourceReadsRecoverTheActualSmoothOrdinaryFrameChange

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame OriginalTheSameTransportedGaugeOnTheCurveReadsThePhysicalReferenceAndTheActualPerturbationTogether
set_option synthInstance.maxHeartbeats 1750000
set_option maxHeartbeats 59000000
set_option maxRecDepth 58000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheSmoothChangeOnAnOrdinaryPatchCarriesTheSamePhysicalReadingsToTheActualLoopVelocity
set_option maxHeartbeats 76000000
open OriginalThePhysicalVelocityInOneOrdinaryPatchGivesTheLoopOperatorAtEveryLiftedDerivative OriginalEveryContinuousLiftVelocityHasItsExactReferenceOnOnePhysicalInverseWindow
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open scoped Classical
set_option maxHeartbeats 125000000
set_option maxRecDepth 69000

open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalTheSamePhysicalVelocityApproximatesAllCutColumnsUniformlyInOneOrdinaryPatch

open OriginalOneSheetOfThePhysicalGaugeHasAnActualFiberActionInEveryCompatibleReadingAndTheSameAtomFrame OriginalEveryPhysicalLiftIntoThePrescribedFrameHasTheSameClassicalEquationWithTheTrueCutColumnLimit OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
set_option maxHeartbeats 577000000
set_option maxRecDepth 146000
set_option synthInstance.maxHeartbeats 4800000
open OriginalOnEachInjectivePhysicalWindowTheActualGaugeAndAllCutColumnVelocitiesHaveOneClassicalReading OriginalTheTrueTwoFormOnBothPhysicalChartsIsOneSmoothGaugeObservationOfTheActualAtom
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)
open scoped Classical
set_option maxHeartbeats 579000000
set_option maxRecDepth 136000
set_option synthInstance.maxHeartbeats 5400000

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalLiftGivesTheActualLoopEquationAndTheSameGaugeReadingAtEverySupportingPoint

universe u

private theorem restrict_normalized_rows
    (X U : Set (Model 4)) (hUX : U ⊆ X)
    (A A₀ : ℕ → Fin 4 → Model 4 → V)
    (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4) :
    let e := S4StereographicMetric.basis
    (∀ n k, ContinuousOn (A n k) X) →
    (∀ᵐ z ∂(volume : Measure (Model 4)).restrict X,
      ∀ n k, A n k z = t • ∑ i : Fin 4, (L (e k)) i • A₀ n i (α z)) →
    (∀ n k, ContinuousOn (A n k) U) ∧
    (∀ᵐ z ∂(volume : Measure (Model 4)).restrict U,
      ∀ n k, A n k z = t • ∑ i : Fin 4, (L (e k)) i • A₀ n i (α z)) := by
  intro e hcontinuous hrows
  exact ⟨fun n k => (hcontinuous n k).mono hUX,
    ae_restrict_of_ae_restrict_of_subset hUX hrows⟩

private theorem restrict_classical_gauge
    (X U : Set E4) (hUX : U ⊆ X)
    (A : ℕ → Fin 4 → Model 4 → V)
    (u₀ : ℕ → E4 → SU2) (B : ℕ → E4 → Fin 4 → V) :
    let e := S4StereographicMetric.basis
    let Q := fun n z => (u₀ n z : Matrix2)
    (∀ n, ContDiffOn ℝ 1 (Q n) X ∧ ∀ z ∈ X, ∀ j,
      fderiv ℝ (Q n) z (e j) = Q n z * matrixRead (A n j z) -
        matrixRead (B n z j) * Q n z) →
    ∀ n, ContDiffOn ℝ 1 (Q n) U ∧ ∀ z ∈ U, ∀ j,
      fderiv ℝ (Q n) z (e j) = Q n z * matrixRead (A n j z) -
        matrixRead (B n z j) * Q n z := by
  intro e Q hgauge n
  obtain ⟨hsmooth, heq⟩ := hgauge n
  exact ⟨hsmooth.mono hUX, fun z hz => heq z (hUX hz)⟩

private theorem velocity_along_the_chosen_cores
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientCharts
    let E := S.bundle
    let P := ASDGeometry.Complement G
    ∀ (Z : Atom S) (θ : P → ℝ) (p : P) (w : TangentSpace (𝓡 4) p)
      (x : S.Configuration) (M₀ : Matrix2) (C : ℝ)
      (b : ℕ → ActualCore S) (A₁ : ℕ → ASDConfiguration.SmoothSU2Connection E),
      (∀ m, (A₁ m).val.val = coreConnection S (b m)) →
      Tendsto (fun m => dist (actualCoreOf S (b m)) x) atTop (𝓝 0) →
      (∀ (c : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection E),
        A.val.val = coreConnection S c →
        ‖cutColumnMatrix E Z.frameChart θ A p w - M₀‖ ≤
          C * dist (actualCoreOf S c) x) →
      (∀ (c : ℕ → ActualCore S) (A : ℕ → ASDConfiguration.SmoothSU2Connection E),
        (∀ m, (A m).val.val = coreConnection S (c m)) →
        Tendsto (fun m => dist (actualCoreOf S (c m)) x) atTop (𝓝 0) →
        let F := fun m => cutColumnMatrix E Z.frameChart θ (A m) p w
        Tendsto F atTop (𝓝 M₀) ∧ limUnder atTop F = M₀) →
      let F := fun m => cutColumnMatrix E Z.frameChart θ (A₁ m) p w
      (∀ m, ‖F m - M₀‖ ≤ C * dist (actualCoreOf S (b m)) x) ∧
      Tendsto F atTop (𝓝 M₀) ∧ limUnder atTop F = M₀ := by
  intro G
  let := G.ambientCharts
  intro E P Z θ p w x M₀ C b A₁ hcore hdist hbound hlimit
  refine ⟨?_, hlimit b A₁ hcore hdist⟩
  intro m
  exact hbound (b m) (A₁ m) (hcore m)

private theorem single_gauge_in_the_same_frame
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let P := ASDGeometry.Complement G
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ (Z : Atom S) (U : Set E4) (q : E4 → Completion.Ambient disk)
      (eval : E4 → ASDAdjoint.Section E → V)
      (u₀ : ℕ → E4 → SU2) (g : ℕ → P → SU2),
      let R₀ := restrictedFrame E Z.frameChart
      let Frame := fun (z : E4) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
        ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
          ASDAdjoint.AdjointFiber.toEnd SU2Model (eval z γ) (F v) =
            F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
      (∀ z ∈ U, ∀ p : P, q z = p.val → ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
        Frame z p F →
        let D := op.symm ((F.symm.trans (R₀ p)).toContinuousLinearEquiv.toContinuousLinearMap)
        D * star D = 1 ∧ star D * D = 1 ∧
        ∀ n, (g n p : Matrix2) = D * (u₀ n z : Matrix2) * star D) →
      ∀ n, ∀ z ∈ U, ∀ p : P, q z = p.val → ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
        Frame z p F →
        let D := op.symm ((F.symm.trans (R₀ p)).toContinuousLinearEquiv.toContinuousLinearMap)
        D * star D = 1 ∧ star D * D = 1 ∧
        (g n p : Matrix2) = D * (u₀ n z : Matrix2) * star D := by
  intro G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E P op Z U q eval u₀ g R₀ Frame hall n z hz p hq F hF
  obtain ⟨hleft, hright, heq⟩ := hall z hz p hq F hF
  exact ⟨hleft, hright, heq n⟩

theorem on_the_same_injective_lift_the_physical_rows_give_the_velocity_limit_and_the_actual_gauged_atom_reading :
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
    let read := fun (i : I) (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : P => (T a).continuousLinearMapAt ℝ ((χ a).symm z)
          (Y ((χ a).symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A₀ : ℕ → Fin 4 → Model 4 → V)
      (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4)
      (O : Set M) (X : Set (Model 4)) (y : Model 4) (a : P) (R' : ℝ) (A' : ℕ → Fin 4 → Model 4 → V),
      let q := proj i ∘ α
      let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      let lifts := fun K : Set M => (α ⁻¹' valid i) ∩ q ⁻¹' K
      SameOriginalChartRows S x i R A₀ → SameOriginalChartRows S x (.inl a) R' A' →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' ClosedBall ⊆ Metric.ball (ctr i) R →
      (∀ K : Set M, IsCompact K → K ⊆ closure O →
        lifts K ⊆ B₂ ∧ q '' lifts K = K) →
      IsOpen X → X ⊆ B₂ → y ∈ X → q y = a.val →
      ∀ (A : ℕ → Fin 4 → Model 4 → V),
        let e := S4StereographicMetric.basis
        (∀ n k, ContinuousOn (A n k) X) →
        (∀ᵐ z ∂(volume : Measure (Model 4)).restrict X,
          ∀ n k, A n k z = t • ∑ i : Fin 4, (L (e k)) i • A₀ n i (α z)) →
    ∀ (Z : Atom S) (W : Set P) (θ : P → ℝ),
    IsOpen W → a ∈ W → W ⊆ complementFrameDomain E Z.frameChart →
    (∀ j, ASDConfiguration.SmoothSection E (cutColumn E Z.frameChart θ j)) →
    (∀ p ∈ W, θ =ᶠ[𝓝 p] (fun _ => 1)) →
        ∀ (u₀ : ℕ → E4 → SU2) (B : ℕ → E4 → Fin 4 → V),
        let Q := fun n z => (u₀ n z : Matrix2)
        (∀ n, ContDiffOn ℝ 1 (Q n) X ∧ ∀ z ∈ X, ∀ j,
          fderiv ℝ (Q n) z (e j) = Q n z * matrixRead (A n j z) -
            matrixRead (B n z j) * Q n z) →
    ∀ (b : ℕ → ℕ → ActualCore S) (A₁ : ℕ → ℕ → ASDConfiguration.SmoothSU2Connection E),
      (∀ n m, (A₁ n m).val.val = coreConnection S (b n m)) →
      (∀ n, Tendsto (fun m => dist (actualCoreOf S (b n m)) (x n)) atTop (𝓝 0)) →
      ∃ (D : Set E4) (H : E4 → E4) (P₀ : E4 × (Fin 4 → V) → E4 →L[ℝ] Matrix2)
        (D₀ : ℝ) (g : ℕ → P → SU2),
        let ψ := (χ a).symm
        IsOpen D ∧ χ a a ∈ D ∧ D ⊆ (χ a).target ∧ MapsTo ψ D W ∧
          IsOpen ((χ a).source ∩ (χ a) ⁻¹' D) ∧ a ∈ (χ a).source ∩ (χ a) ⁻¹' D ∧
          (χ a).source ∩ (χ a) ⁻¹' D ⊆ W ∧
          0 ≤ D₀ ∧ H (χ a a) = y ∧ ContDiffOn ℝ ∞ H D ∧ MapsTo H D X ∧
          (∀ z ∈ D, q (H z) = (ψ z).val) ∧
          ContDiffOn ℝ ∞ P₀ (D ×ˢ Set.univ) ∧
          (∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
            (U : Set Y) (φ : Y → E4), IsOpen U → ContDiffOn ℝ ∞ φ U → MapsTo φ U D →
            ContDiffOn ℝ ∞ (H ∘ φ) U ∧
            ContDiffOn ℝ ∞ (fun p : Y × (Fin 4 → V) =>
              (P₀ (φ p.1, p.2)).comp (fderiv ℝ φ p.1)) (U ×ˢ Set.univ)) ∧
        (let G₀ := fun n z => (g n (ψ z) : Matrix2)
        ∀ n, ∀ z ∈ D, DifferentiableAt ℝ (G₀ n) z ∧
        ∀ v : E4,
          let p := ψ z
          let u := mfderiv 𝓘(ℝ, E4) (𝓡 4) ψ z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
          ∃ M₀ : Matrix2,
            fderiv ℝ (G₀ n) z v = G₀ n z * M₀ - P₀ (z, B n (H z)) v * G₀ n z ∧
            let F := fun m => cutColumnMatrix E Z.frameChart θ (A₁ n m) p u
            (∀ m, ‖F m - M₀‖ ≤ D₀ * (∑ j : Fin 4, ‖v j‖) *
              dist (actualCoreOf S (b n m)) (x n)) ∧
            Tendsto F atTop (𝓝 M₀) ∧ limUnder atTop F = M₀) ∧
        (a ∈ tsupport Z.ζ →
        ∃ (Ω : Set E4) (ρ : E4 → P)
          (v : ∀ z, Fin 4 → TangentSpace (𝓡 4) (ρ z)) (J₀ : E4 → Matrix2 →L[ℝ] V),
          let U₀ := normalizedActualAdjointFrame E Z.frameChart
          IsOpen Ω ∧ y ∈ Ω ∧ Ω ⊆ X ∧ ρ y = a ∧
          MapsTo ρ Ω W ∧ (∀ z ∈ Ω, q z = (ρ z).val) ∧
          ContDiffOn ℝ ∞ J₀ Ω ∧
          ContDiffOn ℝ ∞ (fun z => χ Z.baseChart (ρ z)) Ω ∧
          ContDiffOn ℝ ∞ (fun z => Z.ζ (ρ z)) Ω ∧
          (∀ k l, ContDiffOn ℝ ∞ (fun z => Z.η (ρ z) ![v z k, v z l]) Ω) ∧
          ∀ n, ∀ z ∈ Ω, ∀ (Y : ASDClosedGraph.TwoForm E) (k l : Fin 4),
            J₀ z ((g n (ρ z) : Matrix2) * matrixRead (U₀ (ρ z) (Y (ρ z) ![v z k, v z l])) *
              (((g n (ρ z))⁻¹ : SU2) : Matrix2)) = actualAd (u₀ n z) (read i Y (α z) k l)) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs read valid M hG x i R A₀ L t α O X y a R' A'
    q B₂ lifts hi hj ht hα himage hlifts hX hsmall hy hbase
    A e hA hae Z W θ hW ha hdomain hcols hone
    u₀ B Q hgauge b A₁ hcore hdist
  obtain ⟨U, hU, hyU, hUX, hinj, _, hatoms⟩ :=
    the_actual_gauged_two_form_reading_on_either_physical_sheet_is_the_same_fixed_smooth_observation_on_all_tangent_pairs
      S hG x i R A₀ L t α O X y a R' A' hi hj ht hα himage hlifts hX hsmall hy hbase
  have hsmallU : U ⊆ B₂ := hUX.trans hsmall
  obtain ⟨hAU, haeU⟩ :=
    restrict_normalized_rows X U hUX A A₀ L t α hA hae
  have hgaugeU := restrict_classical_gauge X U hUX A u₀ B hgauge
  obtain ⟨D, H, P₀, D₀, hD, haD, htarget, hDW, hopen, hmem, hsub,
      hD₀, hcenter, hH, hmap, hproj, hP₀, hpull, solve⟩ :=
    one_local_coulomb_gauge_supplies_the_actual_normalized_action_and_the_same_unapproximated_and_limit_equations
      S hG x i R A₀ L t α O U y a R' A' hi hj ht hα himage hlifts
      hU hsmallU hinj hyU hbase A hAU haeU Z W θ hW ha hdomain hcols hone
  obtain ⟨g, hframe, hvelocity⟩ := solve u₀ B hgaugeU
  have hmapX : MapsTo H D X := fun _ hz => hUX (hmap hz)
  refine ⟨D, H, P₀, D₀, g, hD, haD, htarget, hDW, hopen, hmem, hsub,
    hD₀, hcenter, hH, hmapX, hproj, hP₀, hpull, ?_, ?_⟩
  · intro G₀ n z hz
    obtain ⟨hdiff, hequation⟩ := hvelocity n z hz
    refine ⟨hdiff, ?_⟩
    intro v p w
    obtain ⟨M₀, heq, hbound, hlimit⟩ := hequation v
    refine ⟨M₀, heq, ?_⟩
    exact velocity_along_the_chosen_cores S Z θ p w (x n) M₀
      (D₀ * (∑ j : Fin 4, ‖v j‖)) (b n) (A₁ n) (hcore n) (hdist n) hbound hlimit
  · intro hsupport
    obtain ⟨Ω, ρ, v, J₀, hΩ, hyΩ, hΩU, hρy, hρW, hqρ,
        hJ, hχ, hζ, hη, observe⟩ :=
      hatoms Z W hW ha hdomain hsupport
    have hΩX : Ω ⊆ X := hΩU.trans hUX
    refine ⟨Ω, ρ, v, J₀, hΩ, hyΩ, hΩX, hρy, hρW, hqρ, hJ, hχ, hζ, hη, ?_⟩
    intro n
    exact observe (u₀ n) (g n)
      (single_gauge_in_the_same_frame S Z U q (fun z γ => obs i γ (α z)) u₀ g hframe n)

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalLiftGivesTheActualLoopEquationAndTheSameGaugeReadingAtEverySupportingPoint
