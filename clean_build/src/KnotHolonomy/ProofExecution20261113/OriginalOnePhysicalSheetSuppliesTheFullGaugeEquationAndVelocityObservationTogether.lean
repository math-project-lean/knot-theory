import KnotHolonomy.ProofExecution20261113.OriginalTheTrueVelocityExpansionOnBothKindsOfPhysicalChartsUsesOneSmoothObservation
import KnotHolonomy.ProofExecution20261113.OriginalOnEachInjectivePhysicalWindowTheActualGaugeAndAllCutColumnVelocitiesHaveOneClassicalReading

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

open OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd the_original_adjoint_rows_read_the_same_unitary_matrix)
open private inverse_change_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame
set_option maxHeartbeats 234000000
set_option maxRecDepth 92000
set_option synthInstance.maxHeartbeats 2900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open OriginalThePhysicalGaugeReadingOfEveryAdjointValueIsOneSmoothLinearObservationOfTheNormalizedAtom OriginalTheSameInjectiveSheetSuppliesTheActualFrameAndSmoothCoefficientsOnOneSupportedNeighborhood
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open PhysicalTangentMetric PhysicalTangent
set_option maxHeartbeats 499000000
set_option maxRecDepth 118000
set_option synthInstance.maxHeartbeats 4400000
open OriginalBothPhysicalChartTypesSupplyTheActualTangentsAndSmoothAtomValuesForEveryTwoFormRead OriginalOneObservationOnTheActualPhysicalSheetRecoversEveryGaugedFormInItsGenuineFrame OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)
open scoped Classical
set_option maxHeartbeats 579000000
set_option maxRecDepth 147000
open OriginalTheTrueVelocityExpansionOnBothKindsOfPhysicalChartsUsesOneSmoothObservation OriginalOnEachInjectivePhysicalWindowTheActualGaugeAndAllCutColumnVelocitiesHaveOneClassicalReading
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
set_option maxRecDepth 150000
set_option synthInstance.maxHeartbeats 5400000
set_option maxHeartbeats 761000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalSheetSuppliesTheFullGaugeEquationAndVelocityObservationTogether

universe u

theorem one_chart_and_gauge_read_the_same_actual_velocities_and_every_two_form_in_the_chosen_normalization :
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
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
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
    ∀ (b : P) (W : Set P) (θ : P → ℝ),
    IsOpen W → a ∈ W → W ⊆ complementFrameDomain E b →
    (∀ j, ASDConfiguration.SmoothSection E (cutColumn E b θ j)) →
    (∀ p ∈ W, θ =ᶠ[𝓝 p] (fun _ => 1)) →
      ∃ (Z : Atom S) (D : Set E4) (H : E4 → E4) (P₀ : E4 × (Fin 4 → V) → E4 →L[ℝ] Matrix2)
        (D₀ : ℝ) (Ω : Set E4) (d : E4 → E4)
        (h : Fin 4 → Fin 4 → E4 → ℝ) (J₀ : E4 → Matrix2 →L[ℝ] V),
        let ψ := (χ a).symm
        let ρ := fun z => ψ (d z)
        let v := fun (z : E4) (k : Fin 4) => ∑ j, h k j z • (chartFrame a (d z) j : E4)
        let U₀ := normalizedActualAdjointFrame E b
        Z.frameChart = b ∧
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
          IsOpen Ω ∧ y ∈ Ω ∧ Ω ⊆ X ∧ ContDiffOn ℝ ∞ d Ω ∧ MapsTo d Ω D ∧
          ρ y = a ∧ MapsTo ρ Ω ((χ a).source ∩ (χ a) ⁻¹' D) ∧
          (∀ z ∈ Ω, q z = (ρ z).val) ∧
          (∀ k j, ContDiffOn ℝ ∞ (h k j) Ω) ∧ ContDiffOn ℝ ∞ J₀ Ω ∧
        ∀ (u₀ : ℕ → E4 → SU2) (B : ℕ → E4 → Fin 4 → V),
        let Q := fun n z => (u₀ n z : Matrix2)
        (∀ n, ContDiffOn ℝ 1 (Q n) X ∧ ∀ z ∈ X, ∀ j,
          fderiv ℝ (Q n) z (e j) = Q n z * matrixRead (A n j z) -
            matrixRead (B n z j) * Q n z) →
        ∃ g : ℕ → P → SU2,
          (∀ n, ∀ z ∈ Ω, ∀ (Y : ASDClosedGraph.TwoForm E) (k l : Fin 4),
             J₀ z ((g n (ρ z) : Matrix2) * matrixRead (U₀ (ρ z) (Y (ρ z) ![v z k, v z l])) *
               star (g n (ρ z) : Matrix2)) = actualAd (u₀ n z) (read i Y (α z) k l)) ∧
        let G₀ := fun n z => (g n (ψ z) : Matrix2)
        ∀ n, ∀ z ∈ D, DifferentiableAt ℝ (G₀ n) z ∧
        ∀ v : E4,
          let p := ψ z
          let u := mfderiv 𝓘(ℝ, E4) (𝓡 4) ψ z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
          ∃ M₀ : Matrix2,
            fderiv ℝ (G₀ n) z v = G₀ n z * M₀ - P₀ (z, B n (H z)) v * G₀ n z ∧
            (∀ (b : ActualCore S) (A₁ : ASDConfiguration.SmoothSU2Connection E),
              A₁.val.val = coreConnection S b →
              ‖cutColumnMatrix E Z.frameChart θ A₁ p u - M₀‖ ≤
                D₀ * (∑ j : Fin 4, ‖v j‖) * dist (actualCoreOf S b) (x n)) ∧
            ∀ (b : ℕ → ActualCore S) (A₁ : ℕ → ASDConfiguration.SmoothSU2Connection E),
              (∀ m, (A₁ m).val.val = coreConnection S (b m)) →
              Tendsto (fun m => dist (actualCoreOf S (b m)) (x n)) atTop (𝓝 0) →
              let F := fun m => cutColumnMatrix E Z.frameChart θ (A₁ m) p u
              Tendsto F atTop (𝓝 M₀) ∧ limUnder atTop F = M₀ := by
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
  intro I C χ T ctr proj obs read valid M Frame hG x i R A₀ L t α O X y a R' A'
    q B₂ lifts hi hj ht hα himage hlifts hX hsmall hy hbase
    A e hA hae b W θ hW ha hdomain hcols hone
  obtain ⟨U, hU, hyU, hUX, hinj, prepare⟩ :=
    every_physical_sheet_reads_all_gauged_pairs_from_the_same_smooth_velocity_expansion
      S hG x i R A₀ L t α O X y a R' A' hi hj ht hα himage hlifts hX hsmall hy hbase
  obtain ⟨Z, Ω, d, h, J₀, hb, hΩ, hyΩ, hΩU, hd, hdt, hρy, _, hq, hc, hJ, observe⟩ :=
    prepare b W hW ha hdomain
  subst b
  have haeU : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict U,
      ∀ n k, A n k z = t • ∑ j : Fin 4, (L (e k)) j • A₀ n j (α z) :=
    ae_mono (Measure.restrict_mono hUX le_rfl) hae
  obtain ⟨D, H, P₀, D₀, hD, haD, htarget, hDW, hopen, hmem, hsub,
      hD₀, hcenter, hH, hmap, hproj, hP₀, hpull, solve⟩ :=
    one_local_coulomb_gauge_supplies_the_actual_normalized_action_and_the_same_unapproximated_and_limit_equations
      S hG x i R A₀ L t α O U y a R' A' hi hj ht hα himage hlifts
      hU (hUX.trans hsmall) hinj hyU hbase A (fun n k => (hA n k).mono hUX) haeU
      Z W θ hW ha hdomain hcols hone
  let Ω₁ := Ω ∩ d ⁻¹' D
  have hΩ₁ : IsOpen Ω₁ := hd.continuousOn.isOpen_inter_preimage hΩ hD
  have hdy : d y = χ a a :=
    ((χ a).right_inv (hdt hyΩ)).symm.trans (congrArg (fun p => χ a p) hρy)
  have hy₁ : y ∈ Ω₁ := ⟨hyΩ, show d y ∈ D by rw [hdy]; exact haD⟩
  have h₁ : Ω₁ ⊆ Ω := fun _ hz => hz.1
  have hdD : MapsTo d Ω₁ D := fun _ hz => hz.2
  have hρ : MapsTo (fun z => (χ a).symm (d z)) Ω₁ ((χ a).source ∩ (χ a) ⁻¹' D) := by
    intro z hz
    refine ⟨(χ a).map_target (hdt hz.1), ?_⟩
    change χ a ((χ a).symm (d z)) ∈ D
    rw [(χ a).right_inv (hdt hz.1)]
    exact hdD hz
  refine ⟨Z, D, H, P₀, D₀, Ω₁, d, h, J₀, rfl, hD, haD, htarget, hDW, hopen, hmem, hsub,
    hD₀, hcenter, hH, (fun _ hz => hUX (hmap hz)), hproj, hP₀, hpull,
    hΩ₁, hy₁, h₁.trans (hΩU.trans hUX), hd.mono h₁, hdD, hρy, hρ,
    (fun z hz => hq z (h₁ hz)), (fun k j => (hc k j).mono h₁), hJ.mono h₁, ?_⟩
  intro u₀ B Q hrow
  obtain ⟨g, hframe, hderiv⟩ := solve u₀ B (fun n =>
    ⟨(hrow n).1.mono hUX, fun z hz => (hrow n).2 z (hUX hz)⟩)
  refine ⟨g, ?_, hderiv⟩
  intro n z hz Y k l
  exact observe (u₀ n) (g n) (by
    intro w hw p he F hF
    obtain ⟨hl, hr, hg⟩ := hframe w hw p he F hF
    exact ⟨hl, hr, hg n⟩) z (h₁ hz) Y k l

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalSheetSuppliesTheFullGaugeEquationAndVelocityObservationTogether
