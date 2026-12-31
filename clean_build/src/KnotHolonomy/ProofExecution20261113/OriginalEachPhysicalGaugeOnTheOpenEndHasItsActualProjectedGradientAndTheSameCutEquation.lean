import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalSheetSuppliesTheFullGaugeEquationAndVelocityObservationTogether
import KnotHolonomy.ProofExecution20261113.OriginalEveryProjectedTimedPairIsOneActualThreeVelocityGradientBeforeTheChoiceOfWeights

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
open OriginalOnePhysicalSheetSuppliesTheFullGaugeEquationAndVelocityObservationTogether OriginalEveryProjectedTimedPairIsOneActualThreeVelocityGradientBeforeTheChoiceOfWeights
open KnotHolonomy.Dots.Development.SphereIntegration hiding E4
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.FullContracts20261013.FloerPerturbations (Perturbation)
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput SmoothGradientOutput)
open OriginalFullPerturbedBodyHasItsActualEnergyControl (FamilyAt actualTimedLift)
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint (SameFullPhysicalInput)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (MetricField)
open private endSlice from KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
set_option maxHeartbeats 934000000
set_option maxRecDepth 175000
set_option synthInstance.maxHeartbeats 7000000
set_option synthInstance.maxSize 7500

namespace KnotHolonomy.ProofExecution20261113.OriginalEachPhysicalGaugeOnTheOpenEndHasItsActualProjectedGradientAndTheSameCutEquation

universe u

theorem the_projected_gradient_and_all_velocities_are_read_on_one_sheet_in_the_same_classical_gauge :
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
    let read := fun (i : I) (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : P => (T a).continuousLinearMapAt ℝ ((χ a).symm z)
          (Y ((χ a).symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    ∀ (hG : S.GeometryConditions), (ν : ℝ) ≠ 0 →
    ∀ (side : Bool),
    let Z₀ := Complement (ASDGeometry.endKnot (K := Knot) side)
    let loc := endSlice S.completion side
    let U := {p : P | ∃ r : Completion.PositiveTime, ∃ y : Z₀, p = loc r y}
    let cut := fun (b : P) (θ : P → ℝ) (p : P) =>
      p ∈ complementFrameDomain E b ∧
      (∀ j, ASDConfiguration.SmoothSection E (cutColumn E b θ j)) ∧ θ =ᶠ[𝓝 p] (fun _ => 1)
    (∀ p, ∃ b θ, cut b θ p) →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A₀ : ℕ → Fin 4 → Model 4 → V)
      (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4)
      (X : Set (Model 4)) (y : Model 4) (a : P) (R' : ℝ) (A' : ℕ → Fin 4 → Model 4 → V),
      let q := proj i ∘ α
      let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      (∃ (x' : ℕ → S.Configuration) (F' : ℕ → ASDClosedGraph.TwoForm E)
        (s' : ℝ) (g' : MetricField) (A' : ℕ → Fin 4 → E4 → V)
        (D' : ℕ → Fin 4 → Fin 4 → E4 → V),
        SameFullPhysicalInput S x' F' hG i R s' g' A' D') →
      SameOriginalChartRows S x i R A₀ → SameOriginalChartRows S x (.inl a) R' A' →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' ClosedBall ⊆ Metric.ball (ctr i) R →
      ContDiff ℝ ∞ α → a ∈ U →
      IsOpen X → X ⊆ B₂ → y ∈ X → q y = a.val →
      ∀ (A : ℕ → Fin 4 → Model 4 → V),
        let e := S4StereographicMetric.basis
        (∀ n k, ContinuousOn (A n k) X) →
        (∀ᵐ z ∂(volume : Measure (Model 4)).restrict X,
          ∀ n k, A n k z = t • ∑ i : Fin 4, (L (e k)) i • A₀ n i (α z)) →
      ∀ (k l : Fin 4),
      ∃ (Z : Atom S) (θ : P → ℝ) (D : Set E4) (H : E4 → E4)
        (P₀ : E4 × (Fin 4 → V) → E4 →L[ℝ] Matrix2) (D₀ : ℝ) (Ω : Set E4)
        (r : E4 → Completion.PositiveTime) (y₀ : E4 → Z₀)
        (b : Fin 3 → E4 → ℝ) (J₀ : E4 → Matrix2 →L[ℝ] V),
        let ψ := (χ a).symm
        let O := (χ a).source ∩ (χ a) ⁻¹' D
        let ρ := fun z => loc (r z) (y₀ z)
        IsOpen D ∧ χ a a ∈ D ∧ D ⊆ (χ a).target ∧
          IsOpen O ∧ a ∈ O ∧ (∀ p ∈ O, p ∈ U ∧ cut Z.frameChart θ p) ∧
          0 ≤ D₀ ∧ H (χ a a) = y ∧ ContDiffOn ℝ ∞ H D ∧ MapsTo H D X ∧
          (∀ z ∈ D, q (H z) = (ψ z).val) ∧
          ContDiffOn ℝ ∞ P₀ (D ×ˢ Set.univ) ∧
          (∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
            (U : Set Y) (φ : Y → E4), IsOpen U → ContDiffOn ℝ ∞ φ U → MapsTo φ U D →
            ContDiffOn ℝ ∞ (H ∘ φ) U ∧
            ContDiffOn ℝ ∞ (fun p : Y × (Fin 4 → V) =>
              (P₀ (φ p.1, p.2)).comp (fderiv ℝ φ p.1)) (U ×ˢ Set.univ)) ∧
          IsOpen Ω ∧ y ∈ Ω ∧ Ω ⊆ X ∧ ρ y = a ∧ MapsTo ρ Ω O ∧
          (∀ z ∈ Ω, q z = (ρ z).val) ∧
          ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ,ℝ) ∞ r Ω ∧
          ContDiffOn ℝ ∞ (fun z => (r z).val) Ω ∧
          ContMDiffOn 𝓘(ℝ, E4) (𝓡 3) ∞ y₀ Ω ∧
          (∀ j, ContDiffOn ℝ ∞ (b j) Ω) ∧ ContDiffOn ℝ ∞ J₀ Ω ∧
        ∀ (u₀ : ℕ → E4 → SU2) (B : ℕ → E4 → Fin 4 → V),
        let Q := fun n z => (u₀ n z : Matrix2)
        (∀ n, ContDiffOn ℝ 1 (Q n) X ∧ ∀ z ∈ X, ∀ j,
          fderiv ℝ (Q n) z (e j) = Q n z * matrixRead (A n j z) -
            matrixRead (B n z j) * Q n z) →
        ∃ g : ℕ → P → SU2,
          (∀ n, ∀ z ∈ Ω, ∀ (T : Matrix2) (g₁ : SU2), T ∈ SU2 →
            (∀ w, (Matrix.toEuclideanCLM : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model)) T (restrictedFrame E Z.frameChart (ρ z) w) =
              ASDReference.endCoefficient E side (ρ z) w) →
            (g₁ : Matrix2) = (g n (ρ z) : Matrix2) * star T →
            ∀ (Q₁ : FamilyAt Knot) (V₀ : ∀ e, SmoothGradientOutput ν (Q₁ e))
              (path : Bool → ℝ → Perturbation) (a₁ : ActualCore S)
              (R₀ : EndRestrictionOutput S (coreConnection S a₁)) (W : ASDClosedGraph.TwoForm E),
              actualTimedLift S Q₁ V₀ path (coreConnection S a₁) R₀ W →
              actualAd (u₀ n z) (read i (ASDClosedGraph.selfDualPart E S.metricData.metric W) (α z) k l) =
              if hr : 1 < (r z).val then
                let B := (V₀ side).gradient (path side (r z).val) (R₀.connection side (r z) hr)
                let L := (g₁ : Matrix2)
                J₀ z (∑ j : Fin 3, b j z • (L * B.val (y₀ z)
                  (patchedConeFrame (ASDGeometry.endKnot (K := Knot) side) (ν : ℝ) 1 (y₀ z) j) * star L))
              else 0) ∧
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
  intro I C χ T ctr proj read hG hν side Z₀ loc U cut hcut
    x i R A₀ L t α X y a R' A' q B₂ hsign hi hj ht hα himage hαs ha hX hsmall hy hbase
    A e hA hae k l
  obtain ⟨xs, Fs, σs, gs, As, Ds, hs⟩ := hsign
  obtain ⟨hU, charts⟩ :=
    one_smooth_time_space_and_three_velocity_table_reads_each_projected_actual_lift_before_all_weight_choices
      S xs Fs hG i R σs gs As Ds hs side hν
  obtain ⟨_, _, project⟩ := charts a ha
  obtain ⟨b, θ, hab, hcols, hθ⟩ := hcut a
  obtain ⟨N, hNθ, hN, haN⟩ := mem_nhds_iff.mp (show {p | θ p = 1} ∈ 𝓝 a from hθ)
  let W := U ∩ (complementFrameDomain E b ∩ N)
  have hW : IsOpen W := hU.inter ((complementFrameDomain_open E b).inter hN)
  have hcutW (p : P) (hp : p ∈ W) : θ =ᶠ[𝓝 p] (fun _ => 1) :=
    Filter.eventually_of_mem (hN.mem_nhds hp.2.2) (fun _ hn => hNθ hn)
  obtain ⟨Z, D, H, P₀, D₀, Ω, d, h, J₀, hb, hD, haD, htarget, hDW, hopen, hmem, hsub,
      hD₀, hcenter, hH, hmap, hproj, hP₀, hpull, hΩ, hyΩ, hΩX, hd, hdD, hρy, hρ,
      hq, hh, hJ, solve⟩ :=
    one_chart_and_gauge_read_the_same_actual_velocities_and_every_two_form_in_the_chosen_normalization
      S hG x i R A₀ L t α ∅ X y a R' A' hi hj ht hα himage (by
        intro K _ hK
        rw [closure_empty, Set.subset_empty_iff] at hK
        subst K
        simp) hX hsmall hy hbase A hA hae b W θ hW ⟨ha, hab, haN⟩
        (fun _ hp => hp.2.1) hcols hcutW
  subst b
  have hαΩ : MapsTo α Ω (Metric.ball (ctr i) R) := by
    intro z hz
    exact himage ⟨z, Metric.mem_closedBall.mpr
      ((Metric.mem_ball.mp (hsmall (hΩX hz))).le.trans (by norm_num)), rfl⟩
  obtain ⟨r, y₀, c, hr, hrv, hy₀, hc, formula⟩ :=
    project Ω α d h hαs.contDiffOn hαΩ hd
      (fun _ hz => ⟨htarget (hdD hz), (hDW (hdD hz)).1⟩) hh k l
  refine ⟨Z, θ, D, H, P₀, D₀, Ω, r, y₀, c, J₀, ?_⟩
  intro ψ O ρ
  have he (z : E4) (hz : z ∈ Ω) : ρ z = ψ (d z) := (formula z hz).1.symm
  refine ⟨hD, haD, htarget, hopen, hmem, ?_, hD₀, hcenter, hH, hmap, hproj, hP₀, hpull,
    hΩ, hyΩ, hΩX, (he y hyΩ).trans hρy, ?_, ?_, hr, hrv, hy₀, hc, hJ, ?_⟩
  · intro p hp
    have hw := hsub hp
    exact ⟨hw.1, hw.2.1, hcols, hcutW p hw⟩
  · intro z hz
    rw [he z hz]
    exact hρ hz
  · intro z hz
    rw [he z hz]
    exact hq z hz
  intro u₀ B Q hrow
  obtain ⟨g, observe, deriv⟩ := solve u₀ B hrow
  refine ⟨g, ?_, deriv⟩
  intro n z hz T₁ g₁ hT hframe hg
  rw [he z hz] at hframe hg
  exact (formula z hz).2 Z.frameChart T₁ hT hframe (u₀ n z) (g n (ψ (d z))) g₁
    (J₀ z) hg (observe n z hz)

end KnotHolonomy.ProofExecution20261113.OriginalEachPhysicalGaugeOnTheOpenEndHasItsActualProjectedGradientAndTheSameCutEquation
