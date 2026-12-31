import KnotHolonomy.ProofExecution20261113.OriginalEveryTimedSeriesAndItsFinalTranslatedBoundsReturnAtOnceToTheActualMovingGauge
import KnotHolonomy.ProofExecution20261113.OriginalOneTimeColumnIsEnoughForArbitraryActualPhysicalSamplesBeforeTheWeightsAreChosen
import KnotHolonomy.ProofExecution20261113.OriginalAllFiniteCoversAndMarkedLiftsWithTheSameProjectionInputsUseOnePriorTimeCostTable
import KnotHolonomy.ProofExecution20261113.OriginalEveryPostExtractionGaugeAdmitsAllThePriorWindowsAtTheSamePointWithTheFullPhysicalEquationAndTrueActions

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
open OriginalEachPhysicalGaugeOnTheOpenEndHasItsActualProjectedGradientAndTheSameCutEquation OriginalTheTwoTrueProfilesOfEachTimedAtomHaveAllBoundsOnOneNeighborhoodInAClosedSlab
open KnotHolonomy.FullContracts20261013.FloerPerturbations (WeightedFamily IntrinsicGenerator)
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
set_option maxHeartbeats 1210000000
set_option maxRecDepth 186000
set_option synthInstance.maxHeartbeats 8400000
set_option synthInstance.maxSize 8000
open OriginalAllActualEndGaugesHaveOneLocalTimeEstimateForEveryMarkedPhysicalLift
open KnotHolonomy.Dots.Development.SingularAnalysis
set_option maxHeartbeats 1210000000
set_option maxRecDepth 185000
open OriginalEveryPhysicalTimedSingletonHasBothRequiredOrdersIncludingAtTheAxisAndCut OriginalAnArbitraryAllowedTimeFamilyHasOnePriorColumnForItsWholeActualSeriesAndDerivative

open OriginalEveryTimedSeriesAndItsFinalTranslatedBoundsReturnAtOnceToTheActualMovingGauge OriginalOneTimeColumnIsEnoughForArbitraryActualPhysicalSamplesBeforeTheWeightsAreChosen OriginalAllFiniteCoversAndMarkedLiftsWithTheSameProjectionInputsUseOnePriorTimeCostTable OriginalEveryPostExtractionGaugeAdmitsAllThePriorWindowsAtTheSamePointWithTheFullPhysicalEquationAndTrueActions
set_option maxHeartbeats 1450000000
set_option maxRecDepth 207000
set_option synthInstance.maxHeartbeats 9400000
set_option synthInstance.maxSize 9200

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePriorTableReturnsEveryActualTimedLimitInAllSubsequentGaugesOfTheSamePhysicalAtlas

universe u

theorem the_same_prior_time_columns_suffice_for_every_moving_window_and_the_final_translates :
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
    let M := Completion.Ambient disk
    let Z := fun s => Complement (ASDGeometry.endKnot (K := Knot) s)
    let loc := fun s => endSlice S.completion s
    ∀ (time : M → Bool × ℝ) (H : ℕ → Set M) (P₀ : FamilyAt Knot)
      (cut bump : Bool → ℝ → ℝ),
    (∀ s r, ∀ y : Z s, time (loc s r y).val = (s, r.val)) →
    (∀ i, IsClosed (H i) ∧ ∀ p ∈ H i,
        ∃ (s : Bool) (r : Completion.PositiveTime) (y : Z s),
          1 ≤ r.val ∧ p = (loc s r y).val) →
    (∀ s i, ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < 1 ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ →
      ((P₀ s).generator i).disk_density.density z = 0) →
    (∀ s, ContDiff ℝ ∞ (cut s) ∧ ContDiff ℝ ∞ (bump s) ∧
      ∀ t ≤ 1, cut s t = 0 ∧ bump s t = 0) →
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let witness := fun (i : I) (R : ℝ) =>
      ∃ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (s : ℝ) (g : MetricField) (A : ℕ → Fin 4 → E4 → V)
        (D : ℕ → Fin 4 → Fin 4 → E4 → V),
        SameFullPhysicalInput S x F hG i R s g A D ∧ SameOriginalChartRows S x i R A
    (∀ K : Set M, IsCompact K →
      ∃ C₀ : Set M, IsCompact C₀ ∧ K ⊆ C₀ ∧
        ∀ (e : Bool) (r : Completion.PositiveTime) (y : Z e),
        1 ≤ r.val → (loc e r y).val ∈ K →
        ∀ᶠ t in 𝓝 r, ∀ y' : Z e, (loc e t y').val ∈ C₀) →
    ∀ old : ℕ → ℕ → ℝ≥0,
    ∃ cost : ℕ → ℕ → ℝ≥0,
      (∀ a : ℕ, ∃ b : ℕ, ∀ h, cost h b = old h a) ∧
    ∀ (Q : FamilyAt Knot) (grad : ∀ s, SmoothGradientOutput ν (Q s))
      (c : ℕ → ℝ) (u v : Bool → ℕ → ℝ),
      (∀ s, (Q s).generator = (P₀ s).generator) →
      (∀ b, Summable (fun h => ‖c h‖ * (cost h b : ℝ))) →
      (∀ s h, |u s h| ≤ 1 ∧ |v s h| ≤ 1) →
    let weight := fun h (z : M) =>
      let e := (time z).1
      let τ := (time z).2
      cut e τ * u e h + bump e τ * v e h
    ∀ (x : ℕ → S.Configuration) (s : ℕ → ℕ)
      (w : ℕ → ℕ → ActualCore S)
      (R₁ : ∀ n m, EndRestrictionOutput S (coreConnection S (w n m)))
      (Y : ℕ → ℕ → ℕ → ASDClosedGraph.TwoForm E)
      (W : ℕ → ℕ → ASDClosedGraph.TwoForm E),
      (∀ i : I, ∃ R A, SameOriginalChartRows S x i R A) →
      (∀ n, Tendsto (fun m => dist (actualCoreOf S (w n m)) (x (s n))) atTop (𝓝 0)) →
      (∀ n m, ∃ A₁ : ASDConfiguration.SmoothSU2Connection E,
        A₁.val.val = coreConnection S (w n m)) →
      (∀ n m h, actualTimedLift S Q grad (fun e _ => lp.single 1 h ((Q e).weight h))
        (coreConnection S (w n m)) (R₁ n m) (Y n m h)) →
    let good := fun (i : I) (R : ℝ) (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4)
      (A : ℕ → Fin 4 → E4 → V) =>
      SameOriginalChartRows S x i R A ∧ 0 < t ∧
      (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧ α '' ClosedBall ⊆ Metric.ball (ctr i) R
    let B₂ := Metric.ball (0 : E4) (1 / 8 : ℝ)
    let e := S4StereographicMetric.basis
    let correct := fun (D : Set E4) (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4)
      (A : ℕ → Fin 4 → E4 → V) (n : ℕ) (a : Fin 4 → E4 → V)
      (u : E4 → SU2) (b : E4 → Fin 4 → V) =>
      let U := fun z => (u z : Matrix2)
      (∀ k, ContinuousOn (a k) D) ∧
      (∀ᵐ z ∂(volume : Measure E4).restrict D,
        ∀ k, a k z = t • ∑ d : Fin 4, (L (e k)) d • A (s n) d (α z)) ∧
      ContDiffOn ℝ 1 U D ∧
      ∀ z ∈ D, ∀ k, fderiv ℝ U z (e k) =
        U z * matrixRead (a k z) - matrixRead (b z k) * U z
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    (∀ n (i : I) (R : ℝ) (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4)
      (A₀ : ℕ → Fin 4 → E4 → V) (D : Set E4) (A : Fin 4 → E4 → V)
      (U : E4 → SU2) (B : E4 → Fin 4 → V),
      witness i R → good i R L t α A₀ → ContDiff ℝ ∞ α →
      IsOpen D → D ⊆ B₂ → correct D L t α A₀ n A U B →
      ∀ (k l : Fin 4), ∀ z ∈ D,
        let val := fun T₁ => actualAd (U z) (read i (plus T₁) (α z) k l)
        let a := proj i (α z)
        let row := fun m h => weight h a • val (Y n m h)
        (∀ m h, a ∉ H h → row m h = 0) ∧
        (∃ d : ℕ → ℝ, Summable d ∧ ∀ m h, ‖c h • row m h‖ ≤ d h) ∧
        ∀ m, HasSum (fun h => c h • row m h) (val (W n m))) →
    let power : Fin 4 → ℝ := ![1/4,7/12,11/12,1]
    ∀ (index : Fin 4) (flag : Bool),
    let p := power index
    let nextStep := flag = true
    let control := fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (W : Set (Model 4)) (L : ℝ) (f : Model 4 → F) =>
        (∀ x ∈ W, ‖f x‖ ≤ L) ∧
        (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
          ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    let diff₁ := fun (f : E4 → V) (x y h : E4) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third := fun (K : Set E4) (C : ℝ) (f : E4 → V) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : E4, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff₁ f (x+v) (y+v) h - diff₁ f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    let ctl := fun (U : Set E4) (L : ℝ) (g : E4 → V) =>
      (∀ x ∈ U, ‖g x‖ ≤ L) ∧
      (∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ L * dist x y ^ (1 : ℝ)) ∧
      (∀ x ∈ U, HasFDerivAt g (fderiv ℝ g x) x ∧ ‖fderiv ℝ g x‖ ≤ L) ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ L * dist x y ^ (1 : ℝ)
    let diff := fun (u : E4 → V) (x y h : E4) =>
      (u (x + h) - u x) - (u (y + h) - u y)
    let packet := fun (U : Set E4) (f : ℕ → E4 → V) =>
      (∃ L : ℝ, 0 < L ∧ ∀ n, ctl U L (f n)) ∧
      ∃ (u : ℕ → ℕ → E4 → V) (D₀ c : ℕ → ℝ),
        (∀ i, 0 ≤ D₀ i) ∧ Summable (fun i => ‖c i‖ * D₀ i) ∧
        (∀ n i, ctl U (D₀ i) (u n i)) ∧
        (∀ n, ∀ x ∈ U, f n x = ∑' i, c i • u n i x) ∧
    (∀ i, ∀ z ∈ U, ∀ ε : ℝ, 0 < ε →
      ∃ η : ℝ, 0 < η ∧
        ∀ n, ∀ x ∈ Metric.ball z η, ∀ y ∈ Metric.ball z η, ∀ v : E4, ‖v‖ < η →
          ∀ᶠ h : E4 in 𝓝 0,
            ‖diff (u n i) (x + v) (y + v) h - diff (u n i) x y h‖ ≤
              ε * dist x y * ‖h‖)
    ∀ {Λ : Type} (i : Λ → I) (R : Λ → ℝ) (L : Λ → E4 ≃L[ℝ] E4) (t : Λ → ℝ)
      (α : Λ → E4 ≃ₜ E4) (A₀ : Λ → ℕ → Fin 4 → E4 → V)
      (X : Λ → Set E4) (A : Λ → ℕ → Fin 4 → E4 → V)
      (U : Λ → ℕ → E4 → SU2) (B : Λ → ℕ → E4 → Fin 4 → V),
    (∀ j, witness (i j) (R j) ∧ good (i j) (R j) (L j) (t j) (α j) (A₀ j) ∧ ContDiff ℝ ∞ (α j) ∧
      MapsTo (α j) B₂ (valid (i j)) ∧ IsOpen (X j) ∧ X j ⊆ B₂ ∧
      (∀ n, correct (X j) (L j) (t j) (α j) (A₀ j) n (A j n) (U j n) (B j n)) ∧
      (∀ K : Set E4, IsCompact K → K ⊆ X j → ∃ C : ℝ, 0 < C ∧ ∀ n, control K C (B j n))) →
    (∀ a : M, ∃ j, ∃ z ∈ X j, proj (i j) (α j z) = a) →
    ∀ j₀, ∀ y ∈ X j₀, ∀ k l : Fin 4,
      let entry := fun n z T₁ => actualAd (U j₀ n z) (read (i j₀) (plus T₁) (α j₀ z) k l)
      let row := fun n h m z => weight h (proj (i j₀) (α j₀ z)) • entry n z (Y n m h)
      let L₀ := fun n z => limUnder atTop (fun m => entry n z (W n m))
      ∃ K : Set E4, IsCompact K ∧ y ∈ interior K ∧ K ⊆ X j₀ ∧
      (∀ n, ∀ z ∈ K, Tendsto (fun m => entry n z (W n m)) atTop (𝓝 (L₀ n z))) ∧
      (∃ B : ℝ, 0 < B ∧ ∀ n, control (interior K) B (L₀ n)) ∧
      (p = 1 → nextStep →
        (∀ h, ∀ z ∈ interior K, ∃ r C₁ : ℝ, 0 < r ∧ 0 < C₁ ∧ ∀ n, ∃ f₁ : E4 → V,
          (∀ x ∈ Metric.ball z r, Tendsto (fun m => row n h m x) atTop (𝓝 (f₁ x))) ∧
          third (Metric.ball z r) C₁ f₁) →
        packet (interior K) L₀) := by
  classical
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro I C χ T ctr proj read hG hν M Z loc time supp P₀ cut bump htime hsupp hdisk hcut
    valid witness hcompact old
  obtain ⟨ι, hι, i', R', L', t', β, hcharts, hmatch, hatlas⟩ :=
    all_later_compact_patches_and_marked_lifts_share_the_prior_table_for_any_admissible_time_estimate S hG
  let _ : Countable ι := hι
  let q' := fun j => proj (i' j) ∘ β j
  let ball := Metric.ball (0 : E4) (1 / 8 : ℝ)
  let keyPower : Fin 4 → ℝ := ![1/4,7/12,11/12,1]
  have keyBounds (b : Fin 4) : 0 < keyPower b ∧ keyPower b ≤ 1 := by
    fin_cases b <;> norm_num [keyPower]
  let ready := fun (V₀ : ℕ → Set E4) (J₀ : Finset (ι × ℕ × ℕ)) (j : ι × ℕ × ℕ) =>
    j ∈ J₀ ∧ (∀ t : ↥J₀, IsOpen (V₀ t.val.2.1) ∧ V₀ t.val.2.1 ⊆ ball) ∧
    IsCompact (closure (V₀ j.2.2)) ∧ closure (V₀ j.2.2) ⊆ V₀ j.2.1 ∧
    ∃ C₀ : Set M, IsClosed C₀ ∧
      (∀ a : P, a.val ∈ C₀ → ∃ t : ↥J₀, ∃ z ∈ V₀ t.val.2.1, q' t.val.1 z = a.val) ∧
      ∀ s (r : Completion.PositiveTime) (y : Z s), 1 ≤ r.val →
        (loc s r y).val ∈ q' j.1 '' closure (V₀ j.2.2) →
        ∀ᶠ t in 𝓝 r, ∀ y' : Z s, (loc s t y').val ∈ C₀
  let price := fun (V₀ : ℕ → Set E4) (J₀ : Finset (ι × ℕ × ℕ)) (j : ι × ℕ × ℕ)
      (b : Fin 4 × Bool × ℕ × Fin 4 × Fin 4) (h : ready V₀ J₀ j) =>
    one_prior_time_column_pays_for_all_actual_singles_and_their_series_in_the_same_gauge
      S hG hν time supp P₀ cut bump htime hsupp hdisk hcut
      (fun t : ↥J₀ => i' t.val.1) (fun t => R' t.val.1) (fun t => L' t.val.1)
      (fun t => t' t.val.1) (fun t => β t.val.1) (fun t => V₀ t.val.2.1)
      (by
        intro t
        obtain ⟨⟨⟨x₀,F₀,s₀,g₀,A₀,D₀,hfull,_⟩, ht, he, hb, _⟩, hs, _⟩ := hcharts t.val.1
        exact ⟨⟨x₀,F₀,s₀,g₀,A₀,D₀,hfull⟩, ht, he, hb, hs, h.2.1 t⟩)
      (keyPower b.1) (keyBounds b.1).1 (keyBounds b.1).2 (b.2.1 = true)
      (b.2.2.1 : ℝ) (Nat.cast_nonneg _) ⟨j,h.1⟩
      (closure (V₀ j.2.2)) b.2.2.2.1 b.2.2.2.2 h.2.2.1 h.2.2.2.1
      ((hcharts j.1).2.2.1.mono (h.2.1 ⟨j,h.1⟩).2) h.2.2.2.2
  let reserve := fun V₀ J₀ j b (d : ℕ → ℝ≥0) =>
    ∃ h : ready V₀ J₀ j, d = Classical.choose (price V₀ J₀ j b h)
  obtain ⟨W, cost, hW, hold, hslot, hfinite⟩ := hatlas old reserve
  refine ⟨cost, hold, ?_⟩
  intro Q grad c ξ ζ hgen hsum hcoef weight x s w R₁ Y body hx hw hsmooth hlifted
    good B₂ e correct plus hbridge power index flag p nextStep control diff₁ third ctl diff packet
    Λ i R L t α A₀ X A U B hX hcover j₀ y hy k l entry row L₀
  choose raw hraw using fun j => (hcharts j).2.2.2.2 x (hx (i' j))
  have hp : 0 < p ∧ p ≤ 1 := keyBounds index
  let ord := fun a : I => ∃ r : P, a = .inl r
  have hlift (j : Λ) (r : E4) (hr : r ∈ X j) :
      ∃ u : ι, (ord (i' u) ↔ ord (i j)) ∧ ∃ z ∈ B₂, q' u z = proj (i j) (α j r) := by
    obtain ⟨hwit, ⟨ha, ht, he, hb⟩, _, hv, _, hs, _⟩ := hX j
    exact hmatch (i j) (R j) (L j) (t j) (α j) ⟨hwit, ht, he, hb, hv⟩ r (hs hr)
  have priorGood (u : ι) : good (i' u) (R' u) (L' u) (t' u) (β u) (raw u) := by
    obtain ⟨_, ht, he, hb, _⟩ := (hcharts u).1
    exact ⟨hraw u, ht, he, hb⟩
  have transfer := fun (j : Λ) (r : E4) (hr : r ∈ X j) (u : ι)
      (ho : ord (i' u) ↔ ord (i j)) (z : E4) (hz : z ∈ B₂)
      (hm : q' u z = proj (i j) (α j r)) =>
    a_matched_pair_of_lifts_supplies_a_common_prior_neighborhood_with_the_actual_classical_gauge_and_its_bounded_rows
      S hG x s (i' u) (i j) (R' u) (R j) (L' u) (L j) (t' u) (t j) (β u) (α j)
      (raw u) (A₀ j) (priorGood u) (hX j).2.1 (fun a ha => ho.mp ⟨a, ha⟩)
      (X j) z r (hX j).2.2.2.2.1 (hX j).2.2.2.2.2.1 hz hr hm p nextStep hp.1 hp.2
      (A j) (U j) (B j) (hX j).2.2.2.2.2.2.1 (hX j).2.2.2.2.2.2.2
  let rows := fun (u : ι) (D : Set E4) (a : ℕ → Fin 4 → E4 → V)
      (g : ℕ → E4 → SU2) (v : ℕ → E4 → Fin 4 → V) (d : ℝ) =>
    ∀ n, correct D (L' u) (t' u) (β u) (raw u) n (a n) (g n) (v n) ∧ control D d (v n)
  let adm := fun u D => ∃ a g v d, rows u D a g v d
  have shrink {u D a g v d} (hr : rows u D a g v d) {D' : Set E4} (hs : D' ⊆ D) :
      rows u D' a g v d := by
    intro n
    obtain ⟨⟨hcont, hae, hdiff, heq⟩, hnorm, hdist, hder⟩ := hr n
    refine ⟨⟨fun k => (hcont k).mono hs, ae_restrict_of_ae_restrict_of_subset hs hae,
      hdiff.mono hs, fun z hz => heq z (hs hz)⟩,
      fun z hz => hnorm z (hs hz), fun z hz r hr => hdist z (hs hz) r (hs hr), ?_⟩
    intro hn
    exact ⟨fun z hz => (hder hn).1 z (hs hz),
      fun z hz r hr => (hder hn).2 z (hs hz) r (hs hr)⟩
  obtain ⟨u, ho, z, hz, hm⟩ := hlift j₀ y hy
  obtain ⟨D, F, H, σ, a, g, v, d, hD, hzD, hDB, hDS, hzy, _, hsrc, htgt,
    hcomp, hproj, hobs, hF, hH, hσ, _, hrow⟩ := transfer j₀ y hy u ho z hz hm
  have hd : rows u D a g v d := fun n => ⟨(hrow n).1, (hrow n).2.1⟩
  obtain ⟨ρ, hρ, hρD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hzD)
  have hcomp₀ : IsCompact (q' u '' Metric.closedBall z ρ) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((hcharts u).2.2.1.mono (hρD.trans hDB))
  obtain ⟨C₀, hC₀, _, hslab⟩ := hcompact _ hcomp₀
  have hall : ∀ r ∈ C₀, ∃ u z D, IsOpen D ∧ z ∈ D ∧ D ⊆ B₂ ∧ q' u z = r ∧
      ∀ Y : Set E4, IsOpen Y → z ∈ Y → closure Y ⊆ D → adm u Y := by
    intro r hr
    obtain ⟨j, v, hv, he⟩ := hcover r
    obtain ⟨u, ho, z, hz, hm⟩ := hlift j v hv
    obtain ⟨D, _, _, _, a, g, f, d, hD, hzD, hDB, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ :=
      transfer j v hv u ho z hz hm
    refine ⟨u, z, D, hD, hzD, hDB, hm.trans he, ?_⟩
    intro Y _ _ hs
    exact ⟨a, g, f, d, shrink (u := u) (D := D) (a := a) (g := g) (v := f) (d := d)
      (fun n => ⟨(h n).1, (h n).2.1⟩) (subset_closure.trans hs)⟩
  have hbD : Metric.ball z ρ ⊆ D := Metric.ball_subset_closedBall.trans hρD
  obtain ⟨J₀, hJ, hcov, ⟨u', r⟩, hj, he, hzK, hsub⟩ :=
    hfinite C₀ hC₀ adm hall u z (Metric.ball z ρ) Metric.isOpen_ball
      (Metric.mem_ball_self hρ) (hbD.trans hDB)
      (fun Y _ _ hs => ⟨a, g, v, d, shrink hd (subset_closure.trans (hs.trans hbD))⟩)
  change u' = u at he
  subst u'
  let m : ↥J₀ := ⟨(u, r), hj⟩
  let large := fun j : ↥J₀ => W j.val.2.1
  let K₀ := closure (W r.2)
  have hKL : K₀ ⊆ large m := (hJ _ hj).1.2
  have hLD : large m ⊆ D := subset_closure.trans (hsub.trans hbD)
  have hKD := hKL.trans hLD
  have hfamily (j : ↥J₀) : ∃ a' g' v' d',
      rows j.val.1 (large j) a' g' v' d' ∧ (j = m → g' = g) := by
    by_cases h : j = m
    · subst j
      exact ⟨a, g, v, d, shrink hd hLD, fun _ => rfl⟩
    obtain ⟨a', g', v', d', h'⟩ := (hJ _ j.property).2
    exact ⟨a', g', v', d', h', fun he => (h he).elim⟩
  choose aa gg vv dd hh using hfamily
  have hgm : gg m = g := (hh m).2 rfl
  choose N hN using fun j => exists_nat_gt (dd j)
  let bound := Finset.univ.sup N
  have hbound (j : ↥J₀) : dd j ≤ (bound : ℝ) :=
    (hN j).le.trans (Nat.cast_le.mpr (Finset.le_sup (f := N) (Finset.mem_univ j)))
  have hbig (j : ↥J₀) (n : ℕ) : control (large j) (bound : ℝ) (vv j n) := by
    obtain ⟨h1, h2, h3⟩ := ((hh j).1 n).2
    have hle (z t : E4) := mul_le_mul_of_nonneg_right (hbound j)
      (Real.rpow_nonneg (show 0 ≤ dist z t from dist_nonneg) p)
    refine ⟨fun z hz => (h1 z hz).trans (hbound j),
      fun z hz t ht => (h2 z hz t ht).trans (hle z t), ?_⟩
    intro hn
    obtain ⟨h4, h5⟩ := h3 hn
    exact ⟨fun z hz => ⟨(h4 z hz).1, (h4 z hz).2.trans (hbound j)⟩,
      fun z hz t ht => (h5 z hz t ht).trans (hle z t)⟩
  let O := X j₀ ∩ (H.target ∩ H.symm ⁻¹' interior K₀)
  have hO : IsOpen O := by
    apply (hX j₀).2.2.2.2.1.inter
    exact H.symm.isOpen_inter_preimage isOpen_interior
  have hyO : y ∈ O := by
    refine ⟨hy, ?_⟩
    rw [← hzy]
    exact ⟨H.map_source (hDS hzD), show H.symm (H z) ∈ interior K₀ by
      rw [H.left_inv (hDS hzD)]
      exact hzK⟩
  have hOT : O ⊆ H.target := fun _ hz => hz.2.1
  have hQ : MapsTo H.symm O (interior K₀) := fun _ hz => hz.2.2
  have hQD : MapsTo H.symm O D := fun _ hz => hKD (interior_subset (hQ hz))
  obtain ⟨δ, hδ, hKO⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hyO)
  let K := Metric.closedBall y δ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hyK : y ∈ interior K :=
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds y hδ)
  have hopen (j : ↥J₀) : IsOpen (large j) ∧ large j ⊆ B₂ :=
    ⟨(hW _).1, subset_closure.trans (hJ _ j.property).1.1⟩
  have hrdy : ready W J₀ (u,r) := by
    refine ⟨hj, hopen, (hW r.2).2, hKL, C₀, hC₀.isClosed, ?_, ?_⟩
    · intro a₀ ha₀
      obtain ⟨j, hj', z', hz', he'⟩ := hcov _ ha₀
      exact ⟨⟨j,hj'⟩, z', (hJ j hj').1.2 (interior_subset hz'), he'⟩
    intro e₀ r₀ y₀ hr₀ hmem
    apply hslab e₀ r₀ y₀ hr₀
    obtain ⟨z', hz', he'⟩ := hmem
    exact ⟨z', Metric.ball_subset_closedBall (hsub (subset_closure (hKL hz'))), he'⟩
  refine ⟨K, hK, hyK, fun _ hz => (hKO hz).1, ?_⟩
  refine the_sixteen_prior_estimates_give_all_local_time_orders_and_the_final_packet_in_the_moving_gauge
    S (i' u) (i j₀) (β u) (α j₀) F H σ hsrc htgt hcomp hproj hobs hF hH hσ
    O hO hOT (hX j₀).2.2.1.contDiffOn
    (fun _ hz => (hX j₀).2.2.2.1 ((hX j₀).2.2.2.2.2.1 hz.1))
    (fun _ hz => (hcharts u).1.2.2.2.2 (hDB (hQD hz)))
    K K₀ hK (convex_closedBall _ _) hKO (fun _ hz => hQ (hKO hz))
    g (U j₀) (by
      intro n z' hz' v'
      have ha := (hrow n).2.2 _ (hQD (hKO hz')) v'
      rw [H.right_inv (hOT (hKO hz'))] at ha
      exact ha)
    p nextStep hp.1 hp.2 c weight Y body ?_ k l
  intro pair
  let key := (index, flag, bound, pair.1, pair.2)
  obtain ⟨slot, hs⟩ := hslot J₀ (u,r) key
    ⟨Classical.choose (price W J₀ (u,r) key hrdy), hrdy, rfl⟩
  obtain ⟨hr', heq⟩ := hs
  have hpay := Classical.choose_spec (price W J₀ (u,r) key hr')
  have hsum' : Summable (fun h => ‖c h‖ *
      (Classical.choose (price W J₀ (u,r) key hr') h : ℝ)) := by
    rw [← heq]
    exact hsum slot
  obtain ⟨C₁, hC₁, huse⟩ := hpay c hsum'
  have hinput (n : ℕ) :=
    hbridge n (i' u) (R' u) (L' u) (t' u) (β u) (raw u) (large m)
      (a n) (g n) (v n) (hcharts u).1.1 (priorGood u) (hcharts u).2.1
      (hopen m).1 (hopen m).2 ((shrink hd hLD n).1) pair.1 pair.2
  obtain ⟨htend, hsingles, htotal, hbody⟩ :=
    huse Q grad ξ ζ w R₁ g Y body hgen hcoef (by
      intro n
      refine ⟨x, s n, fun j => raw j.val.1, fun j => aa j n, fun j => gg j n,
        fun j => vv j n, fun a => hx (.inl a), hw n, (congrFun hgm n).symm, ?_⟩
      intro j
      obtain ⟨ha, hb, hc, hd⟩ := ((hh j).1 n).1
      exact ⟨hraw _, ha, hb, ⟨hc, hd⟩, hbig j n⟩) hsmooth hlifted
      (fun n h m' z' hz' hn => (hinput n z' hz').1 m' h hn)
      (fun n z' hz' => (hinput n z' (hKL hz')).2.1)
      (fun n m' z' hz' => (hinput n z' (hKL hz')).2.2 m')
  refine ⟨fun h => (Classical.choose (price W J₀ (u,r) key hr') h : ℝ),
    C₁, hC₁, fun h => NNReal.coe_nonneg _, hsum', htend, ?_, htotal, hbody⟩
  intro n h
  obtain ⟨h1, h2, h3⟩ := hsingles n h
  refine ⟨fun z hz => h1 z (interior_subset hz),
    fun z hz t ht => h2 z (interior_subset hz) t (interior_subset ht), ?_⟩
  intro hn
  exact ⟨fun z hz => (h3 hn).1 z (interior_subset hz),
    fun z hz t ht => (h3 hn).2 z (interior_subset hz) t (interior_subset ht)⟩

end KnotHolonomy.ProofExecution20261113.OriginalOnePriorTableReturnsEveryActualTimedLimitInAllSubsequentGaugesOfTheSamePhysicalAtlas
