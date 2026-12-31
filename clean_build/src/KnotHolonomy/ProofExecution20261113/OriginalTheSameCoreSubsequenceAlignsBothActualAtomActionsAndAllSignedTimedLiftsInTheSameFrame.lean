import KnotHolonomy.ProofExecution20261113.OriginalOneRetainedPhysicalFrameSupportsAllAtomsAndTheRelativeReadingsOverEveryCompactSet
import KnotHolonomy.ProofExecution20261113.OriginalAllOriginalEndGradientReadingsAreCauchyInThePrescribedPhysicalFrameForOneFixedWeightBudget
import KnotHolonomy.ProofExecution20261113.OriginalActualEndFrameGradientLimitsGiveTheSameProjectedTimedLiftInEachWindow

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
set_option maxHeartbeats 125000000
set_option maxRecDepth 69000

open scoped Classical
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalEveryOrdinaryPatchAlongTheActualLoopHasTheSameReferenceAndDirectionalReadingAsTheLimit
open OriginalTheNormalizedLoopFrameReadsTheTrueReferenceDerivativeAndEveryCoreInTheSameCoordinates
open OriginalTheSamePhysicalChartEquationsOnTheLoopsGiveTheFullCutColumnIntertwining
open OriginalTheActualLocalTransportOnTheFiniteLoopPatchesGivesTheSameAtomChartEquations
open OriginalEachPhysicalChosenWindowGivesTheActualTransportOfEveryLoopInItsOpenNeighborhood
set_option maxHeartbeats 176000000
open OriginalTheTrueLocalGaugeActionsAroundAnEntireSupportGiveTheCompleteAtomEquations OriginalOneAlignedSubsequenceGivesAllActualAtomWindowsTheirOwnCauchyGaugeRatios
set_option maxHeartbeats 198000000
open OriginalEachRetainedCompactGaugeHasTheActualLoopEquationsAndTheSameAnchorActions OriginalTheActualAlignedSubsequenceHasCoulombGaugeRatiosWithClassicalLimits
open scoped BoundedContinuousFunction
open OriginalOneRetainedSequenceCarriesEveryTrueAtomOnItsWholeSupportIncludingEmptyLoopFamilies OriginalEveryRetainedPhysicalAnchorActionPassesToTheActualNormalizedChartOverAlmostEveryPoint
open OriginalCompactPhysicalPairsAdmitOneClassicalComparisonInEitherPermittedTargetLift
open OriginalTheActualLoopAndTimedReadingsGiveTheSameSixProjectedCoordinatesOnThePhysicalWindow
open OriginalTheLatePhysicalGaugeEquationsOnTheLoopsSupplyTheSameChartActionsForTheAtomSeries
set_option maxHeartbeats 248000000
open private ambientCompactFamily from
  KnotHolonomy.ProofExecution20261113.OriginalCompactExhaustionYieldsOneSubsequenceWithAllActualAlignedLimits
open private compact_support_and_whole_loop_image recover_at_every_support_on_a_fixed_refinement from
  KnotHolonomy.ProofExecution20261113.OriginalOneRetainedSequenceCarriesEveryTrueAtomOnItsWholeSupportIncludingEmptyLoopFamilies
open private transfer_on_the_refined_physical_charts assemble_the_actual_shifted_actions_at_one_point from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameRetainedPhysicalCoulombChartsCarryAllCountablyManyActualLoopActions
set_option maxHeartbeats 262000000
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput SmoothGradientOutput ActiveEnd)
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalActualEndFrameGradientLimitsGiveTheSameProjectedTimedLiftInEachWindow
open private endSlice endUnitary endUnitary_apply sliceParameter slice_off_axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open OriginalOneRetainedPhysicalFrameSupportsAllAtomsAndTheRelativeReadingsOverEveryCompactSet OriginalAllOriginalEndGradientReadingsAreCauchyInThePrescribedPhysicalFrameForOneFixedWeightBudget
set_option maxHeartbeats 278000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameCoreSubsequenceAlignsBothActualAtomActionsAndAllSignedTimedLiftsInTheSameFrame

universe u

private theorem projected_value_when_zero
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    ∀ (a : ASDGeometry.Complement S.completion) (W : ASDClosedGraph.TwoForm E),
      W a = 0 → ∀ v : Fin 2 → TangentSpace (𝓡 4) a,
        ASDClosedGraph.selfDualPart E S.metricData.metric W a v = 0 := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E a W hzero v
  have hz : ∀ w : Fin 2 → TangentSpace (𝓡 4) a, W a w = 0 := by
    intro w
    rw [hzero]
    rfl
  simp only [ASDClosedGraph.selfDualPart, ASDGeometry.hodgeAt,
    ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smulRight_apply, hz, smul_zero, Finset.sum_const_zero,
    add_zero]

private theorem inactive_readings
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    ∀ (a : ASDGeometry.Complement S.completion) (B : E.Fiber a ≃ₗᵢ[ℂ] SU2Model)
      (U : ℕ → SU2) (W : ℕ → ASDClosedGraph.TwoForm E),
      (∀ n, W n a = 0) →
      ∀ v : Fin 2 → TangentSpace (𝓡 4) a,
        CauchySeq (fun n => (U n : Matrix2) * ASDAdjoint.modelMatrix
          (AdjointUnitaryConjugation.adjointConjugation E a B
            (ASDClosedGraph.selfDualPart E S.metricData.metric (W n) a v)) *
          star (U n : Matrix2)) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E a B U W hzero v
  have hm : ASDAdjoint.modelMatrix 0 = 0 := by
    apply Matrix.ext
    intro i j
    rfl
  have heq :
      (fun n => (U n : Matrix2) * ASDAdjoint.modelMatrix
          (AdjointUnitaryConjugation.adjointConjugation E a B
            (ASDClosedGraph.selfDualPart E S.metricData.metric (W n) a v)) *
          star (U n : Matrix2)) = (fun _ : ℕ => (0 : Matrix2)) := by
    funext n
    have hz : ASDClosedGraph.selfDualPart E S.metricData.metric (W n) a v = 0 :=
      projected_value_when_zero S a (W n) (hzero n) v
    rw [hz, map_zero, hm, mul_zero, zero_mul]
  rw [heq]
  exact cauchySeq_const (0 : Matrix2)

-- Keep the exact end coefficient in both arguments of the comparison.
private theorem compare_in_end_coordinates
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let E := S.bundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ (side : Bool) (a : ASDGeometry.Complement S.completion)
      (B C : E.Fiber a ≃ₗᵢ[ℂ] SU2Model) (U K : ℕ → SU2),
      (∀ z, ASDReference.endCoefficient E side a z = C z) →
      (∀ n w, op (K n : Matrix2) (C w) = C (B.symm (op (U n : Matrix2) (B w)))) →
      ∀ n w, op (K n : Matrix2) (ASDReference.endCoefficient E side a w) =
        ASDReference.endCoefficient E side a (B.symm (op (U n : Matrix2) (B w))) := by
  intro E op side a B C U K hc hk n w
  rw [hc, hc]
  exact hk n w

theorem a_single_actual_frame_controls_every_atom_and_the_projected_timed_term_on_each_physical_window :
  ∀ (Knot : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    ∃ D : ∀ side : Bool, IntrinsicGenerator (ASDGeometry.endKnot (K := Knot) side) → ℝ,
    (∀ e g, 0 ≤ D e g) ∧
    ∀ {disk : ImmersedDisk Knot} {omega : ℝ}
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
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration)
      (R : I → ℝ) (A₀ : I → ℕ → Fin 4 → Model 4 → V)
      (L : I → Model 4 ≃L[ℝ] Model 4) (t : I → ℝ) (α : I → Model 4 ≃ₜ Model 4)
      (O : I → Set M) (D₀ : Set I) (ψ ϕ : ℕ → ℕ)
      (F : ↥D₀ → ℕ → Fin 4 → Model 4 → V) (u₀ : ↥D₀ → ℕ → Model 4 → SU2),
      let q := fun i => proj i ∘ α i
      let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      let lifts := fun i (K : Set M) => ((α i) ⁻¹' valid i) ∩ (q i) ⁻¹' K
      let e := S4StereographicMetric.basis
      (∀ i, SameOriginalChartRows S x i (R i) (A₀ i)) →
      (∀ i, 0 < t i ∧ (∀ z, α i z = L i ((L i).symm (ctr i) + t i • z)) ∧
        α i '' ClosedBall ⊆ Metric.ball (ctr i) (R i)) →
      (∀ i (K : Set M), IsCompact K → K ⊆ closure (O i) →
        lifts i K ⊆ B₂ ∧ q i '' lifts i K = K) →
      (∀ i, B₂ ⊆ (α i) ⁻¹' valid i) →
      (∀ (i : ↥D₀) n,
        let K₀ := Metric.closedBall (0 : Model 4) (1 / 4 : ℝ)
        (∀ j, ContinuousOn (F i n j) K₀) ∧
        (∀ᵐ z ∂(volume : Measure (Model 4)).restrict K₀,
          ∀ j, F i n j z = t i.val • ∑ k : Fin 4, (L i.val (e j)) k • A₀ i.val n k (α i.val z))) →
      D₀.Countable → (∀ i, ContinuousOn (q i) B₂) →
      ∀ (Us : I → ℕ → Model 4 → SU2) (ψ₀ κ : ℕ → ℕ),
        StrictMono κ → (∀ n, ψ n = ψ₀ (κ n)) →
        SameClassicalCoreComparisons S (fun i : ↥D₀ => i.val) (fun i => α i.val)
          (fun i => Us i.val) ψ₀ (fun i => O i.val) →
        (∀ i n, u₀ i (ϕ n) =ᵐ[(volume : Measure (Model 4)).restrict B₂] Us i.val (ψ n)) →
      ∀ (Z : ℕ → Atom S)
        (A : ↥D₀ → ℕ → Fin 4 → (↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V))
        (b : ↥D₀ → Fin 4 → (↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V)),
    StrictMono ψ → StrictMono ϕ →
    (∀ i j, Tendsto (fun n => A i n j) atTop (𝓝 (b i j))) →
    (∀ i n, ContDiffOn ℝ 1 (fun z => (u₀ i (ϕ n) z : Matrix2)) B₂ ∧
      ∀ z, ∀ hz : z ∈ B₂, ∀ j,
        fderiv ℝ (fun y => (u₀ i (ϕ n) y : Matrix2)) z (e j) =
          (u₀ i (ϕ n) z : Matrix2) * matrixRead (F i (ψ n) j z) -
          matrixRead (A i (ϕ n) j ⟨z,Metric.ball_subset_closedBall hz⟩) * (u₀ i (ϕ n) z : Matrix2)) →
    SameClassicalRatioLimits S D₀ α O ψ F ϕ u₀ A b →
    ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ ρ : ℕ → ℕ, StrictMono ρ →
        StrictMono (ψ ∘ r ∘ ρ) ∧ StrictMono (ϕ ∘ r ∘ ρ) ∧
        ∀ (p : ℕ → ActualCore S) (A₁ : ℕ → ASDConfiguration.SmoothSU2Connection E),
          (∀ n, (A₁ n).val.val = coreConnection S (p n)) →
          Tendsto (fun n => dist (actualCoreOf S (p n)) (x (ψ (r (ρ n))))) atTop (𝓝 0) →
          ∀ («Π₀» : FamilyAt Knot) (V₀ : ∀ e, SmoothGradientOutput ν («Π₀» e))
            (path : Bool → ℝ → Perturbation)
            (R₁ : ∀ n, EndRestrictionOutput S (coreConnection S (p n)))
            (W : ℕ → ASDClosedGraph.TwoForm E),
          (∀ e k, D e ((«Π₀» e).generator k) ≤ («Π₀» e).weight k) →
          (∀ n, actualTimedLift S «Π₀» V₀ path (coreConnection S (p n)) (R₁ n) (W n)) →
          ∀ i : ↥D₀, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict B₂,
            q i.val z ∈ closure (O i.val) →
            ∃ a : P, q i.val z = a.val ∧
              ∃ B : E.Fiber a ≃ₗᵢ[ℂ] SU2Model, Frame i.val (α i.val z) a B ∧
                SameLateAlignedAtomActions S Z A₁ a B (fun n => Us i.val (ψ (r (ρ n))) z) ∧
                ∀ v : Fin 2 → TangentSpace (𝓡 4) a,
                  CauchySeq (fun n => (Us i.val (ψ (r (ρ n))) z : Matrix2) *
                    ASDAdjoint.modelMatrix (AdjointUnitaryConjugation.adjointConjugation E a B
                      (ASDClosedGraph.selfDualPart E S.metricData.metric (W n) a v)) *
                      star (Us i.val (ψ (r (ρ n))) z : Matrix2)) := by
  intro Knot ν hν
  obtain ⟨D, hD, hgradient⟩ :=
    a_budget_before_the_choice_of_family_suffices_for_the_aligned_gradient_of_every_actual_perturbation
      Knot ν hν
  refine ⟨D, hD, ?_⟩
  intro disk omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs valid M Frame
    hG x R A₀ L t α O D₀ ψ ϕ F u₀ q B₂ lifts e
    hRows hScale hLift hValid hF hCount hCont Us ψ₀ κ hκ hindex hComp hrep
    Z A b hψ hϕ hA hu hlimits
  obtain ⟨r, hr, hsub⟩ :=
    the_same_subsequence_and_pointwise_frames_compare_every_late_atom_and_every_compact_end_reading
      S hG x R A₀ L t α O D₀ ψ ϕ F u₀ hRows hScale hLift hValid hF hCount hCont
      Us ψ₀ κ hκ hindex hComp hrep Z A b hψ hϕ hA hu hlimits
  refine ⟨r, hr, ?_⟩
  intro ρ hρ
  obtain ⟨hψρ, hϕρ, hwindows, hpoints⟩ := hsub ρ hρ
  refine ⟨hψρ, hϕρ, ?_⟩
  intro p A₁ hcore hdist «Π₀» V₀ path R₁ W hweight htimed i
  have hspatial := hgradient S hG x p A₁ R A₀ L t α O D₀
    (ψ ∘ r ∘ ρ) (ϕ ∘ r ∘ ρ) F u₀ hcore hdist hRows hScale hLift hValid hF hwindows
  filter_upwards [hpoints p A₁ hcore hdist i] with z hz
  intro hcl
  obtain ⟨a, ha, B, hB, hatoms, hrelative⟩ := hz hcl
  refine ⟨a, ha, B, hB, hatoms, ?_⟩
  let U : ℕ → SU2 := fun n => Us i.val (ψ (r (ρ n))) z
  by_cases hactive : ActiveEnd S a
  · obtain ⟨side, ⟨x₀, s⟩, ht, hp, rfl⟩ := hactive
    let y := ASDGeometry.endBoundaryPoint S.completion side (x₀, s) hp
    obtain ⟨C₁, K, hC, hK, htransfer⟩ :=
      one_actual_end_reading_and_the_signed_timed_lift_transfer_all_the_spatial_gradient_limits
        S side (x₀, s) ht hp B U
    have hcoeff := compare_in_end_coordinates S side
      (ASDGeometry.endPoint S.completion side (x₀, s) hp) B C₁ U K hC hK
    refine htransfer «Π₀» V₀ path p R₁ W htimed ?_
    intro v
    -- At (x₀,s), the slice through y has the very same point by reduction.
    exact hspatial side s ht R₁ y B U K hcoeff hrelative («Π₀» side)
      (hweight side) (V₀ side) (path side s.val)
      (ASDGeometry.endSpatialVector S.completion side (x₀, s) hp v)
  · exact inactive_readings S a B U W (fun n => (htimed n).1 a hactive)

end KnotHolonomy.ProofExecution20261113.OriginalTheSameCoreSubsequenceAlignsBothActualAtomActionsAndAllSignedTimedLiftsInTheSameFrame
