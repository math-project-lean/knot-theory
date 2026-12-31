import KnotHolonomy.ProofExecution20261113.OriginalCompactExhaustionYieldsOneSubsequenceWithAllActualAlignedLimits
import KnotHolonomy.ProofExecution20261113.OriginalOneAlignedSubsequenceGivesAllActualAtomWindowsTheirOwnCauchyGaugeRatios
import KnotHolonomy.ProofExecution20261113.OriginalOneRetainedSequenceCarriesEveryTrueAtomOnItsWholeSupportIncludingEmptyLoopFamilies
import KnotHolonomy.ProofExecution20261113.OriginalTheSameRetainedPhysicalCoulombChartsCarryAllCountablyManyActualLoopActions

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneRetainedPhysicalFrameSupportsAllAtomsAndTheRelativeReadingsOverEveryCompactSet

universe u

-- The shift, chart indices and gauge representatives are those of the larger body.
private theorem restrict_actual_windows :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (ψ : ℕ → ℕ) (F : ↥D₀ → ℕ → Fin 4 → E4 → V)
    (ϕ : ℕ → ℕ) (u₀ : ↥D₀ → ℕ → E4 → SU2)
    {K L : Set (Completion.Ambient disk)}, K ⊆ L →
    SameActualCauchyWindows S D₀ α O ψ F ϕ u₀ L →
    SameActualCauchyWindows S D₀ α O ψ F ϕ u₀ K := by
  intro Knot disk ν omega S D₀ α O ψ F ϕ u₀ K L hKL hL
  obtain ⟨d, C₀, τ, hcover, hcharts, hopen, hinside, hdata⟩ := hL
  refine ⟨d, C₀, τ, ?_, hcharts, hopen, ?_, hdata⟩
  · intro x hx
    exact hcover x (hKL hx)
  · intro p hp
    exact hinside p (hKL hp)

private theorem extend_windows_from_a_cofinal_family :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (ψ : ℕ → ℕ) (F : ↥D₀ → ℕ → Fin 4 → E4 → V)
    (ϕ : ℕ → ℕ) (u₀ : ↥D₀ → ℕ → E4 → SU2)
    (K : ℕ → Set (Completion.Ambient disk)),
    (∀ L : Set (Completion.Ambient disk), IsCompact L → ∃ m, L ⊆ K m) →
    (∀ m, SameActualCauchyWindows S D₀ α O ψ F ϕ u₀ (K m)) →
    ∀ L : Set (Completion.Ambient disk), IsCompact L →
      SameActualCauchyWindows S D₀ α O ψ F ϕ u₀ L := by
  intro Knot disk ν omega S D₀ α O ψ F ϕ u₀ K hcofinal hw L hL
  obtain ⟨m, hm⟩ := hcofinal L hL
  exact restrict_actual_windows S D₀ α O ψ F ϕ u₀ hm (hw m)

-- Choose r before both the refinement and the compact test body.
private theorem retain_for_arbitrary_compact_tests :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (ψ : ℕ → ℕ) (F : ↥D₀ → ℕ → Fin 4 → E4 → V)
    (ϕ : ℕ → ℕ) (u₀ : ↥D₀ → ℕ → E4 → SU2)
    (A : ↥D₀ → ℕ → Fin 4 → (↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V))
    (a : ↥D₀ → Fin 4 → (↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V)),
    let B₀ := Metric.ball (0 : E4) (1 / 8)
    let e := S4StereographicMetric.basis
    StrictMono ψ → StrictMono ϕ →
    (∀ i j, Tendsto (fun n => A i n j) atTop (𝓝 (a i j))) →
    (∀ i n, ContDiffOn ℝ 1 (fun z => (u₀ i (ϕ n) z : Matrix2)) B₀ ∧
      ∀ z, ∀ hz : z ∈ B₀, ∀ j,
        fderiv ℝ (fun y => (u₀ i (ϕ n) y : Matrix2)) z (e j) =
          (u₀ i (ϕ n) z : Matrix2) * matrixRead (F i (ψ n) j z) -
          matrixRead (A i (ϕ n) j ⟨z,Metric.ball_subset_closedBall hz⟩) * (u₀ i (ϕ n) z : Matrix2)) →
    SameClassicalRatioLimits S D₀ α O ψ F ϕ u₀ A a →
    ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ ρ : ℕ → ℕ, StrictMono ρ →
        StrictMono (ψ ∘ r ∘ ρ) ∧ StrictMono (ϕ ∘ r ∘ ρ) ∧
        ∀ K : Set (Completion.Ambient disk), IsCompact K →
          SameActualCauchyWindows S D₀ α O (ψ ∘ r ∘ ρ) F (ϕ ∘ r ∘ ρ) u₀ K := by
  intro Knot disk ν omega S D₀ α O ψ F ϕ u₀ A a B₀ e
    hψ hϕ hA hu hlimits
  obtain ⟨K, hK, hcofinal⟩ := ambientCompactFamily S
  obtain ⟨r, hr, hsub⟩ :=
    all_countably_many_compact_cores_have_compatible_physical_gauges_along_a_single_retained_sequence
      S D₀ α O ψ F ϕ u₀ A a hψ hϕ hA hu hlimits K hK
  refine ⟨r, hr, ?_⟩
  intro ρ hρ
  obtain ⟨hψρ, hϕρ, hw⟩ := hsub ρ hρ
  exact ⟨hψρ, hϕρ, extend_windows_from_a_cofinal_family
    S D₀ α O (ψ ∘ r ∘ ρ) F (ϕ ∘ r ∘ ρ) u₀ K hcofinal hw⟩

-- A support is still tested when the corresponding family of loops is empty.
private theorem windows_on_each_support_with_all_its_loops :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (ψ : ℕ → ℕ) (F : ↥D₀ → ℕ → Fin 4 → E4 → V)
    (ϕ : ℕ → ℕ) (u₀ : ↥D₀ → ℕ → E4 → SU2)
    (Z : ℕ → Atom S),
    (∀ K : Set (Completion.Ambient disk), IsCompact K →
      SameActualCauchyWindows S D₀ α O ψ F ϕ u₀ K) →
    ∀ k : ℕ, SameActualCauchyWindows S D₀ α O ψ F ϕ u₀
      (Subtype.val '' (tsupport (Z k).ζ ∪ originalWholeLoopImage S (Z k))) := by
  intro Knot disk ν omega S D₀ α O ψ F ϕ u₀ Z hall k
  exact hall _ (compact_support_and_whole_loop_image S (Z k))

theorem the_same_subsequence_and_pointwise_frames_compare_every_late_atom_and_every_compact_end_reading :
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
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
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
        (∀ K₀ : Set M, IsCompact K₀ →
          SameActualCauchyWindows S D₀ α O (ψ ∘ r ∘ ρ) F (ϕ ∘ r ∘ ρ) u₀ K₀) ∧
        ∀ (p : ℕ → ActualCore S) (A₁ : ℕ → ASDConfiguration.SmoothSU2Connection E),
          (∀ n, (A₁ n).val.val = coreConnection S (p n)) →
          Tendsto (fun n => dist (actualCoreOf S (p n)) (x (ψ (r (ρ n))))) atTop (𝓝 0) →
          ∀ i : ↥D₀, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict B₂,
            q i.val z ∈ closure (O i.val) →
            ∃ a : P, q i.val z = a.val ∧
              ∃ B : E.Fiber a ≃ₗᵢ[ℂ] SU2Model, Frame i.val (α i.val z) a B ∧
                SameLateAlignedAtomActions S Z A₁ a B (fun n => Us i.val (ψ (r (ρ n))) z) ∧
                ∀ (d : ℕ) (g : ℕ → E.Fiber a ≃L[ℂ] E.Fiber a),
                  (∃ j : ↥D₀, a.val ∈ O j.val ∧
                    ∀ y ∈ B₂, q j.val y = a.val → ∀ C₀ : E.Fiber a ≃ₗᵢ[ℂ] SU2Model,
                      Frame j.val (α j.val y) a C₀ →
                      ∃ Q : ℕ → Matrix2, (∀ n w, op (Q n) (C₀ w) = C₀ (g n w)) ∧
                        CauchySeq (fun n => (u₀ j (ϕ (r (ρ (d + n)))) y : Matrix2) * star (Q n))) →
                  ∃ M₀ : ℕ → Matrix2, (∀ n w, op (M₀ n) (B w) = B (g n w)) ∧
                    CauchySeq (fun n => (Us i.val (ψ (r (ρ (d + n)))) z : Matrix2) * star (M₀ n)) := by
  intro Knot disk ν omega S G
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs valid M Frame
    hG x R A₀ L t α O D₀ ψ ϕ F u₀ q B₂ lifts e op
    hRows hScale hLift hValid hF hCount hCont Us ψ₀ κ hκ hindex hComp hrep
    Z A b hψ hϕ hA hu hlimits
  obtain ⟨r, hr, hRefine⟩ :=
    retain_for_arbitrary_compact_tests S D₀ α O ψ F ϕ u₀ A b hψ hϕ hA hu hlimits
  refine ⟨r, hr, ?_⟩
  intro ρ hρ
  obtain ⟨hψ', hϕ', hall⟩ := hRefine ρ hρ
  refine ⟨hψ', hϕ', hall, ?_⟩
  have hWindows := windows_on_each_support_with_all_its_loops
    S D₀ α O (ψ ∘ r ∘ ρ) F (ϕ ∘ r ∘ ρ) u₀ Z hall
  have hChart :=
    transfer_on_the_refined_physical_charts
      S hG x R A₀ L t α O D₀ hCount hRows hScale hLift hCont
      Us ψ ϕ ψ₀ κ r ρ u₀ hκ hr hρ hindex hComp hrep
  intro p A₁ hcore hdist i
  have hAtoms := recover_at_every_support_on_a_fixed_refinement
    S hG x p A₁ R A₀ L t α O D₀ (ψ ∘ r ∘ ρ) (ϕ ∘ r ∘ ρ) F u₀
    hcore hdist hRows hScale hLift hValid hF Z hWindows
  filter_upwards [hChart i] with z hz
  intro hcl
  obtain ⟨a, ha, B, hB, hRead⟩ := hz hcl
  -- The very same pointwise transfer serves all shifts and all fiber maps.
  refine ⟨a, ha, B, hB, ?_, hRead⟩
  let Anchor := fun (d : ℕ) (g : ℕ → E.Fiber a ≃L[ℂ] E.Fiber a) =>
    ∃ j : ↥D₀, a.val ∈ O j.val ∧
      ∀ y ∈ B₂, q j.val y = a.val → ∀ C₀ : E.Fiber a ≃ₗᵢ[ℂ] SU2Model,
        Frame j.val (α j.val y) a C₀ →
        ∃ Q : ℕ → Matrix2, (∀ n w, op (Q n) (C₀ w) = C₀ (g n w)) ∧
          CauchySeq (fun n =>
            (u₀ j (ϕ (r (ρ (d + n)))) y : Matrix2) * star (Q n))
  refine assemble_the_actual_shifted_actions_at_one_point
    S Z A₁ a B (fun n => Us i.val (ψ (r (ρ n))) z) Anchor ?_ hRead
  intro k hk
  obtain ⟨d, f, hHerm, hDet, hEq, hAnchors⟩ := hAtoms k
  exact ⟨d, f, hHerm, hDet, hEq, hAnchors a hk⟩

end KnotHolonomy.ProofExecution20261113.OriginalOneRetainedPhysicalFrameSupportsAllAtomsAndTheRelativeReadingsOverEveryCompactSet
