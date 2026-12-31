import KnotHolonomy.ProofExecution20261113.OriginalOneRetainedSequenceCarriesEveryTrueAtomOnItsWholeSupportIncludingEmptyLoopFamilies
import KnotHolonomy.ProofExecution20261113.OriginalEveryRetainedPhysicalAnchorActionPassesToTheActualNormalizedChartOverAlmostEveryPoint
import KnotHolonomy.ProofExecution20261113.OriginalTheLatePhysicalGaugeEquationsOnTheLoopsSupplyTheSameChartActionsForTheAtomSeries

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameRetainedPhysicalCoulombChartsCarryAllCountablyManyActualLoopActions

universe u

private theorem aligned_representatives_on_a_refinement
    {I : Type*} (D₀ : Set I)
    (Us : I → ℕ → Model 4 → SU2)
    (u₀ : ↥D₀ → ℕ → Model 4 → SU2)
    (ψ ϕ ψ₀ κ r ρ : ℕ → ℕ)
    (B₂ : Set (Model 4))
    (hκ : StrictMono κ) (hr : StrictMono r) (hρ : StrictMono ρ)
    (hindex : ∀ n, ψ n = ψ₀ (κ n))
    (hrep : ∀ i n, u₀ i (ϕ n) =ᵐ[(volume : Measure (Model 4)).restrict B₂]
      Us i.val (ψ n)) :
    StrictMono (κ ∘ r ∘ ρ) ∧
    (ψ₀ ∘ (κ ∘ r ∘ ρ)) = (ψ ∘ r ∘ ρ) ∧
    ∀ i n, u₀ i (ϕ (r (ρ n))) =ᵐ[(volume : Measure (Model 4)).restrict B₂]
      Us i.val (ψ₀ ((κ ∘ r ∘ ρ) n)) := by
  refine ⟨hκ.comp (hr.comp hρ), ?_, ?_⟩
  · funext n
    exact (hindex (r (ρ n))).symm
  · intro i n
    have heq : ψ₀ ((κ ∘ r ∘ ρ) n) = ψ (r (ρ n)) :=
      (hindex (r (ρ n))).symm
    rw [heq]
    exact hrep i (r (ρ n))

private theorem transfer_on_the_refined_physical_charts :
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
    ∀ (x : ℕ → S.Configuration) (R : I → ℝ) (A₀ : I → ℕ → Fin 4 → Model 4 → V)
      (L : I → Model 4 ≃L[ℝ] Model 4) (t : I → ℝ) (α : I → Model 4 ≃ₜ Model 4)
      (O : I → Set M) (D₀ : Set I),
      let q := fun i => proj i ∘ α i
      let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      let lifts := fun i (K : Set M) => ((α i) ⁻¹' valid i) ∩ (q i) ⁻¹' K
      D₀.Countable →
      (∀ i, SameOriginalChartRows S x i (R i) (A₀ i)) →
      (∀ i, 0 < t i ∧ (∀ z, α i z = L i ((L i).symm (ctr i) + t i • z)) ∧
        α i '' ClosedBall ⊆ Metric.ball (ctr i) (R i)) →
      (∀ i (K : Set M), IsCompact K → K ⊆ closure (O i) →
        lifts i K ⊆ B₂ ∧ q i '' lifts i K = K) →
      (∀ i, ContinuousOn (q i) B₂) →
      ∀ (Us : I → ℕ → Model 4 → SU2) (ψ ϕ ψ₀ κ r ρ : ℕ → ℕ)
        (u₀ : ↥D₀ → ℕ → Model 4 → SU2),
        let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
        StrictMono κ → StrictMono r → StrictMono ρ →
        (∀ n, ψ n = ψ₀ (κ n)) →
        SameClassicalCoreComparisons S (fun i : ↥D₀ => i.val) (fun i => α i.val)
          (fun i => Us i.val) ψ₀ (fun i => O i.val) →
        (∀ i n, u₀ i (ϕ n) =ᵐ[(volume : Measure (Model 4)).restrict B₂] Us i.val (ψ n)) →
        ∀ i : ↥D₀, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict B₂,
          q i.val z ∈ closure (O i.val) →
          ∃ a : P, q i.val z = a.val ∧
            ∃ A : E.Fiber a ≃ₗᵢ[ℂ] SU2Model, Frame i.val (α i.val z) a A ∧
              ∀ (d : ℕ) (g : ℕ → E.Fiber a ≃L[ℂ] E.Fiber a),
                (∃ j : ↥D₀, a.val ∈ O j.val ∧
                  ∀ y ∈ B₂, q j.val y = a.val → ∀ B : E.Fiber a ≃ₗᵢ[ℂ] SU2Model,
                    Frame j.val (α j.val y) a B →
                    ∃ Q : ℕ → Matrix2, (∀ n w, op (Q n) (B w) = B (g n w)) ∧
                      CauchySeq (fun n => (u₀ j (ϕ (r (ρ (d + n)))) y : Matrix2) * star (Q n))) →
                ∃ M : ℕ → Matrix2, (∀ n w, op (M n) (A w) = A (g n w)) ∧
                  CauchySeq (fun n => (Us i.val (ψ (r (ρ (d + n)))) z : Matrix2) * star (M n)) := by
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
    hG x R A₀ L t α O D₀ q B₂ lifts hCount hRows hScale hLift hCont
    Us ψ ϕ ψ₀ κ r ρ u₀ op hκ hr hρ hindex hComp hrep
  obtain ⟨hs, heq, hu⟩ :=
    aligned_representatives_on_a_refinement D₀ Us u₀ ψ ϕ ψ₀ κ r ρ
      B₂ hκ hr hρ hindex hrep
  have hframe :=
    almost_every_point_of_each_countable_chart_carries_all_the_actual_shifted_anchor_actions_in_its_own_frame
      S hG x R A₀ L t α O D₀ hCount hRows hScale hLift hCont
      Us ψ₀ (κ ∘ r ∘ ρ) (fun i n => u₀ i (ϕ (r (ρ n)))) hs hComp hu
  intro i
  filter_upwards [hframe i] with z hz
  intro hcl
  obtain ⟨a, ha, A, hA, htransfer⟩ := hz hcl
  refine ⟨a, ha, A, hA, ?_⟩
  intro d g hAnchor
  obtain ⟨M₀, hM, hC⟩ := htransfer d g hAnchor
  refine ⟨M₀, hM, ?_⟩
  change CauchySeq (fun n =>
    (Us i.val ((ψ ∘ r ∘ ρ) (d + n)) z : Matrix2) * star (M₀ n))
  rw [← heq]
  exact hC

private theorem assemble_the_actual_shifted_actions_at_one_point :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (Z : ℕ → Atom S) (A : ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
    (q : ASDGeometry.Complement S.completion) (B : S.bundle.Fiber q ≃ₗᵢ[ℂ] SU2Model) (U : ℕ → SU2),
    let E := S.bundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ Anchor : ℕ → (ℕ → E.Fiber q ≃L[ℂ] E.Fiber q) → Prop,
    (∀ i, q ∈ tsupport (Z i).ζ →
      ∃ (d : ℕ) (f : ℕ → ∀ p : ASDGeometry.Complement S.completion, E.Fiber p ≃L[ℂ] E.Fiber p),
        (∀ n p v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) ∧
        (∀ n p v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) ∧
        SameAtomChartEquations S (Z i) (fun n => A (d + n)) f ∧
        Anchor d (fun n => f n q)) →
    (∀ d g, Anchor d g →
      ∃ M : ℕ → Matrix2, (∀ n w, op (M n) (B w) = B (g n w)) ∧
        CauchySeq (fun n => (U (d + n) : Matrix2) * star (M n))) →
    SameLateAlignedAtomActions S Z A q B U := by
  intro Knot disk ν omega S Z A q B U E op Anchor hAtoms hRead
  apply the_same_late_chart_action_on_each_original_atom_suffices_for_the_physical_six_row_criterion
    S Z A q B U
  intro i hi
  obtain ⟨d, f, hHerm, hDet, hEq, hAnchor⟩ := hAtoms i hi
  obtain ⟨M, hM, hC⟩ := hRead d (fun n => f n q) hAnchor
  exact ⟨d, f, M, hHerm, hDet, hEq, Eventually.of_forall hM, hC⟩

theorem one_refinement_and_its_every_subsequence_attach_all_late_atom_actions_in_the_actual_coulomb_frame :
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
        ∀ (p : ℕ → ActualCore S) (A₁ : ℕ → ASDConfiguration.SmoothSU2Connection E),
          (∀ n, (A₁ n).val.val = coreConnection S (p n)) →
          Tendsto (fun n => dist (actualCoreOf S (p n)) (x (ψ (r (ρ n))))) atTop (𝓝 0) →
          ∀ i : ↥D₀, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict B₂,
            q i.val z ∈ closure (O i.val) →
            ∃ a : P, q i.val z = a.val ∧
              ∃ B : E.Fiber a ≃ₗᵢ[ℂ] SU2Model, Frame i.val (α i.val z) a B ∧
                SameLateAlignedAtomActions S Z A₁ a B (fun n => Us i.val (ψ (r (ρ n))) z) := by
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
    all_actual_atoms_have_their_own_tail_equations_and_anchor_readings_on_the_same_retained_sequence
      S hG x R A₀ L t α O D₀ ψ ϕ F u₀ hRows hScale hLift hValid hF
      Z A b hψ hϕ hA hu hlimits
  refine ⟨r, hr, ?_⟩
  intro ρ hρ
  obtain ⟨hψ', hϕ', hSupply⟩ := hRefine ρ hρ
  refine ⟨hψ', hϕ', ?_⟩
  have hChart :=
    transfer_on_the_refined_physical_charts
      S hG x R A₀ L t α O D₀ hCount hRows hScale hLift hCont
      Us ψ ϕ ψ₀ κ r ρ u₀ hκ hr hρ hindex hComp hrep
  intro p A₁ hcore hdist i
  have hAtoms := hSupply p A₁ hcore hdist
  filter_upwards [hChart i] with z hz
  intro hcl
  obtain ⟨a, ha, B, hB, hRead⟩ := hz hcl
  refine ⟨a, ha, B, hB, ?_⟩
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

end KnotHolonomy.ProofExecution20261113.OriginalTheSameRetainedPhysicalCoulombChartsCarryAllCountablyManyActualLoopActions
