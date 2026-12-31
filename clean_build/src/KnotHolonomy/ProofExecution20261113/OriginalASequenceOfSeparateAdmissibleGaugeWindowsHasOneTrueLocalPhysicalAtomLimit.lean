import KnotHolonomy.ProofExecution20261113.OriginalTheFixedPhysicalLoopCoverControlsEveryChosenSupportLiftIncludingTheEmptyTuple
import KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues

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
open OriginalOnePhysicalLiftGivesTheActualLoopEquationAndTheSameGaugeReadingAtEverySupportingPoint OriginalEachActualAtomHasOneLocalGaugeUniformLimitBoundBeforeThePerturbedConnectionIsChosen
set_option maxHeartbeats 703000000
set_option maxRecDepth 154000
set_option synthInstance.maxHeartbeats 5510000
open OriginalEveryAtomHasTheWholeSupportInItsLoopImageOrItsActualTwoFormIsZero OriginalEveryPhysicalLoopLiftInTheCommonAtlasYieldsOneActualLocalEstimateForAllTheGaugedAtomsInTheSequence

open OriginalTheFixedPhysicalLoopCoverControlsEveryChosenSupportLiftIncludingTheEmptyTuple
open private model_bracket_determines_coefficient from
  KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
set_option maxHeartbeats 780000000
set_option maxRecDepth 165000
set_option synthInstance.maxHeartbeats 5200000
set_option synthInstance.maxSize 6144

namespace KnotHolonomy.ProofExecution20261113.OriginalASequenceOfSeparateAdmissibleGaugeWindowsHasOneTrueLocalPhysicalAtomLimit

universe u

private theorem stack_samples :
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
    let _T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    ∀ (x : ℕ → ℕ → S.Configuration) (r : ℕ → ℕ) (i : I)
      (R : ℕ → ℝ) (A : ℕ → ℕ → Fin 4 → E4 → V),
      (∀ n, SameOriginalChartRows S (x n) i (R n) (A n)) →
      (∀ s, i = .inr s → ∀ n, R n = R 0) →
      ∃ D, SameOriginalChartRows S (fun n => x n (r n)) i (R 0) D ∧
        ∀ n j z, z ∈ Metric.ball (ctr i) (R 0) → D n j z = A n (r n) j z := by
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
  intro I C χ T ctr x r i R A rows fixed
  cases i with
  | inl a =>
    let b := ASDDomains.coefficientBasis
    have hsub := (rows 0).2.1
    choose ref H data using fun n => (rows n).2.2
    let D := fun (n : ℕ) (j : Fin 4) (z : E4) => ref 0 j z +
      ∑ l, CovariantWeakSobolev.tensorCoefficient V b (H n (r n)) a ![j] l z • b l
    refine ⟨D, ⟨(rows 0).1, hsub, ref 0, fun n => H n (r n),
      fun n => (data n).1 (r n), (data 0).2.1, (data 0).2.2.1, rfl⟩, ?_⟩
    intro n j z hz
    have hu := hsub (Metric.ball_subset_closedBall hz)
    have heq : ref 0 j z = ref n j z := by
      apply model_bracket_determines_coefficient bracket originalModelCommutatorBilinear_full_value
      apply ContinuousLinearMap.coe_injective
      apply b.ext
      intro l
      apply b.repr.injective
      apply Finsupp.ext
      intro k
      exact ((data 0).2.2.1 z hu j k l).trans ((data n).2.2.1 z hu j k l).symm
    unfold D
    rw [(data n).2.2.2, heq]
  | inr s =>
    refine ⟨fun n => A n (r n), ⟨(rows 0).1, (rows 0).2.1,
      (rows 0).2.2.1, ?_⟩, fun _ _ _ _ => rfl⟩
    intro n
    have hn := (rows n).2.2.2 (r n)
    rw [fixed s rfl n] at hn
    exact hn

theorem the_same_geometry_admits_a_uniform_local_limit_for_actual_approximants_from_arbitrarily_different_admissible_extractions :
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
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    S.GeometryConditions →
    ∀ {Λ : Type} (i : Λ → I) (R : Λ → ℝ)
      (L : Λ → E4 ≃L[ℝ] E4) (t : Λ → ℝ) (α : Λ → E4 ≃ₜ E4)
      (O : Λ → Set M) (X : Λ → Set E4),
      let q := fun j => proj (i j) ∘ α j
      let B₂ := Metric.ball (0 : E4) (1 / 8 : ℝ)
      let e := S4StereographicMetric.basis
      (∀ j,
        let lifts := fun K : Set M => ((α j) ⁻¹' valid (i j)) ∩ (q j) ⁻¹' K
        0 < t j ∧ (∀ z, α j z = L j ((L j).symm (ctr (i j)) + t j • z)) ∧
        (α j) '' ClosedBall ⊆ Metric.ball (ctr (i j)) (R j) ∧
        (∀ K : Set M, IsCompact K → K ⊆ closure (O j) →
          lifts K ⊆ B₂ ∧ q j '' lifts K = K) ∧
        IsOpen (X j) ∧ X j ⊆ B₂) →
      ∀ (p : ℝ), 0 < p → p ≤ 1 → ∀ (nextStep : Prop) (B₀ : ℝ), 0 ≤ B₀ →
    let control := fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (W : Set (Model 4)) (L : ℝ) (f : Model 4 → F) =>
        (∀ x ∈ W, ‖f x‖ ≤ L) ∧
        (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
          ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    ∀ j₀ : Λ,
    let ok := fun (w : ℕ → ActualCore S) (g : E4 → SU2) =>
      ∃ (x : ℕ → S.Configuration) (r : ℕ)
        (A₀ : Λ → ℕ → Fin 4 → E4 → V)
        (A : Λ → Fin 4 → E4 → V) (U : Λ → E4 → SU2)
        (B : Λ → E4 → Fin 4 → V),
        (∀ a : P, ∃ R' A', SameOriginalChartRows S x (.inl a) R' A') ∧
        Tendsto (fun m => dist (actualCoreOf S (w m)) (x r)) atTop (𝓝 0) ∧
        g = U j₀ ∧
        ∀ j, let Q := fun z => (U j z : Matrix2)
             SameOriginalChartRows S x (i j) (R j) (A₀ j) ∧
             (∀ k, ContinuousOn (A j k) (X j)) ∧
             (∀ᵐ z ∂(volume : Measure E4).restrict (X j),
               ∀ k, A j k z = t j • ∑ d : Fin 4, (L j (e k)) d • A₀ j r d (α j z)) ∧
             (ContDiffOn ℝ 1 Q (X j) ∧ ∀ z ∈ X j, ∀ k,
               fderiv ℝ Q z (e k) = Q z * matrixRead (A j k z) -
                 matrixRead (B j z k) * Q z) ∧
             control (X j) B₀ (B j)
    ∀ Z : Atom S,
      (∀ a ∈ originalWholeLoopImage S Z, ∃ j, ∃ y ∈ X j, q j y = a.val) →
      ∀ y ∈ X j₀, ∀ a ∈ tsupport Z.ζ, q j₀ y = a.val →
      ∀ (w : ℕ → ℕ → ActualCore S) (g : ℕ → E4 → SU2)
        (A₁ : ℕ → ℕ → ASDConfiguration.SmoothSU2Connection E)
        (T₁ : ℕ → ℕ → ASDClosedGraph.TwoForm E),
        (∀ n, ok (w n) (g n)) →
        (∀ n m, (A₁ n m).val.val = coreConnection S (w n m)) →
        (∀ n m, fixedPhysicalAtomRead S Z (A₁ n m) (T₁ n m)) →
        ∀ k l : Fin 4,
        ∃ r C₀ : ℝ, 0 < r ∧ 0 < C₀ ∧
          ∀ n, ∃ f : E4 → V,
            (∀ z ∈ Metric.ball y r, Tendsto (fun m => actualAd (g n z)
              (read (i j₀) (T₁ n m) (α j₀ z) k l)) atTop (𝓝 (f z))) ∧
            control (Metric.ball y r) C₀ f := by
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
  intro I C χ T ctr proj read valid M hG Λ i R L t α O X q B₂ e hgeo
    p hp hp1 nextStep B₀ hB₀ control j₀ ok Z hcover y hy a ha hq
    w g A₁ T₁ hok hcore hactual k l
  choose x r A₀ A U B data using hok
  have ordinary (v : P) : ∃ ρ D,
      SameOriginalChartRows S (fun n => x n (r n)) (.inl v) ρ D := by
    choose ρ D hd using fun n => (data n).1 v
    obtain ⟨F, hF, _⟩ := stack_samples S x r (.inl v) ρ D hd (by
      intro s hs
      cases hs)
    exact ⟨ρ 0, F, hF⟩
  choose ρ F hF using ordinary
  have chart (j : Λ) := stack_samples S x r (i j) (fun _ => R j)
    (fun n => A₀ n j) (fun n => ((data n).2.2.2 j).1) (fun _ _ _ => rfl)
  choose D hD using chart
  have hg : g = fun n => U n j₀ := funext fun n => (data n).2.2.1
  rw [hg]
  refine any_point_of_the_support_in_any_one_of_the_covering_windows_has_a_uniform_local_limit_of_the_actual_approximants
    S hG Z (fun n => x n (r n)) i R D L t α O X ρ F
    (fun j n => A n j) (fun j n => U n j) (fun j n => B n j)
    hF hcover ?_ w A₁ T₁ hcore (fun n => (data n).2.1) hactual
    p hp hp1 nextStep B₀ hB₀ (fun j n => ((data n).2.2.2 j).2.2.2.2)
    j₀ y hy a ha hq k l
  intro j
  obtain ⟨ht, hα, himage, hlifts, hopen, hsub⟩ := hgeo j
  refine ⟨(hD j).1, ht, hα, himage, hlifts, hopen, hsub,
    fun n => ((data n).2.2.2 j).2.1, ?_, fun n => ((data n).2.2.2 j).2.2.2.1⟩
  apply ae_all_iff.mpr
  intro n
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hopen.measurableSet,
    ((data n).2.2.2 j).2.2.1] with z hz hval
  intro k'
  have hclosed : z ∈ ClosedBall :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1) (hsub hz))
  have hinside := himage (Set.mem_image_of_mem (α j) hclosed)
  refine (hval k').trans (congrArg (fun v : V => t j • v) ?_)
  apply Finset.sum_congr rfl
  intro d _
  rw [(hD j).2 n d (α j z) hinside]

end KnotHolonomy.ProofExecution20261113.OriginalASequenceOfSeparateAdmissibleGaugeWindowsHasOneTrueLocalPhysicalAtomLimit
