import KnotHolonomy.ProofExecution20261113.OriginalEachCompactEndWindowYieldsTheOriginalTorusEquationAndOneCommonTestPointGauge
import KnotHolonomy.ProofExecution20261113.OriginalAControllingEndFrameOnOneCompactWindowSufficesForTheActualAlignedSingleGradient
import KnotHolonomy.ProofExecution20261113.OriginalEachActualEndTorusHasSimultaneousUniformVelocitiesInTheLiftAndTheOrdinaryChart
import KnotHolonomy.ProofExecution20261113.OriginalEveryDominatedSeriesHasAlignedSpatialLimitsFromItsActualSingleGenerators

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
open private physical_action_in_the_rotated_frame rotate_the_section_derivative from
  KnotHolonomy.ProofExecution20261113.OriginalEachPhysicalChosenWindowGivesTheActualTransportOfEveryLoopInItsOpenNeighborhood
open private ordinary_velocity from
  KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryPatchAlongTheActualLoopHasTheSameReferenceAndDirectionalReadingAsTheLimit
set_option maxHeartbeats 164000000
set_option maxRecDepth 74000
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput)
open private endSlice from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open OriginalEveryActualWindowHasOneNormalizedPatchGivingTheFullTwoVelocityEstimateOnEverySmoothCurve OriginalTheTrueEndWindowsAndVanishingCoreGapsGiveOneUniformEquationOnEveryActualTorus OriginalEachActualEndTorusHasSimultaneousUniformVelocitiesInTheLiftAndTheOrdinaryChart
set_option maxHeartbeats 196000000
open OriginalOneAlignedSubsequenceGivesAllActualAtomWindowsTheirOwnCauchyGaugeRatios
open private reindex_physical_rows all_small_lifts_in_one_window restrict_physical_samples offset_core_convergence from
  KnotHolonomy.ProofExecution20261113.OriginalEachRetainedCompactGaugeHasTheActualLoopEquationsAndTheSameAnchorActions
open OriginalOnePhysicalWindowCoverOfAnEndTorusSuppliesItsCorrectedGaugeEquationForAllActualRestrictions
set_option maxHeartbeats 223000000
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (SmoothGradientOutput)
open OriginalEveryDominatedSeriesHasAlignedSpatialLimitsFromItsActualSingleGenerators
open OriginalEachCompactEndWindowYieldsTheOriginalTorusEquationAndOneCommonTestPointGauge OriginalAControllingEndFrameOnOneCompactWindowSufficesForTheActualAlignedSingleGradient
set_option maxHeartbeats 247000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAllOriginalEndGradientReadingsAreCauchyInThePrescribedPhysicalFrameForOneFixedWeightBudget

universe u

-- The choice is made at the knot and cone angle. In particular it cannot
-- depend on a disk, the family, a window or the eventual sequence of gauges.
private theorem simultaneous_end_budgets
    (Knot : Representative) (ν : ℕ) (hν : 0 < (ν : ℝ)) :
    ∃ D : ∀ side : Bool, IntrinsicGenerator (ASDGeometry.endKnot (K := Knot) side) → ℝ,
      (∀ side g, 0 ≤ D side g) ∧
      ∀ (side : Bool) (P : WeightedFamily (ASDGeometry.endKnot (K := Knot) side)),
        (∀ i, D side (P.generator i) ≤ P.weight i) →
        ∀ (V₀ : SmoothGradientOutput ν P)
          (A : ℕ → SmoothConnection (ASDGeometry.endKnot (K := Knot) side))
          (y : Complement (ASDGeometry.endKnot (K := Knot) side))
          (v : TangentSpace (𝓡 3) y) (K : ℕ → SU2),
          let read := fun (a : Perturbation) (n : ℕ) =>
            (K n : Matrix2) * (V₀.gradient a (A n)).val y v * star (K n : Matrix2)
          (∀ k : ℕ, CauchySeq (read (lp.single 1 k (P.weight k)))) →
          ∀ a : Perturbation, CauchySeq (read a) := by
  have h := fun side : Bool =>
    all_actual_weighted_gradient_readings_are_cauchy_as_soon_as_each_single_generator_is
      (ASDGeometry.endKnot (K := Knot) side) ν hν
  exact ⟨fun side => Classical.choose (h side),
    fun side => (Classical.choose_spec (h side)).1,
    fun side => (Classical.choose_spec (h side)).2⟩

-- The base point need not lie on the torus. Adjoin it to the actual
-- compact image before requesting a single gauge on the resulting set.
private theorem compact_torus_with_base_point
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (side : Bool) (r : Completion.PositiveTime)
    (g : IntrinsicGenerator (ASDGeometry.endKnot (K := Knot) side)) :
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let Z := Complement (ASDGeometry.endKnot (K := Knot) side)
    let b := endSlice S.completion side r
    let I₀ := Icc (0 : ℝ) 1
    let Δ := {z : ℂ | ‖z‖ ≤ 1}
    let Y := ULift.{u} (Fin g.arity × ↥Δ × ↥I₀)
    let τ := fun y : Y => y.down.2.2.val
    let β := fun y : Y => g.tori.curve y.down.1 y.down.2.1.val
    let γ := fun y : Y => b ∘ β y
    let p₀ := fun y : Y => γ y (τ y)
    ∀ y : Z, ∃ K₀ : Set (Completion.Ambient disk),
      IsCompact K₀ ∧ (b y).val ∈ K₀ ∧ ∀ v : Y, (p₀ v).val ∈ K₀ := by
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro Z b I₀ Δ Y τ β γ p₀ y
  have hcompact : IsCompact (range (fun v : Y => (p₀ v).val)) :=
    (the_same_compact_family_of_end_curves_has_one_choice_of_patches_and_two_uniformly_bounded_velocities
      S side r g).2.2.1
  refine ⟨insert (b y).val (range (fun v : Y => (p₀ v).val)),
    hcompact.insert _, Set.mem_insert _ _, ?_⟩
  intro v
  exact Set.mem_insert_of_mem _ (Set.mem_range_self v)

-- Each generator may require its own offset. Restore its finite prefix
-- before the dominated series argument combines different generators.
private theorem recover_original_reading
    (read : ℕ → Matrix2) (d : ℕ)
    (h : CauchySeq (fun n => read (d + n))) :
    CauchySeq read := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h ε hε
  refine ⟨d + N, ?_⟩
  intro m hm n hn
  have h₁ : N ≤ m - d := by omega
  have h₂ : N ≤ n - d := by omega
  have hm' : d + (m - d) = m := by omega
  have hn' : d + (n - d) = n := by omega
  have hdist : dist (read (d + (m - d))) (read (d + (n - d))) < ε :=
    hN (m - d) h₁ (n - d) h₂
  rw [hm', hn'] at hdist
  exact hdist

theorem a_budget_before_the_choice_of_family_suffices_for_the_aligned_gradient_of_every_actual_perturbation :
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
    ∀ (x : ℕ → S.Configuration) (p : ℕ → ActualCore S) (A₁ : ℕ → ASDConfiguration.SmoothSU2Connection E)
      (R : I → ℝ) (A₀ : I → ℕ → Fin 4 → Model 4 → V)
      (L : I → Model 4 ≃L[ℝ] Model 4) (t : I → ℝ) (α : I → Model 4 ≃ₜ Model 4)
      (O : I → Set M) (D₀ : Set I) (ψ ϕ : ℕ → ℕ)
      (F : ↥D₀ → ℕ → Fin 4 → Model 4 → V) (u₀ : ↥D₀ → ℕ → Model 4 → SU2),
      let q := fun i => proj i ∘ α i
      let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      let lifts := fun i (K : Set M) => ((α i) ⁻¹' valid i) ∩ (q i) ⁻¹' K
      let e := S4StereographicMetric.basis
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      (∀ n, (A₁ n).val.val = coreConnection S (p n)) →
      Tendsto (fun n => dist (actualCoreOf S (p n)) (x (ψ n))) atTop (𝓝 0) →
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
      (∀ K₀ : Set M, IsCompact K₀ → SameActualCauchyWindows S D₀ α O ψ F ϕ u₀ K₀) →
      ∀ (side : Bool) (r : Completion.PositiveTime) (ht : 1 < r.val)
        (R₁ : ∀ n, EndRestrictionOutput S (coreConnection S (p n))),
        let Z := Complement (ASDGeometry.endKnot (K := Knot) side)
        let b := endSlice S.completion side r
        let C := fun y => ASDReference.endCoefficient E side (b y)
        ∀ (y : Z) (A : E.Fiber (b y) ≃ₗᵢ[ℂ] SU2Model) (U K : ℕ → SU2),
          (∀ n w, op (K n : Matrix2) (C y w) =
            C y (A.symm (op (U n : Matrix2) (A w)))) →
          (∀ (d : ℕ) (g : ℕ → E.Fiber (b y) ≃L[ℂ] E.Fiber (b y)),
            (∃ j : ↥D₀, (b y).val ∈ O j.val ∧
              ∀ z ∈ B₂, q j.val z = (b y).val → ∀ B : E.Fiber (b y) ≃ₗᵢ[ℂ] SU2Model,
                Frame j.val (α j.val z) (b y) B →
                ∃ Q : ℕ → Matrix2, (∀ n w, op (Q n) (B w) = B (g n w)) ∧
                  CauchySeq (fun n => (u₀ j (ϕ (d + n)) z : Matrix2) * star (Q n))) →
            ∃ M₀ : ℕ → Matrix2, (∀ n w, op (M₀ n) (A w) = A (g n w)) ∧
              CauchySeq (fun n => (U (d + n) : Matrix2) * star (M₀ n))) →
          ∀ (P₀ : WeightedFamily (ASDGeometry.endKnot (K := Knot) side)),
            (∀ i, D side (P₀.generator i) ≤ P₀.weight i) →
            ∀ (V₀ : SmoothGradientOutput ν P₀) (a : Perturbation) (v : TangentSpace (𝓡 3) y),
              CauchySeq (fun n => (K n : Matrix2) *
                (V₀.gradient a ((R₁ n).connection side r ht)).val y v * star (K n : Matrix2)) := by
  intro Knot ν hν
  obtain ⟨D, hD, hseries⟩ := simultaneous_end_budgets Knot ν hν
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
  intro I C₀ χ T ctr proj obs valid M Frame hgeom
    x p A₁ R A₀ L t α O D₀ ψ ϕ F u₀ q B₂ lifts e op
    hcore hdist hrows hscale hlifts hvalid hF hwindows
    side r ht R₁ Z b C y A U K hK hrelative P₀ hweight V₀ a v
  let conn := fun n => (R₁ n).connection side r ht
  let read := fun (c : Perturbation) (n : ℕ) =>
    (K n : Matrix2) * (V₀.gradient c (conn n)).val y v * star (K n : Matrix2)
  refine hseries side P₀ hweight V₀ conn y v K ?_ a
  intro k
  let g := P₀.generator k
  obtain ⟨K₀, hcompact, hy, htorus⟩ :=
    compact_torus_with_base_point S side r g y
  obtain ⟨d, W, f, hopen, hyW, hHerm, hDet, hcont, hanchor, heq⟩ :=
    the_shifted_compact_window_carries_the_actual_torus_and_all_its_anchor_readings_at_the_given_point
      S hgeom x p A₁ R A₀ L t α O D₀ ψ ϕ F u₀
      hcore hdist hrows hscale hlifts hvalid hF
      side r ht g R₁ y K₀ hy htorus (hwindows K₀ hcompact)
  -- Use the very same total-space map at the anchor and on the torus.
  -- The comparison yields matrices in the prescribed frame A.
  obtain ⟨M₀, hM, hratio⟩ := hrelative d (fun n => f n (b y)) hanchor
  refine recover_original_reading (read (lp.single 1 k (P₀.weight k))) d ?_
  exact the_same_actual_closed_disk_and_test_point_control_the_single_gradient_in_the_preassigned_frame
    S side r W f hopen hHerm hDet hcont hν P₀ k
    (fun n => conn (d + n)) y A (fun n => U (d + n)) (fun n => K (d + n))
    M₀ hyW (fun n => hK (d + n)) hM hratio heq V₀ v

end KnotHolonomy.ProofExecution20261113.OriginalAllOriginalEndGradientReadingsAreCauchyInThePrescribedPhysicalFrameForOneFixedWeightBudget
