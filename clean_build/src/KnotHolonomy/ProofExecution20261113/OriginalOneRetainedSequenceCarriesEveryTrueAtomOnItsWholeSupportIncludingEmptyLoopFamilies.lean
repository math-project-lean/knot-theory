import KnotHolonomy.ProofExecution20261113.OriginalEachRetainedCompactGaugeHasTheActualLoopEquationsAndTheSameAnchorActions
import KnotHolonomy.ProofExecution20261113.OriginalOneAlignedSubsequenceGivesAllActualAtomWindowsTheirOwnCauchyGaugeRatios
import KnotHolonomy.ProofExecution20261113.OriginalTheActualAlignedSubsequenceHasCoulombGaugeRatiosWithClassicalLimits
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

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
open private originalWholeLoopImage_isCompact from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy
set_option maxHeartbeats 236000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneRetainedSequenceCarriesEveryTrueAtomOnItsWholeSupportIncludingEmptyLoopFamilies

universe u

private theorem compact_support_and_whole_loop_image :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S),
    IsCompact (Subtype.val '' (tsupport X.ζ ∪ originalWholeLoopImage S X)) := by
  intro Knot disk ν omega S X
  have hs : IsCompact (tsupport X.ζ) :=
    X.compactζ.isCompact
  have hl : IsCompact (originalWholeLoopImage S X) :=
    originalWholeLoopImage_isCompact S X
  exact (hs.union hl).image continuous_subtype_val

-- Neither inclusion requires a choice of a loop index.
private theorem support_and_loop_points_in_ambient_image :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S),
    let K : Set (Completion.Ambient disk) :=
      Subtype.val '' (tsupport X.ζ ∪ originalWholeLoopImage S X)
    (∀ a ∈ originalWholeLoopImage S X, a.val ∈ K) ∧
      (∀ a ∈ tsupport X.ζ, a.val ∈ K) := by
  intro Knot disk ν omega S X K
  constructor
  · intro a ha
    exact ⟨a, Or.inr ha, rfl⟩
  · intro a ha
    exact ⟨a, Or.inl ha, rfl⟩

private theorem retain_windows_for_supports_and_whole_loops :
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
    ∀ Z : ℕ → Atom S,
      let K : ℕ → Set (Completion.Ambient disk) := fun k =>
        Subtype.val '' (tsupport (Z k).ζ ∪ originalWholeLoopImage S (Z k))
      ∃ r : ℕ → ℕ, StrictMono r ∧
        ∀ ρ : ℕ → ℕ, StrictMono ρ →
          StrictMono (ψ ∘ r ∘ ρ) ∧ StrictMono (ϕ ∘ r ∘ ρ) ∧
          ∀ k, SameActualCauchyWindows S D₀ α O (ψ ∘ r ∘ ρ) F (ϕ ∘ r ∘ ρ) u₀ (K k) := by
  intro Knot disk ν omega S D₀ α O ψ F ϕ u₀ A a B₀ e
    hψ hϕ hA hu hlimits Z K
  have hK : ∀ k, IsCompact (K k) := by
    intro k
    exact compact_support_and_whole_loop_image S (Z k)
  exact
    all_countably_many_compact_cores_have_compatible_physical_gauges_along_a_single_retained_sequence
      S D₀ α O ψ F ϕ u₀ A a hψ hϕ hA hu hlimits K hK

private theorem recover_at_every_support_on_a_fixed_refinement :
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
      ∀ Z : ℕ → Atom S,
        let K : ℕ → Set M := fun k =>
          Subtype.val '' (tsupport (Z k).ζ ∪ originalWholeLoopImage S (Z k))
        (∀ k, SameActualCauchyWindows S D₀ α O ψ F ϕ u₀ (K k)) →
        ∀ k : ℕ,
        ∃ (d : ℕ) (f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
          (∀ n p v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) ∧
          (∀ n p v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) ∧
          SameAtomChartEquations S (Z k) (fun n => A₁ (d + n)) f ∧
          ∀ a : P, a ∈ tsupport (Z k).ζ → ∃ j : ↥D₀, a.val ∈ O j.val ∧
            ∀ y ∈ B₂, q j.val y = a.val → ∀ B : E.Fiber a ≃ₗᵢ[ℂ] SU2Model,
              Frame j.val (α j.val y) a B →
              ∃ Q : ℕ → Matrix2, (∀ n w, op (Q n) (B w) = B (f n a w)) ∧
                CauchySeq (fun n => (u₀ j (ϕ (d + n)) y : Matrix2) * star (Q n)) := by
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
    hG x p A₁ R A₀ L t α O D₀ ψ ϕ F u₀ q B₂ lifts e op
    hcore hdist hRows hScale hLift hValid hF Z K hWindows k
  have hcover :
      (∀ a ∈ originalWholeLoopImage S (Z k), a.val ∈ K k) ∧
      (∀ a ∈ tsupport (Z k).ζ, a.val ∈ K k) :=
    support_and_loop_points_in_ambient_image S (Z k)
  obtain ⟨d, f, hHerm, hDet, hEq, hAnchor⟩ :=
    each_atom_supported_on_a_retained_core_has_the_true_loop_equations_and_cauchy_ratios_on_every_lift_of_a_selected_anchor
      S hG x p A₁ R A₀ L t α O D₀ ψ ϕ F u₀
      hcore hdist hRows hScale hLift hValid hF
      (Z k) (K k) hcover.1 (hWindows k)
  refine ⟨d, f, hHerm, hDet, hEq, ?_⟩
  intro a ha
  exact hAnchor a (hcover.2 a ha)

theorem all_actual_atoms_have_their_own_tail_equations_and_anchor_readings_on_the_same_retained_sequence :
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
          ∀ k : ℕ,
        ∃ (d : ℕ) (f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
          (∀ n p v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) ∧
          (∀ n p v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) ∧
          SameAtomChartEquations S (Z k) (fun n => A₁ (d + n)) f ∧
          ∀ a : P, a ∈ tsupport (Z k).ζ → ∃ j : ↥D₀, a.val ∈ O j.val ∧
            ∀ y ∈ B₂, q j.val y = a.val → ∀ B : E.Fiber a ≃ₗᵢ[ℂ] SU2Model,
              Frame j.val (α j.val y) a B →
              ∃ Q : ℕ → Matrix2, (∀ n w, op (Q n) (B w) = B (f n a w)) ∧
                CauchySeq (fun n => (u₀ j (ϕ (r (ρ (d + n)))) y : Matrix2) * star (Q n)) := by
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
    hRows hScale hLift hValid hF Z A b hψ hϕ hA hu hlimits
  obtain ⟨r, hr, hRefine⟩ :=
    retain_windows_for_supports_and_whole_loops
      S D₀ α O ψ F ϕ u₀ A b hψ hϕ hA hu hlimits Z
  refine ⟨r, hr, ?_⟩
  intro ρ hρ
  obtain ⟨hψ', hϕ', hWindows⟩ := hRefine ρ hρ
  refine ⟨hψ', hϕ', ?_⟩
  intro p A₁ hcore hdist
  exact recover_at_every_support_on_a_fixed_refinement
    S hG x p A₁ R A₀ L t α O D₀ (ψ ∘ r ∘ ρ) (ϕ ∘ r ∘ ρ) F u₀
    hcore hdist hRows hScale hLift hValid hF Z hWindows

end KnotHolonomy.ProofExecution20261113.OriginalOneRetainedSequenceCarriesEveryTrueAtomOnItsWholeSupportIncludingEmptyLoopFamilies
