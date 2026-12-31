import KnotHolonomy.ProofExecution20261113.OriginalEveryActualWindowHasOneNormalizedPatchGivingTheFullTwoVelocityEstimateOnEverySmoothCurve
import KnotHolonomy.ProofExecution20261113.OriginalTheTrueEndWindowsAndVanishingCoreGapsGiveOneUniformEquationOnEveryActualTorus
import KnotHolonomy.ProofExecution20261113.OriginalEachActualEndTorusHasSimultaneousUniformVelocitiesInTheLiftAndTheOrdinaryChart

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalWindowCoverOfAnEndTorusSuppliesItsCorrectedGaugeEquationForAllActualRestrictions

universe u

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

/-- Choose the window and its lift together. This also works for an empty
parameter space and requires no points in any unused window. -/
private theorem choose_lifted_centers
    {Y W M : Type*} (p : Y → M) (q : W → Model 4 → M)
    (X : W → Set (Model 4))
    (h : ∀ y, ∃ j, ∃ z ∈ X j, q j z = p y) :
    ∃ (ρ : Y → W) (z : Y → Model 4),
      (∀ y, z y ∈ X (ρ y)) ∧ (∀ y, q (ρ y) (z y) = p y) := by
  choose ρ z hz he using h
  exact ⟨ρ, z, hz, he⟩

/-- Select a single family of patches, retaining the full pointwise
conclusion. In particular the curve crossing a patch need not be the
curve used to choose its center. -/
private theorem select_centered_patches
    {Y P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (p : Y → P) (X : Y → Set (Model 4))
    (R : Y → Set P → (P → Model 4) → P → (P → ℝ) → ℝ → Prop)
    (h : ∀ y, ∃ (U : Set P) (H : P → Model 4) (a : P) (θ : P → ℝ) (C : ℝ),
      IsOpen U ∧ p y ∈ U ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ H U ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ (extChartAt (𝓡 4) (p y)) U ∧
      MapsTo H U (X y) ∧ R y U H a θ C) :
    ∃ (U : Y → Set P) (H : Y → P → Model 4) (a : Y → P)
      (θ : Y → P → ℝ) (C : Y → ℝ),
      (∀ j, IsOpen (U j)) ∧ (∀ y, ∃ j, p y ∈ U j) ∧
      (∀ j, ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ (H j) (U j)) ∧
      (∀ j, ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ (extChartAt (𝓡 4) (p j)) (U j)) ∧
      (∀ j, MapsTo (H j) (U j) (X j)) ∧
      ∀ j, R j (U j) (H j) (a j) (θ j) (C j) := by
  choose U H a θ C hs using h
  refine ⟨U, H, a, θ, C, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun j => (hs j).1
  · exact fun y => ⟨y, (hs y).2.1⟩
  · exact fun j => (hs j).2.2.1
  · exact fun j => (hs j).2.2.2.1
  · exact fun j => (hs j).2.2.2.2.1
  · exact fun j => (hs j).2.2.2.2.2

/-- Specialize the estimate to the given sequence of smooth connections.
All factors, including the ordinary speed and the true distance, are
evaluated at the same parameter and sequence index. -/
private theorem restrict_error_to_actual_cores
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    ∀ (x : ℕ → S.Configuration) (p : ℕ → ActualCore S)
      (A : ℕ → ASDConfiguration.SmoothSU2Connection E),
      (∀ n, (A n).val.val = coreConnection S (p n)) →
      ∀ (a : P) (θ : P → ℝ) (y : P) (u : TangentSpace (𝓡 4) y)
        (M : ℕ → Matrix2) (C : ℝ) (w : E4),
        (∀ n (b : ActualCore S) (F : ASDConfiguration.SmoothSU2Connection E),
          F.val.val = coreConnection S b →
          ‖cutColumnMatrix E a θ F y u - M n‖ ≤
            C * (∑ k : Fin 4, ‖w k‖) * dist (actualCoreOf S b) (x n)) →
        ∀ n, ‖cutColumnMatrix E a θ (A n) y u - M n‖ ≤
          C * (∑ k : Fin 4, ‖w k‖) * dist (actualCoreOf S (p n)) (x n) := by
  intro G E P x p A hA a θ y u M C w h n
  exact h n (p n) (A n) (hA n)

theorem each_actual_covered_torus_has_the_uniformly_cauchy_coefficients_of_its_original_end_equation :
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
      (O : I → Set M),
      let q := fun i => proj i ∘ α i
      let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      let lifts := fun i (K : Set M) => ((α i) ⁻¹' valid i) ∩ (q i) ⁻¹' K
      let e := S4StereographicMetric.basis
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      (∀ n, (A₁ n).val.val = coreConnection S (p n)) →
      Tendsto (fun n => dist (actualCoreOf S (p n)) (x n)) atTop (𝓝 0) →
      (∀ i, SameOriginalChartRows S x i (R i) (A₀ i)) →
      (∀ i, 0 < t i ∧ (∀ z, α i z = L i ((L i).symm (ctr i) + t i • z)) ∧
        α i '' ClosedBall ⊆ Metric.ball (ctr i) (R i)) →
      (∀ i (K : Set M), IsCompact K → K ⊆ closure (O i) →
        lifts i K ⊆ B₂ ∧ q i '' lifts i K = K) →
      ∀ (side : Bool) (r : Completion.PositiveTime) (ht : 1 < r.val)
        (g : IntrinsicGenerator (ASDGeometry.endKnot (K := Knot) side))
        (R₁ : ∀ n, EndRestrictionOutput S (coreConnection S (p n))),
        let Z := Complement (ASDGeometry.endKnot (K := Knot) side)
        let b := endSlice S.completion side r
        let I₀ := Icc (0 : ℝ) 1
        let Δ := {z : ℂ | ‖z‖ ≤ 1}
        let Y := ULift.{u} (Fin g.arity × ↥Δ × ↥I₀)
        let τ := fun y : Y => y.down.2.2.val
        let β := fun y : Y => g.tori.curve y.down.1 y.down.2.1.val
        let γ := fun y : Y => b ∘ β y
        let p₀ := fun y : Y => γ y (τ y)
      ∀ (W : Type u) [Finite W] (σ : W → I) (X : W → Set (Model 4))
        (Q : W → ℕ → Model 4 → Matrix2)
        (A B : W → ℕ → Fin 4 → Model 4 → V) (C₁ : W → Fin 4 → Model 4 → V)
        (f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
        (∀ v : Y, ∃ j, ∃ y ∈ X j, q (σ j) y = (p₀ v).val) →
        (∀ j, IsOpen (X j) ∧ X j ⊆ B₂) →
        (∀ n p v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) →
        (∀ n p v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) →
        (∀ j n, ContDiffOn ℝ 1 (Q j n) (X j) ∧
          ∀ z ∈ X j, ∀ p : P, q (σ j) z = p.val → ∀ A₂ : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
            Frame (σ j) (α (σ j) z) p A₂ → ∀ v, op (Q j n z) (A₂ v) = A₂ (f n p v)) →
        (∀ j n k, ContinuousOn (A j n k) (X j)) →
        (∀ j, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict (X j),
          ∀ n k, A j n k z = t (σ j) • ∑ i : Fin 4, (L (σ j) (e k)) i • A₀ (σ j) n i (α (σ j) z)) →
        (∀ j n k z, z ∈ X j →
          fderiv ℝ (Q j n) z (e k) + matrixRead (B j n k z) * Q j n z =
            Q j n z * matrixRead (A j n k z)) →
        (∀ j k, TendstoUniformlyOn (fun n => B j n k) (C₁ j k) atTop (X j)) →
        ∀ G₁ : ℕ → Z → SU2,
          (∀ n y z, op (G₁ n y : Matrix2) (ASDReference.endCoefficient E side (b y) z) =
            ASDReference.endCoefficient E side (b y) (f n (b y) z)) →
          ∃ H : ℕ → Y → Matrix2,
            (∀ n y, HasDerivWithinAt (fun s => (G₁ n (β y s) : Matrix2))
              ((G₁ n (β y (τ y)) : Matrix2) *
                ((R₁ n).connection side r ht).val (β y (τ y)) (realCurveTangent (𝓡 3) (β y) (τ y)) -
                  H n y * (G₁ n (β y (τ y)) : Matrix2)) I₀ (τ y)) ∧
            (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y, ‖H m y - H n y‖ < ε) := by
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
  intro I C χ T ctr proj obs valid M Frame hG
    x p A₁ R A₀ L t α O q B₂ lifts e op hcore hlim hrows hscale hlifts
    side r ht g R₁ Z b I₀ Δ Y τ β γ p₀
    W instW σ X Q A B C₁ f hcov hX hHerm hDet hQ hA hae hdiff hB
  obtain ⟨_, hγ, _, _⟩ :=
    the_same_compact_family_of_end_curves_has_one_choice_of_patches_and_two_uniformly_bounded_velocities
      S side r g
  obtain ⟨ρ, z, hz, hbase⟩ :=
    choose_lifted_centers (fun y : Y => (p₀ y).val) (fun j => q (σ j)) X hcov
  let data := fun (j : Y) (U : Set P) (H : P → E4) (a : P) (θ : P → ℝ) (D : ℝ) =>
    let K := restrictedFrame E a
    (∀ k, ASDConfiguration.SmoothSection E (cutColumn E a θ k)) ∧
    (∀ u ∈ U, θ =ᶠ[𝓝 u] (fun _ => 1)) ∧
    ∀ (c : ℝ → P) (s : ℝ), ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ c → c s ∈ U →
      ∀ v w : E4,
        HasDerivAt (fun t => H (c t)) v s →
        HasDerivAt (fun t => χ (p₀ j) (c t)) w s →
        ∃ (T : ℝ → Matrix2 →L[ℝ] Matrix2) (dT : Matrix2 →L[ℝ] Matrix2) (r₀ : Matrix2),
          HasDerivAt T dT s ∧
          (∀ M, dT M = T s M * r₀ - r₀ * T s M) ∧
          (∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧
            ∀ M, T s M = D * M * star D) ∧
          (∀ n, ∀ᶠ t in 𝓝 s, ∀ z,
            op (T t (Q (ρ j) n (H (c t)))) (K (c t) z) = K (c t) (f n (c t) z)) ∧
          ∀ (n : ℕ) (p : ActualCore S) (F : ASDConfiguration.SmoothSU2Connection E),
            F.val.val = coreConnection S p →
            ‖cutColumnMatrix E a θ F (c s) (realCurveTangent (𝓡 4) c s) -
              (T s (∑ k : Fin 4, v k • matrixRead (A (ρ j) n k (H (c s)))) + r₀)‖ ≤
                D * (∑ k : Fin 4, ‖w k‖) * dist (actualCoreOf S p) (x n)
  have hlocal := fun j : Y =>
    each_physical_window_has_the_corrected_gauge_equation_and_the_core_error_for_the_two_actual_velocities
      S hG x (σ (ρ j)) (R (σ (ρ j))) (A₀ (σ (ρ j))) (L (σ (ρ j))) (t (σ (ρ j)))
        (α (σ (ρ j))) (O (σ (ρ j))) (X (ρ j)) (z j) (p₀ j)
        (R (.inl (p₀ j))) (A₀ (.inl (p₀ j))) (hrows (σ (ρ j))) (hrows (.inl (p₀ j)))
        (hscale (σ (ρ j))).1 (hscale (σ (ρ j))).2.1 (hscale (σ (ρ j))).2.2
        (hlifts (σ (ρ j))) (hX (ρ j)).1 (hX (ρ j)).2 (hz j) (hbase j)
        (A (ρ j)) (Q (ρ j)) f (hA (ρ j)) (hae (ρ j)) hHerm hDet
        (fun n => (hQ (ρ j) n).2)
  obtain ⟨U, H, a, θ, D, ho, hcover, hH, hχ, hmap, hdata⟩ :=
    select_centered_patches p₀ (fun j => X (ρ j)) data hlocal
  let δ := fun n => dist (actualCoreOf S (p n)) (x n)
  let F := fun n => coreConnection S (p n)
  let ordinary := fun j : Y => fun u : P => χ (p₀ j) u
  refine the_two_velocity_bounds_and_the_actual_unitary_changes_give_one_end_equation_on_the_whole_torus
    S side r ht g W X Q A B C₁ A₁ F R₁ f δ
      (fun j => (hX j).1) (fun j n => (hQ j n).1) hdiff hB hcore
      (fun _ => dist_nonneg) hlim Y ρ U H ordinary a θ D ho hH hχ hcover hmap
      (fun j => (hdata j).1) (fun j => (hdata j).2.1) ?_
  intro j y hy v w hv hw
  obtain ⟨T₀, dT, r₀, hd, hcomm, hunit, haction, herror⟩ :=
    (hdata j).2.2 (γ y) (τ y) (hγ y) hy v w hv hw
  refine ⟨T₀, dT, r₀, hd, hcomm, hunit, haction, ?_⟩
  let M₀ := fun n =>
    T₀ (τ y) (∑ k : Fin 4, v k • matrixRead (A (ρ j) n k (H j (p₀ y)))) + r₀
  exact restrict_error_to_actual_cores S x p A₁ hcore (a j) (θ j) (p₀ y)
    (realCurveTangent (𝓡 4) (γ y) (τ y)) M₀ (D j) w herror

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalWindowCoverOfAnEndTorusSuppliesItsCorrectedGaugeEquationForAllActualRestrictions
