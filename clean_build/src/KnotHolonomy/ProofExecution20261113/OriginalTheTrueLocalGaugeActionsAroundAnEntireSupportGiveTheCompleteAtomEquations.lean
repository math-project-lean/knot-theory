import KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryPatchAlongTheActualLoopHasTheSameReferenceAndDirectionalReadingAsTheLimit
import KnotHolonomy.ProofExecution20261113.OriginalEachPhysicalChosenWindowGivesTheActualTransportOfEveryLoopInItsOpenNeighborhood
import KnotHolonomy.ProofExecution20261113.OriginalTheActualLocalTransportOnTheFiniteLoopPatchesGivesTheSameAtomChartEquations
import KnotHolonomy.ProofExecution20261113.OriginalTheNormalizedLoopFrameReadsTheTrueReferenceDerivativeAndEveryCoreInTheSameCoordinates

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
private abbrev atomGaugeOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] atomGaugeOperatorGroup

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTrueLocalGaugeActionsAroundAnEntireSupportGiveTheCompleteAtomEquations

universe u

-- Fix the limiting reading before choosing any physical lift.  The ordinary
-- rows here are the original rows at the centre, with their original radius.
private theorem ordinary_on_support :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let I₀ := Icc (0 : ℝ) 1
    let Y := ↥(tsupport X.ζ) × Fin X.arity × ↥I₀
    let τ := fun y : Y => y.2.2.val
    let c := extChartAt (𝓡 4) X.baseChart
    let γ := fun (y : Y) s => X.Q y.2.1 (c y.1.val, s)
    let q := fun y => γ y (τ y)
    let u := fun (y : Y) => realCurveTangent (𝓡 4) (γ y) (τ y)
    let U := normalizedActualAdjointFrame E X.frameChart
    letI : MeasurableSpace (P S) := borel _
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (p : ℕ → ActualCore S) (A : ℕ → ASDConfiguration.SmoothSU2Connection E),
      (∀ n, (A n).val.val = coreConnection S (p n)) →
      Tendsto (fun n => dist (actualCoreOf S (p n)) (x n)) atTop (𝓝 0) →
      ∃ L P₀ : ℕ → Y → Matrix2,
        (∀ n y, ∀ χ : P S → ℝ,
          (∀ k, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart χ k)) →
          χ =ᶠ[𝓝 (q y)] (fun _ => 1) →
          cutColumnMatrix E X.frameChart χ (A n) (q y) (u y) = L n y) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ y, ‖L n y - P₀ n y‖ < ε) ∧
        ∀ (a : P S) (R : ℝ) (A' : ℕ → Fin 4 → Model 4 → V),
          let χ := extChartAt (𝓡 4) a
          let T := trivializationAt V (ASDAdjoint.Fiber E) a
          let W := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
          a ∈ originalWholeLoopImage S X →
          SameOriginalChartRows S x (.inl a) R A' →
          ∃ (D : Set (Model 4)) (B : ℕ → Fin 4 → Model 4 → V),
            IsOpen D ∧ χ a ∈ D ∧ D ⊆ W ∧ MapsTo χ.symm D (complementFrameDomain E X.frameChart) ∧
            (∀ n j, ContinuousOn (B n j) D) ∧
            (∀ᵐ z ∂(volume : Measure (Model 4)).restrict D, ∀ n j, A' n j z = B n j z) ∧
            ∀ y : Y, q y ∈ χ.source → χ (q y) ∈ D → ∀ v : Model 4,
              HasDerivAt (fun s => χ (γ y s)) v (τ y) →
              let z := χ (q y)
              let w := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) χ.symm z
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
              ∃ (r₀ r₁ : V) (d : ℕ → V),
                (∀ n, (∑ k : Fin 4, v k • B n k z) = r₀ + d n) ∧
                (∀ Y₀ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y₀ →
                  let s := fun t => T.continuousLinearMapAt ℝ (χ.symm t) (Y₀ (χ.symm t))
                  DifferentiableAt ℝ s z ∧ fderiv ℝ s z v + bracket r₀ (s z) =
                    T.continuousLinearMapAt ℝ (χ.symm z) (S.nativeAdjoint.val Y₀ (χ.symm z) w)) ∧
                (∀ Y₀ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y₀ →
                  let s := fun t => U t (Y₀ t)
                  ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ s (χ.symm z) ∧
                  mvfderiv (𝓡 4) s (χ.symm z) w + bracket r₁ (s (χ.symm z)) =
                    U (χ.symm z) (S.nativeAdjoint.val Y₀ (χ.symm z) w)) ∧
                ∀ n, P₀ n y = ASDAdjoint.modelMatrix
                  (r₁ + U (χ.symm z) (T.symm (χ.symm z) (d n))) := by
  intro Knot disk ν omega S X
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro I₀ Y τ c γ q u U
  let : MeasurableSpace (P S) := borel _
  intro hgeom x p A hcore hdist
  obtain ⟨L, P₀, hcut, hlim, hread⟩ :=
    the_unique_physical_loop_limit_and_the_genuine_cut_columns_agree_with_the_ordinary_section_derivative_on_each_patch
      S X hgeom x p A hcore hdist
  refine ⟨L, P₀, hcut, hlim, ?_⟩
  intro a R A' χ T W ha hrows
  have hframe : a ∈ complementFrameDomain E X.frameChart :=
    (the_actual_normalized_adjoint_section_differentiates_by_the_very_reference_read_by_all_loop_columns
      S X a ha).1
  exact hread a R A' hframe hrows.1 hrows.2.1 hrows.2.2

-- Indexing by the image itself permits an empty image even if W is empty.
-- The relation keeps all velocity equations tied to the selected lift.
private theorem select_whole_patches :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (W : Type u) (O : W → Set (Model 4)),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let Z := originalWholeLoopImage S X
    ∀ F : W → Set (P S) → (P S → Model 4) → Prop,
    (∀ p ∈ Z, ∃ w : W, ∃ (U : Set (P S)) (H : P S → Model 4),
      IsOpen U ∧ p ∈ U ∧ ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ H U ∧
      MapsTo H U (O w) ∧ F w U H) →
    ∃ (ρ : ULift.{u} ↥Z → W) (U : ULift.{u} ↥Z → Set (P S))
      (H : ULift.{u} ↥Z → P S → Model 4),
      (∀ j, IsOpen (U j)) ∧
      (∀ j, ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ (H j) (U j)) ∧
      (∀ p ∈ Z, ∃ j, p ∈ U j) ∧
      (∀ j, MapsTo (H j) (U j) (O (ρ j))) ∧
      ∀ j, F (ρ j) (U j) (H j) := by
  intro Knot disk ν omega S X W O
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro Z F h
  have hall := fun j : ULift.{u} ↥Z => h j.down.val j.down.property
  choose ρ U H hspec using hall
  refine ⟨ρ, U, H, fun j => (hspec j).1, fun j => (hspec j).2.2.1, ?_,
    fun j => (hspec j).2.2.2.1, fun j => (hspec j).2.2.2.2⟩
  intro p hp
  let j : ULift.{u} ↥Z := ⟨⟨p, hp⟩⟩
  exact ⟨j, (hspec j).2.1⟩

private theorem assemble_pointwise_transports :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (W : Type u) [Finite W] (O : W → Set (Model 4))
    (Q : W → ℕ → Model 4 → Matrix2)
    (A B : W → ℕ → Fin 4 → Model 4 → V) (C : W → Fin 4 → Model 4 → V)
    (A₀ : ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
    (f : ℕ → ∀ q : P S, S.bundle.Fiber q ≃L[ℂ] S.bundle.Fiber q),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let I₀ := Icc (0 : ℝ) 1
    let Y := ↥(tsupport X.ζ) × Fin X.arity × ↥I₀
    let τ := fun y : Y => y.2.2.val
    let c := extChartAt (𝓡 4) X.baseChart
    let γ := fun (y : Y) s => X.Q y.2.1 (c y.1.val, s)
    let q := fun y => γ y (τ y)
    let E := S.bundle
    let R := restrictedFrame E X.frameChart
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let e := S4StereographicMetric.basis
    (∀ w, IsOpen (O w)) →
    (∀ w n, ContDiffOn ℝ 1 (Q w n) (O w)) →
    (∀ w n k z, z ∈ O w →
      fderiv ℝ (Q w n) z (e k) + matrixRead (B w n k z) * Q w n z =
        Q w n z * matrixRead (A w n k z)) →
    (∀ w k, TendstoUniformlyOn (fun n => B w n k) (C w k) atTop (O w)) →
    ∀ L P₀ : ℕ → Y → Matrix2,
    (∀ n y, ∀ χ : P S → ℝ,
      (∀ k, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart χ k)) →
      χ =ᶠ[𝓝 (q y)] (fun _ => 1) →
      cutColumnMatrix E X.frameChart χ (A₀ n) (q y)
        (realCurveTangent (𝓡 4) (γ y) (τ y)) = L n y) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ y, ‖L n y - P₀ n y‖ < ε) →
    (∀ p ∈ originalWholeLoopImage S X, ∃ w : W,
      ∃ (U : Set (P S)) (H : P S → Model 4), IsOpen U ∧ p ∈ U ∧
        ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ H U ∧ MapsTo H U (O w) ∧
        ∀ y : Y, q y ∈ U → ∀ v : Model 4,
      HasDerivAt (fun s => H (γ y s)) v (τ y) →
      ∃ (T : ℝ → Matrix2 →L[ℝ] Matrix2) (dT : Matrix2 →L[ℝ] Matrix2) (r : Matrix2),
        HasDerivAt T dT (τ y) ∧
        (∀ M, dT M = T (τ y) M * r - r * T (τ y) M) ∧
        (∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧
          ∀ M, T (τ y) M = D * M * star D) ∧
        (∀ n, ∀ᶠ s in 𝓝 (τ y), ∀ ξ,
          op (T s (Q w n (H (γ y s)))) (R (γ y s) ξ) =
            R (γ y s) (f n (γ y s) ξ)) ∧
        ∀ n, T (τ y) (∑ k : Fin 4, v k • matrixRead (A w n k (H (q y)))) + r = P₀ n y) →
    SameAtomChartEquations S X A₀ f := by
  intro Knot disk ν omega S X W iW O Q A B C A₀ f
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro I₀ Y τ c γ q E R op e
    hopen hQ heq hconv L P₀ hcut hlim hloc
  let F := fun (w : W) (U : Set (P S)) (H : P S → Model 4) =>
    ∀ y : Y, q y ∈ U → ∀ v : Model 4,
      HasDerivAt (fun s => H (γ y s)) v (τ y) →
      ∃ (T : ℝ → Matrix2 →L[ℝ] Matrix2) (dT : Matrix2 →L[ℝ] Matrix2) (r : Matrix2),
        HasDerivAt T dT (τ y) ∧
        (∀ M, dT M = T (τ y) M * r - r * T (τ y) M) ∧
        (∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧
          ∀ M, T (τ y) M = D * M * star D) ∧
        (∀ n, ∀ᶠ s in 𝓝 (τ y), ∀ ξ,
          op (T s (Q w n (H (γ y s)))) (R (γ y s) ξ) =
            R (γ y s) (f n (γ y s) ξ)) ∧
        ∀ n, T (τ y) (∑ k : Fin 4, v k • matrixRead (A w n k (H (q y)))) + r = P₀ n y
  obtain ⟨ρ, U, H, ho, hs, hcover, hmap, hv⟩ :=
    select_whole_patches S X W O F hloc
  exact assemble_all_lifted_velocity_equations_and_the_same_approximating_cut_columns_on_the_original_atom
    S X _ U H W ρ O Q A B C A₀ f ho hs hcover hmap
    hopen hQ heq hconv L P₀ hcut hlim hv

theorem the_actual_classical_windows_around_one_atom_satisfy_its_original_chart_equations :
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
      ∀ (X₀ : Atom S) (W : Type u) [Finite W] (σ : W → I) (X : W → Set (Model 4))
        (Q : W → ℕ → Model 4 → Matrix2)
        (A B : W → ℕ → Fin 4 → Model 4 → V) (C₁ : W → Fin 4 → Model 4 → V)
        (f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
        (∀ a ∈ originalWholeLoopImage S X₀, ∃ j, ∃ y ∈ X j, q (σ j) y = a.val) →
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
        SameAtomChartEquations S X₀ A₁ f := by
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
  intro I C χ T ctr proj obs valid M Frame hgeom
    x p A₁ R A₀ L t α O q B₂ lifts e op
    hcore hdist hrows hscale hlifts
    X₀ W iW σ X Q A B C₁ f
    hcover hopen hHerm hDet hQ hcont hAE heq hconv
  obtain ⟨L₀, P₀, hcut, hlim, hpatch⟩ :=
    ordinary_on_support S X₀ hgeom x p A₁ hcore hdist
  refine assemble_pointwise_transports S X₀ W X Q A B C₁ A₁ f
    (fun j => (hopen j).1) (fun j n => (hQ j n).1) heq hconv
    L₀ P₀ hcut hlim ?_
  intro a ha
  obtain ⟨j, y, hy, hpoint⟩ := hcover a ha
  let i := σ j
  let b : I := .inl a
  obtain ⟨D, B₀, hD, hcenter, _, hframe, hB₀, heq₀, hvelocity⟩ :=
    hpatch a (R b) (A₀ b) ha (hrows b)
  refine ⟨j, ?_⟩
  exact the_chosen_gauge_on_one_window_supplies_its_full_loop_equation_on_a_common_open_neighborhood
    S hgeom x i (R i) (A₀ i) (L i) (t i) (α i) (O i) (X j) y a (R b) (A₀ b)
    (hrows i) (hrows b) (hscale i).1 (hscale i).2.1 (hscale i).2.2
    (hlifts i) (hopen j).1 (hopen j).2 hy hpoint
    D hD hcenter (A j) B₀ (fun n k => ⟨hcont j n k, hB₀ n k⟩)
    (hAE j) heq₀ X₀ (Q j) f hframe hHerm hDet
    (fun n => (hQ j n).2) P₀ hvelocity

end KnotHolonomy.ProofExecution20261113.OriginalTheTrueLocalGaugeActionsAroundAnEntireSupportGiveTheCompleteAtomEquations
