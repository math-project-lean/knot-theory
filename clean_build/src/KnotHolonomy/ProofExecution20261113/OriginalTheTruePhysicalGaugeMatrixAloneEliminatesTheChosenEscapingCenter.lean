import KnotHolonomy.ProofExecution20261113.OriginalOneSmallPhysicalBallWithTheActualGaugeDerivativeAlreadyExcludesEscape
import KnotHolonomy.ProofExecution20261113.OriginalOneSelectedBallCarriesThePhysicalDerivativeAndEveryProjectedWeakRow

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open OriginalAllTheActualClosedGaugeRepresentativesHaveTheSamePhysicalCompactJetBounds
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheActualSmoothOrbifoldCoreBoundsEachSlotOfTheSameClosedPhysicalConnection OriginalActedMatrixReadingsInTheTrueLiftGiveTheStrongUnscaledNativeOrderedGerms OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 1310000000
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram firstPairs)
local notation "E4" => OriginalCoulombSameFieldHasItsActualHigherWeakJets.E4
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalASDEndHigherGraphAndPhysicalDecay (tailCutoff)
open OriginalOneSmallPhysicalBallWithTheActualGaugeDerivativeAlreadyExcludesEscape
open OriginalOneSelectedBallCarriesThePhysicalDerivativeAndEveryProjectedWeakRow

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTruePhysicalGaugeMatrixAloneEliminatesTheChosenEscapingCenter

universe u

theorem the_true_physical_gauge_matrix_alone_eliminates_the_chosen_escaping_center :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (C s).chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let X := Model 4
    let e := fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)
    let T := fun i : I => Sum.elim
      (fun (a : P) (H : ASDAdjoint.CovariantTensor E 1) (z : X) =>
        (continuousMultilinearCurryFin1 ℝ X ASDAdjoint.AdjointModel).symm
          (anchoredHomRead ASDAdjoint.AdjointModel a H z))
      (fun s (H : ASDAdjoint.CovariantTensor E 1) =>
        originalActualOffAxisCoverTensor E J (S.atlas.charts s) 1 H) i
    S.GeometryConditions → 0 < ν → S.order = 4 →
    ∀ (i : I) (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X),
      (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
      Metric.closedBall (ctr i) R ⊆ valid i →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
      (∀ a : P, i = .inl a →
        Metric.closedBall (ctr i) R ⊆ AdjointTensorChartReadout.chartDomain E J a) →
      ∀ (y' : ℕ → S.Configuration) (B' : ℕ → ASDAdjoint.CovariantTensor E 1)
        (τ : ℕ → ℕ) (x₀ : Completion.Ambient disk),
        StrictMono τ → base i = x₀ →
        (∀ n, ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) (y' (τ n)) (B' (τ n))) →
        ∀ (ρQ : Quaternion ℝ →L[ℝ] Matrix2),
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let normal := fun x : E4 => (WithLp.ofLp (split x)).2
    let Z := {x : E4 | normal x = 0}
    ∀ (U : Set E4), IsOpen U → (0 : E4) ∈ U → U ⊆ Ball →
      ∀ R₀ : ℝ, 0 < R₀ →
      Metric.closedBall (0 : E4) R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
  ∀ (ε : ℝ), |ε| = 1 →
    ∀ (G₁ : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
    ContDiffOn ℝ ∞ G₁ U → (∀ x ∈ U, (G₁ x).PosDef) →
    ContDiffOn ℝ ∞ ρ U → (∀ i, ContDiffOn ℝ ∞ (B i) U) →
    G₁ (0 : E4) = 1 → ρ (0 : E4) = 1 →
    let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ)
      (x : E4) =>
        fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (C₁ E₁ : Fin 4 → E4 → Quaternion ℝ)
      (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
        d i v x + E₁ i x * v x - v x * C₁ i x
    let curv := fun (z : Fin 4 → Fin 4 → E4 → Quaternion ℝ)
      (C₁ : Fin 4 → E4 → Quaternion ℝ)
      (x : E4) (i j : Fin 4) =>
        z i j x - z j i x + C₁ i x * C₁ j x - C₁ j x * C₁ i x
    (∀ x ∈ U, ∀ i j, curv (fun i j => d i (B j)) B x i j = 0) →
    ∀ (C₁ : Fin 4 → ℕ → E4 → Quaternion ℝ)
      (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
      (_coord : (Fin 2 × Fin 2) ≃ Fin 4),
    (∀ j, StrongReadAt 3 (0 : E4) (C₁ j)) →
      ∀ (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
        (Y : ℕ → E4 → Quaternion ℝ)
        (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
        (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
        (w : ℕ → E4 → Quaternion ℝ),
      let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
      let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G₁ x)⁻¹ j i
      let Phys := fun (W : Set E4) =>
        let V := W \ Z
        let μ := volume.restrict V
        (∀ n, ContDiffOn ℝ 1 (Y n) W ∧ (∀ x ∈ W, ‖Y n x‖ = 1) ∧
          (∀ i, MemLp (r' n i) 2 (volume.restrict W)) ∧
          (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
            ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
              weakSixLocalDirection O (A n j) (a n i j) i) ∧
          (∀ᵐ x ∂μ, ∀ k : Fin 3,
            curv (a n) (A n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
              ε • (∑ q : Fin 6, physicalHodgeCoefficient (G₁ x) (firstPairs k) q •
                curv (a n) (A n) x (pairFirst q) (pairSecond q)) = 0) ∧
          (∀ i, ContinuousOn (A n i) V) ∧
          MemLp (w n) 2 μ ∧
          (∀ φ : E4 → Quaternion ℝ,
            ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
            (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
              (∫ x, ⟪w n x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
            (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0) ∧
          (∀ i x, x ∈ V → d i (Y n) x + C₁ i n x * Y n x = Y n x * A n i x))
      Phys U →
      (∀ x ∈ U, 0 < ρ x) →
      (∀ n i, ContinuousOn (C₁ i n) U) →
      (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C₁ i n z).re = 0) →
      ∀ bound : ℝ, 0 ≤ bound → (∀ n, E₀ U n ≤ bound) →
      ∀ c : ℕ → ℝ,
      ((∀ n, c n = 1) ∨ (Tendsto (E₀ U) atTop (𝓝 0) ∧
        Tendsto (fun n => |c n| * E₀ U n) atTop (𝓝 0))) →
      ∀ (j₀ len j : ℕ → ℕ),
      (∀ n, j₀ n ≤ j n → ∀ z ∈ U, Y n z = 1) →
      (∀ n, 0 < len n) →
      ((∀ n, j n < j₀ n) ∨ (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + len n ∧ c n = (len n : ℝ))) → Tendsto len atTop atTop →
      ∀ s : E4 → ℝ, ContDiffOn ℝ ∞ s U →
      MapsTo s U (Ioo (5 / 2 : ℝ) (129 / 32)) →
      ∀ pert : Fin 4 → ℕ → E4 → Quaternion ℝ,
      ((∀ n, j₀ n ≤ j n ∧ j n < j₀ n + len n ∧ c n = (len n : ℝ)) →
        (∀ i, StrongReadAt 3 (0 : E4) (pert i)) ∧
        (∀ i, StrongReadAt 3 (0 : E4) (fun n z => c n • pert i n z)) ∧
        (∀ᶠ z in 𝓝 (0 : E4), ∀ n i, C₁ i n z = B i z + pert i n z)) →
      let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
      let global_q := fun (n : ℕ) (t : ℝ) =>
        (∑ i ∈ Finset.range (len n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (len n : ℝ)
      let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
      let W := U \ Z;
      volume.restrict W = volume.restrict U →
      ∀ η : ℝ, (η = 1 ∨ η = -1) →
      ∀ (raw g : ℕ → E4 → Quaternion ℝ) (χ : ℕ → E4 → E4)
        (A₁ : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
      (∀ n,
            ∀ (V : Set E4) (χ : E4 → E4) (A : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
              (F Y : E4 → Quaternion ℝ), IsOpen V →
              (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
              (∀ u : Quaternion ℝ, ContinuousOn (fun z => A z u) V) →
              ContinuousOn F V → ContinuousOn Y V →
              (∀ z ∈ V, ‖Y z‖ = 1) →
              (∀ᵐ z ∂volume.restrict V,
                F z = A z (raw n (χ z)) * (Y z)⁻¹) →
              ContinuousOn (g n ∘ χ) V ∧
              ContinuousOn (g n) (χ '' V) ∧
              (g n =ᵐ[volume.restrict (χ '' V)] raw n) ∧
              ∀ z ∈ V,
                A z (g n (χ z)) = F z * Y z ∧
                ‖g n (χ z)‖ = ‖F z‖ ∧
                (F z ≠ 0 →
                  (‖F z‖⁻¹ • F z) * Y z =
                    ‖A z (g n (χ z))‖⁻¹ • A z (g n (χ z)))) →
      (∀ n z, z ∈ W → ContDiffAt ℝ 1 (χ n) z ∧
        (fderiv ℝ (χ n) z).IsInvertible ∧ A₁ z 1 = 1) →
      (∀ u, ContinuousOn (fun z => A₁ z u) W) →
      (∀ n, ∀ᵐ z ∂volume.restrict W, w n z = η • A₁ z (raw n (χ n z))) →
      (∀ n z, z ∈ W → ‖g n (χ n z)‖ ≤ 2 ∧
        5 / 32 ≤ ‖(1 - q n z) • (η • g n (χ n z)) + q n z • (1 : Quaternion ℝ)‖ ^ 2) →
      let W₀ := fun n z => η • A₁ z (g n (χ n z))
      let V := fun n z => (1 - q n z) • W₀ n z + q n z • (1 : Quaternion ℝ)
      let P₀ := fun n z => ‖V n z‖⁻¹ • V n z
      (∀ n, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict U,
        DifferentiableAt ℝ (P₀ n) z → ‖P₀ n z‖ = 1 →
        ∀ l : Fin 4, matrixRead (T i (B' (τ n)) (α z) (fun _ => t • L (e l))) =
          ρQ (c n • (-((d l (P₀ n) z + B l z * P₀ n z - P₀ n z * A n l z) *
            star (P₀ n z))))) →
      (∀ ρ : ℕ → ℕ, StrictMono ρ →
          ∀ Z : Set (Completion.Ambient disk), x₀ ∈ interior Z →
            ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
              N ≤ m → N ≤ n →
              eLpNorm (fun p => (y' (τ (ρ m))).val j p - (y' (τ (ρ n))).val j p)
                2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε)) → False := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel P
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g A₀ D₀ k I C base ctr valid X e T hG hν hOrder i L t R α
    haxis hvalid ht hα hball hDomain y' B' τ x₀ hτ hbase hPhys ρQ
    split _ _ U hU hx hUB R₀ hR₀ hbox ε hε G₁ ρ B hG₁ hpos hρ hB hG₀ hρ₀
    _ _ _ hflat C₁ b coord hC r' Y A a w _ _ _ hphys hρpos hCc hre bound hM hbound c hc
    j₀ len j hhigh hL hj htop s hs hsU pert hdata _ _ q
    W hμ η hη raw gRead χ A₁ hread hχ hA hw hb W₀ V P₀ hMatrix hbad
  obtain ⟨σ, δ, hσ, hδ, hsub, hlocal⟩ :=
    one_selected_ball_carries_the_physical_derivative_and_every_projected_weak_row
      split U 0 hU hx hUB R₀ hR₀ hbox ε hε G₁ ρ B hG₁ hpos hρ hB hG₀ hρ₀
      hflat C₁ b coord hC r' Y A a w hphys hρpos hCc hre bound hM hbound c hc
      j₀ len j hhigh hL hj htop s hs hsU pert hdata
      hμ η hη raw gRead χ A₁ hread hχ hA hw hb
  refine one_small_physical_ball_with_the_actual_gauge_derivative_already_excludes_escape
    S hG hν hOrder i L t R α haxis hvalid ht hα hball hDomain
    y' B' τ x₀ hτ hbase hPhys ρQ
    split U hU hx hUB R₀ hR₀ hbox ε hε G₁ ρ B hG₁ hpos hρ hB hG₀ hρ₀
    hflat C₁ b coord hC r' Y A a w hphys hρpos hCc hre bound hM hbound c hc
    j₀ len j hhigh hL hj htop s hs hsU pert hdata P₀ hMatrix
    ⟨σ, δ, hσ, hδ, hsub, ?_⟩ hbad
  intro n
  refine (hlocal n).mono ?_
  intro z hz
  have hW : W₀ (σ n) z = w (σ n) z := hz.2.2.1
  refine ⟨hz.1, hz.2.1, hz.2.2.2.1, hz.2.2.2.2.1, ?_⟩
  intro v unitRow row l
  have hv : V (σ n) z = v :=
    congrArg (fun u : Quaternion ℝ =>
      (1 - q (σ n) z) • u + q (σ n) z • (1 : Quaternion ℝ)) hW
  let project := fun u : Quaternion ℝ =>
    let p := ‖u‖⁻¹ • u;
    -((‖u‖⁻¹ • (row l - ⟪p, row l⟫_ℝ • p)) * star p)
  exact (hz.2.2.2.2.2 l).trans (congrArg project hv)

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (C s).chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let X := Model 4
    let e := fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)
    let T := fun i : I => Sum.elim
      (fun (a : P) (H : ASDAdjoint.CovariantTensor E 1) (z : X) =>
        (continuousMultilinearCurryFin1 ℝ X ASDAdjoint.AdjointModel).symm
          (anchoredHomRead ASDAdjoint.AdjointModel a H z))
      (fun s (H : ASDAdjoint.CovariantTensor E 1) =>
        originalActualOffAxisCoverTensor E J (S.atlas.charts s) 1 H) i
    S.GeometryConditions → 0 < ν → S.order = 4 →
    ∀ (i : I) (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X),
      (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
      Metric.closedBall (ctr i) R ⊆ valid i →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
      (∀ a : P, i = .inl a →
        Metric.closedBall (ctr i) R ⊆ AdjointTensorChartReadout.chartDomain E J a) →
      ∀ (y' : ℕ → S.Configuration) (B' : ℕ → ASDAdjoint.CovariantTensor E 1)
        (τ : ℕ → ℕ) (x₀ : Completion.Ambient disk),
        StrictMono τ → base i = x₀ →
        (∀ n, ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) (y' (τ n)) (B' (τ n))) →
        ∀ (ρQ : Quaternion ℝ →L[ℝ] Matrix2),
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let normal := fun x : E4 => (WithLp.ofLp (split x)).2
    let Z := {x : E4 | normal x = 0}
    ∀ (U : Set E4), IsOpen U → (0 : E4) ∈ U → U ⊆ Ball →
      ∀ R₀ : ℝ, 0 < R₀ →
      Metric.closedBall (0 : E4) R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
  ∀ (ε : ℝ), |ε| = 1 →
    ∀ (G₁ : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
    ContDiffOn ℝ ∞ G₁ U → (∀ x ∈ U, (G₁ x).PosDef) →
    ContDiffOn ℝ ∞ ρ U → (∀ i, ContDiffOn ℝ ∞ (B i) U) →
    G₁ (0 : E4) = 1 → ρ (0 : E4) = 1 →
    let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ)
      (x : E4) =>
        fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (C₁ E₁ : Fin 4 → E4 → Quaternion ℝ)
      (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
        d i v x + E₁ i x * v x - v x * C₁ i x
    let curv := fun (z : Fin 4 → Fin 4 → E4 → Quaternion ℝ)
      (C₁ : Fin 4 → E4 → Quaternion ℝ)
      (x : E4) (i j : Fin 4) =>
        z i j x - z j i x + C₁ i x * C₁ j x - C₁ j x * C₁ i x
    (∀ x ∈ U, ∀ i j, curv (fun i j => d i (B j)) B x i j = 0) →
    ∀ (C₁ : Fin 4 → ℕ → E4 → Quaternion ℝ)
      (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
      (_coord : (Fin 2 × Fin 2) ≃ Fin 4),
    (∀ j, StrongReadAt 3 (0 : E4) (C₁ j)) →
      ∀ (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
        (Y : ℕ → E4 → Quaternion ℝ)
        (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
        (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
        (w : ℕ → E4 → Quaternion ℝ),
      let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
      let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G₁ x)⁻¹ j i
      let Phys := fun (W : Set E4) =>
        let V := W \ Z
        let μ := volume.restrict V
        (∀ n, ContDiffOn ℝ 1 (Y n) W ∧ (∀ x ∈ W, ‖Y n x‖ = 1) ∧
          (∀ i, MemLp (r' n i) 2 (volume.restrict W)) ∧
          (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
            ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
              weakSixLocalDirection O (A n j) (a n i j) i) ∧
          (∀ᵐ x ∂μ, ∀ k : Fin 3,
            curv (a n) (A n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
              ε • (∑ q : Fin 6, physicalHodgeCoefficient (G₁ x) (firstPairs k) q •
                curv (a n) (A n) x (pairFirst q) (pairSecond q)) = 0) ∧
          (∀ i, ContinuousOn (A n i) V) ∧
          MemLp (w n) 2 μ ∧
          (∀ φ : E4 → Quaternion ℝ,
            ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
            (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
              (∫ x, ⟪w n x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
            (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0) ∧
          (∀ i x, x ∈ V → d i (Y n) x + C₁ i n x * Y n x = Y n x * A n i x))
      Phys U →
      (∀ x ∈ U, 0 < ρ x) →
      (∀ n i, ContinuousOn (C₁ i n) U) →
      (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C₁ i n z).re = 0) →
      ∀ bound : ℝ, 0 ≤ bound → (∀ n, E₀ U n ≤ bound) →
      ∀ c : ℕ → ℝ,
      ((∀ n, c n = 1) ∨ (Tendsto (E₀ U) atTop (𝓝 0) ∧
        Tendsto (fun n => |c n| * E₀ U n) atTop (𝓝 0))) →
      ∀ (j₀ len j : ℕ → ℕ),
      (∀ n, j₀ n ≤ j n → ∀ z ∈ U, Y n z = 1) →
      (∀ n, 0 < len n) →
      ((∀ n, j n < j₀ n) ∨ (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + len n ∧ c n = (len n : ℝ))) → Tendsto len atTop atTop →
      ∀ s : E4 → ℝ, ContDiffOn ℝ ∞ s U →
      MapsTo s U (Ioo (5 / 2 : ℝ) (129 / 32)) →
      ∀ pert : Fin 4 → ℕ → E4 → Quaternion ℝ,
      ((∀ n, j₀ n ≤ j n ∧ j n < j₀ n + len n ∧ c n = (len n : ℝ)) →
        (∀ i, StrongReadAt 3 (0 : E4) (pert i)) ∧
        (∀ i, StrongReadAt 3 (0 : E4) (fun n z => c n • pert i n z)) ∧
        (∀ᶠ z in 𝓝 (0 : E4), ∀ n i, C₁ i n z = B i z + pert i n z)) →
      let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
      let global_q := fun (n : ℕ) (t : ℝ) =>
        (∑ i ∈ Finset.range (len n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (len n : ℝ)
      let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
      let W := U \ Z;
      volume.restrict W = volume.restrict U →
      ∀ η : ℝ, (η = 1 ∨ η = -1) →
      ∀ (raw g : ℕ → E4 → Quaternion ℝ) (χ : ℕ → E4 → E4)
        (A₁ : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
      (∀ n,
            ∀ (V : Set E4) (χ : E4 → E4) (A : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
              (F Y : E4 → Quaternion ℝ), IsOpen V →
              (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
              (∀ u : Quaternion ℝ, ContinuousOn (fun z => A z u) V) →
              ContinuousOn F V → ContinuousOn Y V →
              (∀ z ∈ V, ‖Y z‖ = 1) →
              (∀ᵐ z ∂volume.restrict V,
                F z = A z (raw n (χ z)) * (Y z)⁻¹) →
              ContinuousOn (g n ∘ χ) V ∧
              ContinuousOn (g n) (χ '' V) ∧
              (g n =ᵐ[volume.restrict (χ '' V)] raw n) ∧
              ∀ z ∈ V,
                A z (g n (χ z)) = F z * Y z ∧
                ‖g n (χ z)‖ = ‖F z‖ ∧
                (F z ≠ 0 →
                  (‖F z‖⁻¹ • F z) * Y z =
                    ‖A z (g n (χ z))‖⁻¹ • A z (g n (χ z)))) →
      (∀ n z, z ∈ W → ContDiffAt ℝ 1 (χ n) z ∧
        (fderiv ℝ (χ n) z).IsInvertible ∧ A₁ z 1 = 1) →
      (∀ u, ContinuousOn (fun z => A₁ z u) W) →
      (∀ n, ∀ᵐ z ∂volume.restrict W, w n z = η • A₁ z (raw n (χ n z))) →
      (∀ n z, z ∈ W → ‖g n (χ n z)‖ ≤ 2 ∧
        5 / 32 ≤ ‖(1 - q n z) • (η • g n (χ n z)) + q n z • (1 : Quaternion ℝ)‖ ^ 2) →
      let W₀ := fun n z => η • A₁ z (g n (χ n z))
      let V := fun n z => (1 - q n z) • W₀ n z + q n z • (1 : Quaternion ℝ)
      let P₀ := fun n z => ‖V n z‖⁻¹ • V n z
      (∀ n, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict U,
        DifferentiableAt ℝ (P₀ n) z → ‖P₀ n z‖ = 1 →
        ∀ l : Fin 4, matrixRead (T i (B' (τ n)) (α z) (fun _ => t • L (e l))) =
          ρQ (c n • (-((d l (P₀ n) z + B l z * P₀ n z - P₀ n z * A n l z) *
            star (P₀ n z))))) →
      (∀ ρ : ℕ → ℕ, StrictMono ρ →
          ∀ Z : Set (Completion.Ambient disk), x₀ ∈ interior Z →
            ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
              N ≤ m → N ≤ n →
              eLpNorm (fun p => (y' (τ (ρ m))).val j p - (y' (τ (ρ n))).val j p)
                2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε)) → False := the_true_physical_gauge_matrix_alone_eliminates_the_chosen_escaping_center.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTruePhysicalGaugeMatrixAloneEliminatesTheChosenEscapingCenter
