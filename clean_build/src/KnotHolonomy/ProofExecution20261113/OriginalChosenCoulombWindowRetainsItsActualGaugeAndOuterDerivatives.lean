import KnotHolonomy.ProofExecution20261113.OriginalNormalizedPhysicalGaugesFitEveryPrescribedOpenNeighborhood

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy (actualWeakBallCurvatureEnergy)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)

open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)

open KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (fieldColor derivativeColor)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet)
open OriginalCoulombGaugeSuppliesItsActualLocalW16 (Graph6)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 1400000
set_option maxHeartbeats 36000000
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalNormalizedPhysicalGaugesFitEveryPrescribedOpenNeighborhood
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 1200000
set_option maxHeartbeats 30000000
def KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives.SameSelectedPhysicalGauge
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C E Q C₃ C₆ C_sec : ℝ)
    (ν ell : ℕ) (sgn₀ : ℝ) (c : E4) (K U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (ρ : ℝ)
    (vs : ℕ → GaugeSecondJet) (Us : ℕ → E4 → SU2) (as_ : ℕ → Fin 4 → X) : Prop :=
    let raw := fun n => nativeObservedEnergyDensity g (A n) (J n)
    let hctr := fun (k : ℤ) (x : E4) => c + integerDeck ν k (x - c)
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let x₀ := L.symm c
    let g₀ := fun x : E4 => Pᵀ * (g (L x) * P)
    let A₀ := fun (j : ℕ) (i : Fin 4) (x : E4) => ∑ a : Fin 4, P a i • A j a (L x)
    let J₀ := fun (j : ℕ) (i l : Fin 4) (x : E4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b l) • J j a b (L x)
    let centered := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x - x₀)
    let F₀ := fun j x => curvatureRow (fun i => A₀ j i x) (fun i l => J₀ j i l x)
    let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
    0 < sgn₀ * P.det ∧ P.det = LinearMap.det L.toLinearEquiv.toLinearMap ∧
    (∀ (k : ℤ) x, L (centered k x) = hctr k (L x)) ∧
    g₀ x₀ = 1 ∧ Measurable g₀ ∧
    (∀ i l, ContinuousOn (fun x => g₀ x i l) (L ⁻¹' K)) ∧
    (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g₀ x i j) (L ⁻¹' U)) ∧
    (∀ x ∈ L ⁻¹' K, (g₀ x).PosDef) ∧
    ((∀ (k : ℤ) x, x ∈ L ⁻¹' U → centered k x ∈ L ⁻¹' U → ∀ i j : Fin 4,
        g₀ (centered k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) ∧
      (∀ j (k : ℤ) i, A₀ j i =ᵐ[((volume : Measure E4).restrict (L ⁻¹' U))] fun x =>
        ∑ l : Fin 4, integerRotationEntry ν k l i •
          actualAd (integerLift ν ell k)⁻¹ (A₀ j l (centered k x)))) ∧
    ∃ M : ℝ, 0 ≤ M ∧
    (∀ j p, MemLp (fun x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ j x)) p)
        ⊤ (physicalVolume (L ⁻¹' U) d₀) ∧
        eLpNorm (fun x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ j x)) p)
          ⊤ (physicalVolume (L ⁻¹' U) d₀) ≤ ENNReal.ofReal M) ∧
      let ξ₀ := fun j x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ j x))
      ∃ e : ℕ → E4 → ℝ,
      (∀ j, Integrable (e j) (volume : Measure E4) ∧
        e j =ᵐ[(volume : Measure E4).restrict (L ⁻¹' U)] fun x =>
          protectedCurvatureDensity (d₀ x) g₀ x (F₀ j x)) ∧
        (⇑α = fun x => L (x₀ + t • x)) ∧
        ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ α.symm ∧ α 0 = c ∧
        0 < ρ ∧ Metric.closedBall c ρ ⊆ α '' Metric.ball 0 (1 / 8 : ℝ) ∧
        let ψ := fun x : E4 => x₀ + t • x
        (∀ j (Q : Set E4), MeasurableSet Q → Q ⊆ ClosedBall →
          (∫ x in Q, t^4 * e j (ψ x)) = ∫ y in (L ∘ ψ) '' Q, raw j y) ∧
        0 < t ∧ t ≤ 1 ∧ ψ '' ClosedBall ⊆ L ⁻¹' U ∧
        ∃ (g G : MetricField) (d : E4 → ℝ) (normal : Sphere → Fin 4 → ℝ),
          (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) ∧
          (∀ x ∈ ClosedBall, (g x).PosDef ∧ g x = g₀ (ψ x) ∧ (1 / 2 : ℝ) ≤ d x ∧ d x ≤ 2) ∧
          physicalCoefficientRows g d G normal ∧
          (∀ k x, ψ (integerDeck ν k x) = centered k (ψ x)) ∧
          (∀ (k : ℤ) x, x ∈ ClosedBall → ∀ i j : Fin 4,
            G (integerDeck ν k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
              integerRotationEntry ν k i p * G x p q * integerRotationEntry ν k j q) ∧
          ∃ (Axs : ℕ → Fin 4 → X) (Fs : ℕ → Curvature 2) (as₄ : ℕ → Fin 4 → Lp V 4 μ),
          (∀ j : ℕ,
            let Ain := Axs j
            let F := Fs j
            let v := vs j
            let U := Us j
            let a := as_ j
            let a₄ := as₄ j
            let eStage := fun x : E4 => t ^ 4 * e j (ψ x)
            let ξ := fun (x : E4) (p : Fin 6) => t ^ 2 • ξ₀ j (ψ x) p
          (∀ i, (fun x : E4 => (Ain i).val.1 x) =ᵐ[μ] fun x => t • A₀ j i (ψ x)) ∧
          (∀ k i, (fun x : E4 => (Ain i).val.2 k x) =ᵐ[μ] fun x => t ^ 2 • J₀ j k i (ψ x)) ∧
          (∀ i l, (fun x : E4 => F i l x) =ᵐ[μ] fun x => t ^ 2 • F₀ j (ψ x) i l) ∧
          actualWeakBallCurvatureEnergy g d F = ENNReal.ofReal (∫ x in Ball, eStage x) ∧
          weakMatrixSecond v ∧ Measurable U ∧
          ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
          (∀ k : ℤ, (fun x : E4 => U (integerDeck ν k x)) =ᵐ[μ]
            fun x => integerLift ν ell k * U x * (integerLift ν ell k)⁻¹) ∧
          (∀ᵐ x ∂μ, ∀ i, v.2.1 i x =
            (U x : Matrix2) * matrixRead ((Ain i).val.1 x) -
              matrixRead ((a i).val.1 x) * (U x : Matrix2)) ∧
          traceNormal tr normal a =ᵐ[σ] (0 : Sphere → V) ∧
          metricDelta d G (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V) ∧
          (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) ∧
          ‖a₄‖ < δ ∧
          ‖(fun i => (a i).val)‖ + ‖a₄‖ ≤ C * Real.sqrt (actualWeakBallCurvatureEnergy g d F).toReal ∧
          (∀ᵐ x ∂μ, ∀ i j,
            curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x) i j =
              actualAd (U x) (F i j x)) ∧
          (∀ p, MemLp (fun x => ξ x p) ⊤ (physicalVolume Ball d) ∧
            eLpNorm (fun x => ξ x p) ⊤ (physicalVolume Ball d) ≤ ENNReal.ofReal (t ^ 2 * M)) ∧
          (∀ᵐ x ∂physicalVolume Ball d, ∀ p,
            ‖ξ x p‖ ≤ t ^ 2 * M ∧
              positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p) ∧
          (fun x => protectedCurvatureDensity (d x) g x
            (curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x))) =ᵐ[μ] eStage ∧
          SamePhysicalLocalW16 basisColor a a₄ d E 8 Q C₃ C₆ C_sec M) ∧
          ∀ K : Set E4, IsCompact K → K ⊆ innerBall →
          ∃ H : ℝ, 0 ≤ H ∧
      ∃ (w : ℕ → Fin m → Fin 4 → (BoundedContinuousFunction K ℝ)) (s : ℕ → ℕ) (l : Fin m → Fin 4 → (BoundedContinuousFunction K ℝ))
          (W : ℕ → Fin 4 → (BoundedContinuousFunction K V)) (A : Fin 4 → (BoundedContinuousFunction K V)),
        SameHolderTransfer (H) (fun n => fieldColor basisColor (as_ n)) w s l ∧
        (∀ n i x, W n i x = ∑ c : Fin m, w n c i x • basisColor c) ∧
        (∀ i x, A i x = ∑ c : Fin m, l c i x • basisColor c) ∧
        (∀ n i, ∀ᵐ x ∂physicalVolume K d, ∀ hx : x ∈ K, W n i ⟨x,hx⟩ = (as_ n i).val.1 x) ∧
        ∀ i, Tendsto (fun n => W (s n) i) atTop (nhds (A i))

namespace KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives

private theorem chart_domain_and_deck
    (ν : ℕ) (c : E4) (U : Set E4)
    (L : E4 ≃L[ℝ] E4) (ψ : E4 → E4) (α : E4 ≃ₜ E4)
    (hα : ⇑α = fun x => L (ψ x))
    (hdomain : ψ '' ClosedBall ⊆ L ⁻¹' U)
    (hL : ∀ (k : ℤ) x,
      L (L.symm c + integerDeck ν k (x - L.symm c)) =
        c + integerDeck ν k (L x - c))
    (hψ : ∀ (k : ℤ) x,
      ψ (integerDeck ν k x) = L.symm c + integerDeck ν k (ψ x - L.symm c)) :
    α '' ClosedBall ⊆ U ∧
    ∀ k x, α (integerDeck ν k x) = c + integerDeck ν k (α x - c) := by
  have pointwise : ∀ x, α x = L (ψ x) := fun x => congrFun hα x
  constructor
  · rintro y ⟨x, hx, rfl⟩
    have hy : L (ψ x) ∈ U := hdomain ⟨x, hx, rfl⟩
    have eq : α x = L (ψ x) := pointwise x
    exact (congrArg (fun z => z ∈ U) eq).mpr hy
  · intro k x
    calc
      α (integerDeck ν k x) = L (ψ (integerDeck ν k x)) :=
        pointwise _
      _ = L (L.symm c + integerDeck ν k (ψ x - L.symm c)) :=
        congrArg L (hψ k x)
      _ = c + integerDeck ν k (L (ψ x) - c) := hL k (ψ x)
      _ = c + integerDeck ν k (α x - c) :=
        congrArg (fun z => c + integerDeck ν k (z - c)) (pointwise x).symm

private theorem normalized_input_rows
    [Fact (1 ≤ (2 : ℝ≥0∞))]
    {X : Submodule ℝ (Jet 2)}
    (L : E4 ≃L[ℝ] E4) (ψ : E4 → E4) (α : E4 ≃ₜ E4)
    (t : ℝ) (A : Fin 4 → E4 → V) (Ain : Fin 4 → X)
    (hα : ⇑α = fun x => L (ψ x))
    (hin : ∀ i, (fun x : E4 => (Ain i).val.1 x) =ᵐ[μ] fun x =>
      t • ∑ k : Fin 4, (L (S4StereographicMetric.basis i)).ofLp k • A k (L (ψ x))) :
    ∀ᵐ x ∂μ, ∀ i, (Ain i).val.1 x =
      t • ∑ k : Fin 4, (L (S4StereographicMetric.basis i)).ofLp k • A k (α x) := by
  apply ae_all_iff.mpr
  intro i
  let row : E4 → V := fun y =>
    t • ∑ k : Fin 4, (L (S4StereographicMetric.basis i)).ofLp k • A k y
  have hrow : ∀ᵐ x ∂μ, (Ain i).val.1 x = row (L (ψ x)) := hin i
  filter_upwards [hrow] with x hx
  have heq : α x = L (ψ x) := congrFun hα x
  exact hx.trans (congrArg row heq.symm)

private theorem substitute_in_gauge
    [Fact (1 ≤ (2 : ℝ≥0∞))]
    {X : Submodule ℝ (Jet 2)}
    (Ain a : Fin 4 → X) (A₀ : Fin 4 → E4 → V)
    (v : GaugeSecondJet) (U : E4 → SU2)
    (hin : ∀ᵐ x ∂μ, ∀ i, (Ain i).val.1 x = A₀ i x)
    (heq : ∀ᵐ x ∂μ, ∀ i, v.2.1 i x =
      (U x : Matrix2) * matrixRead ((Ain i).val.1 x) -
        matrixRead ((a i).val.1 x) * (U x : Matrix2)) :
    ∀ᵐ x ∂μ, ∀ i, v.2.1 i x =
      (U x : Matrix2) * matrixRead (A₀ i x) -
        matrixRead ((a i).val.1 x) * (U x : Matrix2) := by
  filter_upwards [hin, heq] with x hx hg
  intro i
  let rhs : V → Matrix2 := fun z =>
    (U x : Matrix2) * matrixRead z -
      matrixRead ((a i).val.1 x) * (U x : Matrix2)
  exact (hg i).trans (congrArg rhs (hx i))

private theorem compact_interior_core
    (r : ℝ) (hr : r < 1 / 4) :
    IsCompact (Metric.closedBall (0 : E4) r) ∧
      Metric.closedBall (0 : E4) r ⊆ innerBall := by
  constructor
  · exact isCompact_closedBall _ _
  · intro x hx
    have hdist : dist x (0 : E4) ≤ r := Metric.mem_closedBall.mp hx
    have hstrict : dist x (0 : E4) < 1 / 4 :=
      lt_of_le_of_lt hdist hr
    exact Metric.mem_ball.mpr hstrict

private theorem lebesgue_color_reconstruction
    {m : ℕ} (e : OrthonormalBasis (Fin m) ℝ V)
    {B : Set E4} (a : ℕ → Fin 4 → E4 → V)
    (H : ℝ) (w : ℕ → Fin m → Fin 4 → BoundedContinuousFunction B ℝ)
    (s : ℕ → ℕ) (l : Fin m → Fin 4 → BoundedContinuousFunction B ℝ)
    (R : ℕ → Fin 4 → BoundedContinuousFunction B V)
    (htransfer : SameHolderTransfer H
      (fun n p j x => colorRead e p (a n j x)) w s l)
    (hsum : ∀ n i x, R n i x = ∑ p : Fin m, w n p i x • e p) :
    ∀ n i, ∀ᵐ x ∂(volume : Measure E4).restrict B,
      ∀ hx : x ∈ B, R n i ⟨x,hx⟩ = a n i x := by
  intro n i
  have hall : ∀ᵐ x ∂(volume : Measure E4).restrict B,
      ∀ p : Fin m, ∀ hx : x ∈ B,
        w n p i ⟨x,hx⟩ = colorRead e p (a n i x) :=
    ae_all_iff.mpr fun p => htransfer.2.1 n p i
  filter_upwards [hall] with x hx
  intro hB
  calc
    R n i ⟨x,hB⟩ = ∑ p : Fin m, w n p i ⟨x,hB⟩ • e p :=
      hsum n i ⟨x,hB⟩
    _ = ∑ p : Fin m, e.repr (a n i x) p • e p := by
      apply Finset.sum_congr rfl
      intro p _
      exact congrArg (fun z : ℝ => z • e p) (hx p hB)
    _ = a n i x := e.sum_repr _

theorem the_prescribed_core_selects_the_same_actual_signed_rows_gauges_and_unweighted_color_representatives :
  ∀ [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C E Q C₃ C₆ C_sec : ℝ)
    (ν ell : ℕ) (sgn₀ : ℝ) (c : E4) (K U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V),
    SameArbitrarilySmallPhysicalWindows m basisColor X tr δ C E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J →
    ∀ (W : Set E4), IsOpen W → c ∈ W → ∀ ε : ℝ, 0 < ε →
      ∃ (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (ρ : ℝ)
    (vs : ℕ → GaugeSecondJet) (Us : ℕ → E4 → SU2) (as_ : ℕ → Fin 4 → X),
      SameSelectedPhysicalGauge m basisColor X tr δ C E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J L t α ρ vs Us as_ ∧
      let e := S4StereographicMetric.basis
      let A₀ := fun (j : ℕ) (i : Fin 4) (x : E4) =>
        t • ∑ k : Fin 4, (L (e i)).ofLp k • A j k (α x)
      let a := fun j i (x : E4) => (as_ j i).val.1 x
      let B := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
      let K₀ := (volume : Measure E4).restrict B
      0 < t ∧ t < ε ∧ (∀ x, α x = L (L.symm c + t • x)) ∧
      α '' ClosedBall ⊆ W ∧ α '' ClosedBall ⊆ U ∧
      0 < ρ ∧ Metric.closedBall c ρ ⊆ α '' Metric.ball 0 (1 / 8 : ℝ) ∧
      (∀ k x, α (integerDeck ν k x) = c + integerDeck ν k (α x - c)) ∧
      (∀ j, weakMatrixSecond (vs j) ∧ Measurable (Us j) ∧
        ((fun x => (vs j).1 x) =ᵐ[μ] fun x => (Us j x : Matrix2)) ∧
        (∀ k : ℤ, (fun x => Us j (integerDeck ν k x)) =ᵐ[μ]
          fun x => integerLift ν ell k * Us j x * (integerLift ν ell k)⁻¹) ∧
        ∀ᵐ x ∂μ, ∀ i, (vs j).2.1 i x = (Us j x : Matrix2) * matrixRead (A₀ j i x) -
          matrixRead (a j i x) * (Us j x : Matrix2)) ∧
      ∃ H : ℝ, 0 ≤ H ∧
        ∃ (w : ℕ → Fin m → Fin 4 → (BoundedContinuousFunction B ℝ)) (s : ℕ → ℕ)
          (l : Fin m → Fin 4 → (BoundedContinuousFunction B ℝ))
          (R : ℕ → Fin 4 → (BoundedContinuousFunction B V)),
          SameHolderTransfer H (fun n p j x => colorRead basisColor p (a n j x)) w s l ∧
          (∀ n i x, R n i x = ∑ p : Fin m, w n p i x • basisColor p) ∧
          ∀ n i, ∀ᵐ x ∂K₀, ∀ hx : x ∈ B, R n i ⟨x,hx⟩ = a n i x := by
  intro _ _ m basisColor X tr δ C E Q C₃ C₆ C_sec
    ν ell sgn₀ c K U g A J source W hW hc ε hε
  unfold SameArbitrarilySmallPhysicalWindows at source
  refine Exists.elim source (fun L frame => ?_)
  have orientation := frame.1
  have determinant := frame.2.1
  have commute := frame.2.2.1
  have metric := frame.2.2.2
  have normalized := metric.1
  have measurable := metric.2.1
  have continuous := metric.2.2.1
  have smooth := metric.2.2.2.1
  have positive := metric.2.2.2.2.1
  have equivariance := metric.2.2.2.2.2.1
  have bounds := metric.2.2.2.2.2.2
  refine Exists.elim bounds (fun M estimate => ?_)
  have nonnegative := estimate.1
  have projections := estimate.2.1
  have densities := estimate.2.2
  refine Exists.elim densities (fun e energy => ?_)
  have physicalDensity := energy.1
  have windows := energy.2
  have chosen := windows W hW hc ε hε
  refine Exists.elim chosen (fun t window => ?_)
  have hsmall := window.1
  have charts := window.2.1
  have stage := window.2.2
  refine Exists.elim charts (fun α chart => ?_)
  let ψ := fun x : E4 => L.symm c + t • x
  have hα : ⇑α = fun x => L (ψ x) := chart.1
  have hforward := chart.2.1
  have hinverse := chart.2.2.1
  have hzero := chart.2.2.2.1
  have hinside := chart.2.2.2.2.1
  have radii := chart.2.2.2.2.2
  refine Exists.elim radii (fun ρ core => ?_)
  have hρ := core.1
  have hcover := core.2
  have integral := stage.1
  have hpos := stage.2.1
  have hunit := stage.2.2.1
  have hdomain : ψ '' ClosedBall ⊆ L ⁻¹' U := stage.2.2.2.1
  have geometry := stage.2.2.2.2
  refine Exists.elim geometry (fun g₁ restG => ?_)
  refine Exists.elim restG (fun G restD => ?_)
  refine Exists.elim restD (fun d restN => ?_)
  refine Exists.elim restN (fun normal localData => ?_)
  have coeffSmooth := localData.1
  have coeffBounds := localData.2.1
  have coeffRows := localData.2.2.1
  have hψ := localData.2.2.2.1
  have hG := localData.2.2.2.2.1
  have families := localData.2.2.2.2.2
  have domainAndDeck :=
    chart_domain_and_deck ν c U L ψ α hα hdomain commute hψ
  refine Exists.elim families (fun Axs restF => ?_)
  refine Exists.elim restF (fun Fs restV => ?_)
  refine Exists.elim restV (fun vs restU => ?_)
  refine Exists.elim restU (fun Us restA => ?_)
  refine Exists.elim restA (fun as_ restFour => ?_)
  refine Exists.elim restFour (fun as₄ rowsAndTransfer => ?_)
  refine ⟨L, t, α, ρ, vs, Us, as_, ?_, ?_⟩
  · unfold SameSelectedPhysicalGauge
    refine ⟨orientation, determinant, commute,
      normalized, measurable, continuous, smooth, positive, equivariance,
      M, nonnegative, projections, e, physicalDensity,
      hα, hforward, hinverse, hzero, hρ, hcover,
      integral, hpos, hunit, hdomain,
      g₁, G, d, normal, coeffSmooth, coeffBounds, coeffRows, hψ, hG,
      Axs, Fs, as₄, ?_⟩
    with_reducible_and_instances exact rowsAndTransfer
  have rows := rowsAndTransfer.1
  have transfers := rowsAndTransfer.2
  have hpoint : ∀ x, α x = L (L.symm c + t • x) := fun x => congrFun hα x
  refine ⟨hpos, hsmall, hpoint, hinside, domainAndDeck.1,
    hρ, hcover, domainAndDeck.2, ?_, ?_⟩
  · intro j
    have row := rows j
    have input := row.1
    have gauge := row.2.2.2.2
    have weak := gauge.1
    have meas := gauge.2.1
    have rep := gauge.2.2.1
    have deck := gauge.2.2.2.1
    have equation := gauge.2.2.2.2.1
    refine ⟨weak, meas, rep, deck, ?_⟩
    let A₀ : Fin 4 → E4 → V := fun i x =>
      t • ∑ k : Fin 4, (L (S4StereographicMetric.basis i)).ofLp k • A j k (α x)
    have actual : ∀ᵐ x ∂μ, ∀ i, (Axs j i).val.1 x = A₀ i x :=
      normalized_input_rows L ψ α t (A j) (Axs j) hα input
    exact substitute_in_gauge (Axs j) (as_ j) A₀ (vs j) (Us j) actual equation
  · let B := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
    have hcore : IsCompact B ∧ B ⊆ innerBall :=
      compact_interior_core (1 / 8) (by norm_num)
    have colors := transfers B hcore.1 hcore.2
    refine Exists.elim colors (fun H fields => ?_)
    have hH : 0 ≤ H := fields.1
    refine Exists.elim fields.2 (fun w restS => ?_)
    refine Exists.elim restS (fun s restL => ?_)
    refine Exists.elim restL (fun l restR => ?_)
    refine Exists.elim restR (fun R restLimit => ?_)
    refine Exists.elim restLimit (fun _limit properties => ?_)
    let a := fun n i (x : E4) => (as_ n i).val.1 x
    have transfer : SameHolderTransfer H
        (fun n p j x => colorRead basisColor p (a n j x)) w s l :=
      properties.1
    have reconstruction := properties.2.1
    refine ⟨H, hH, w, s, l, R, transfer, reconstruction, ?_⟩
    exact lebesgue_color_reconstruction basisColor a H w s l R transfer reconstruction

end KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
