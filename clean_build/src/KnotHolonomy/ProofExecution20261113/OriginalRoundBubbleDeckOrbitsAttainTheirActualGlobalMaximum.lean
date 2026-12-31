import KnotHolonomy.ProofExecution20261113.OriginalSeparatedRoundBubblesSupplyTheirActualCommonSubsequenceExtraction
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

noncomputable section

open Set Filter MeasureTheory Manifold Bundle KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric (S4 sphereMap conformalDensity roundInner physicalFiberSquare)
open Module (Basis)
open scoped _root_.Topology ENNReal BigOperators Classical Manifold ContDiff Matrix InnerProductSpace

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalRoundBubbleDeckOrbitsAttainTheirActualGlobalMaximum

universe v

abbrev E4 := EuclideanSpace ℝ (Fin 4)

set_option linter.unusedVariables false in
def ExpectedWholeB2613 : Prop :=
  ∀ (ν : ℕ) (E : ℝ) (density : ℕ → E4 → ℝ) (sourceIndex : ℕ → ℕ) (basePoint : E4),
    let μ := fun n => (volume : Measure E4).withDensity fun x => ENNReal.ofReal (density n x)
    0 < ν → 0 ≤ E → (∀ n, μ n Set.univ ≤ ENNReal.ofReal E) →
    (∀ n, Integrable (density n) (volume : Measure E4)) →
    (∀ n x, 0 ≤ density n x) →
    let Family := fun (N : ℕ) (σ : ℕ → ℕ)
      (roundEnergy : Fin N → ℝ) (axis : Fin N → Bool)
      (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ) =>
      let ψ := fun i n (x : E4) => center i n + radius i n • x
      StrictMono σ ∧
      (∀ i, 4 * Real.pi ^ 2 ≤ roundEnergy i) ∧
      (∀ i n, 0 < radius i n) ∧
      (∀ i j, i ≠ j → Tendsto (fun n =>
        radius i n / radius j n + radius j n / radius i n +
          dist (center i n) (center j n) / radius i n) atTop atTop) ∧
      (∀ i, ∃ (N : ASDSectors.NativeSU2Bundle.{v} S4)
        (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model N.Fiber)
        (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
        (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → N.Fiber q),
          ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
            (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
          ∀ (q : S4) (w : TangentSpace (𝓡 4) q),
            A (fun q => f q • t q) q w =
              f q • A t q w + (mvfderiv (𝓡 4) f q w) • t q)
        (energyUp : S4 → ℝ) (b : E4) (fEnergy : E4 → ℝ) (q : ℕ → E4 → ℝ),
        let K := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet)
            (w z : TangentSpace (𝓡 4) p) =>
          S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors N A hA hC a p hp
            (exteriorPower.ιMulti ℝ 2 ![w,z])
        Integrable energyUp S4RoundVolume.roundVolume ∧
        (∀ p, 0 ≤ energyUp p) ∧
        (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet)
          (frame : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
          (frame.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p ∧
            ∀ j k, roundInner p (frame j) (frame k) = if j = k then 1 else 0) →
          energyUp p = ∑ j : Fin 6, physicalFiberSquare
            (K a p hp (frame (ASDGeometry.pairFirst j)) (frame (ASDGeometry.pairSecond j)))) ∧
        ((fun x : E4 => energyUp (sphereMap false x) * conformalDensity x) =ᵐ[(volume : Measure E4)]
          fun x => fEnergy (x - b)) ∧
        Integrable fEnergy (volume : Measure E4) ∧ (∀ x, 0 ≤ fEnergy x) ∧
        (∀ n, Integrable (q n) (volume : Measure E4)) ∧ (∀ n x, 0 ≤ q n x) ∧
        (∀ R : ℝ, 0 < R →
          Tendsto (fun n => ∫ x in Metric.closedBall (0 : E4) R, ‖q n x - fEnergy x‖)
            atTop (𝓝 0)) ∧
        (∀ n (Q : Set E4), MeasurableSet Q →
          (∫ x in Q, q n x) = ∫ x in ψ i n '' Q, density (sourceIndex (σ n)) x) ∧
        roundEnergy i = (∫ p, energyUp p ∂S4RoundVolume.roundVolume))
    let ActualOrbits := fun (N : ℕ) (axis : Fin N → Bool)
      (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ) =>
      ∃ (U : ℕ) (physical : Fin U → Fin N) (rep : Fin N → Fin U)
        (upCenter : Fin U → ℕ → E4) (upRadius : Fin U → ℕ → ℝ)
        (deckIndex : OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν → Fin U ≃ Fin U),
        (∀ i, physical (rep i) = i) ∧
        (∀ i n, upCenter (rep i) n = center i n ∧ upRadius (rep i) n = radius i n) ∧
        (∀ i : Fin N, ((Finset.univ : Finset (Fin U)).filter fun j => physical j = i).card =
          (if axis i then 1 else ν)) ∧
        (∀ i n, 0 < upRadius i n) ∧
        (∀ i, Tendsto (upCenter i) atTop (𝓝 basePoint) ∧ Tendsto (upRadius i) atTop (𝓝 0)) ∧
        (∀ i j : Fin U, i ≠ j → Tendsto (fun n =>
          upRadius i n / upRadius j n + upRadius j n / upRadius i n +
            dist (upCenter i n) (upCenter j n) / upRadius i n) atTop atTop) ∧
        (∀ i, deckIndex 1 i = i) ∧
        (∀ γ δ i, deckIndex (γ * δ) i = deckIndex γ (deckIndex δ i)) ∧
        (∀ i j, physical i = physical j → ∃ γ, deckIndex γ i = j) ∧
        (∀ γ i n, physical (deckIndex γ i) = physical i ∧ upRadius (deckIndex γ i) n = upRadius i n ∧
          upCenter (deckIndex γ i) n =
            ASDAdjoint.deckCoordinates ν (Int.ofNat (Multiplicative.toAdd γ).val) (upCenter i n)) ∧
        (∀ i, axis i = true → ∀ n, ASDGeometry.normalProjection (upCenter (rep i) n) = 0)
    ∃ (N : ℕ) (σ : ℕ → ℕ) (roundEnergy : Fin N → ℝ) (axis : Fin N → Bool)
      (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ),
      Family N σ roundEnergy axis center radius ∧
      ActualOrbits N axis center radius ∧
      ((N : ℝ) ≤ 2 * E / (4 * Real.pi ^ 2 / (ν : ℝ))) ∧
      (∀ (M : ℕ) (τ : ℕ → ℕ) (otherEnergy : Fin M → ℝ) (otherAxis : Fin M → Bool)
        (otherCenter : Fin M → ℕ → E4) (otherRadius : Fin M → ℕ → ℝ),
        Family M τ otherEnergy otherAxis otherCenter otherRadius →
        ActualOrbits M otherAxis otherCenter otherRadius → M ≤ N) ∧
      let ψ := fun i n (x : E4) => center i n + radius i n • x
      let energy := fun i => if axis i then roundEnergy i / (ν : ℝ) else roundEnergy i
      let relativeCenter := fun i j n =>
        (radius i n + radius j n)⁻¹ • (center j n - center i n)
      let scalePart := fun i j n => radius j n / (radius i n + radius j n)
      let compactCenter := fun i j n =>
        (1 + ‖relativeCenter i j n‖)⁻¹ • relativeCenter i j n
      ∃ (subseq : ℕ → ℕ) (collision : Fin N → Fin N → Option E4)
        (scaleLimit : Fin N → Fin N → ℝ) (centerLimit : Fin N → Fin N → E4),
        let c := fun i n => center i (subseq n)
        let r := fun i n => radius i (subseq n)
        let normalizedCenter := fun i j n => (r i n)⁻¹ • (c j n - c i n)
        let ratio := fun i j n => r j n / r i n
        StrictMono subseq ∧ StrictMono (σ ∘ subseq) ∧
        (∀ i j,
          scaleLimit i j ∈ Icc 0 1 ∧ centerLimit i j ∈ Metric.closedBall (0 : E4) 1 ∧
          Tendsto (scalePart i j ∘ subseq) atTop (𝓝 (scaleLimit i j)) ∧
          Tendsto (compactCenter i j ∘ subseq) atTop (𝓝 (centerLimit i j))) ∧
        (∀ i j, i ≠ j →
          Tendsto (fun n => dist (c i n) (c j n) / (r i n + r j n)) atTop atTop ∨
          (∃ p, collision i j = some p ∧ Tendsto (normalizedCenter i j) atTop (𝓝 p) ∧
            Tendsto (ratio i j) atTop (𝓝 0)) ∨
          (∃ p, collision j i = some p ∧ Tendsto (normalizedCenter j i) atTop (𝓝 p) ∧
            Tendsto (ratio j i) atTop (𝓝 0))) ∧
        ∃ R : Fin N → ℝ,
          (∀ i, 1 < R i) ∧
          (∀ I : Finset (Fin N), ∃ δ : Fin N → ℝ,
            let P := fun i => I.image (fun j => (collision i j).getD 0)
            let W := fun i => Metric.closedBall (0 : E4) (R i) \
              ⋃ p ∈ P i, Metric.ball p (δ i)
            (∀ i ∈ I, 0 < δ i ∧ IsCompact (W i) ∧ MeasurableSet (W i)) ∧
            ∀ᶠ n in atTop,
              (∀ i ∈ I, MeasurableSet (ψ i (subseq n) '' W i) ∧
                ENNReal.ofReal (energy i / 2) ≤ μ (sourceIndex (σ (subseq n))) (ψ i (subseq n) '' W i)) ∧
              (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (ψ i (subseq n) '' W i) (ψ j (subseq n) '' W j))) ∧
          Finite (Fin N) ∧ (Nat.card (Fin N) : ℝ) ≤ 2 * E / (4 * Real.pi ^ 2 / (ν : ℝ)) ∧
          ∀ I : Finset (Fin N), ∃ (n : ℕ) (K : Fin N → Set E4),
            (∀ i ∈ I, MeasurableSet (K i) ∧
              ENNReal.ofReal (energy i / 2) ≤ μ n (K i)) ∧
            (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j)) ∧
            (∑ i ∈ I, energy i / 2) ≤ E

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem the_same_round_bubble_deck_orbits_attain_their_actual_global_maximum :
    ExpectedWholeB2613.{v} := by
  intro ν E density sourceIndex basePoint μ hν hBudget hMass hDensity hDensityNonneg Family ActualOrbits
  classical
  let cardinalityBound : ℝ := 2 * E / (4 * Real.pi ^ 2 / (ν : ℝ))
  have hBoundNonneg : 0 ≤ cardinalityBound := by
    dsimp [cardinalityBound]
    positivity
  let Attainable (M : ℕ) : Prop :=
    ∃ (τ : ℕ → ℕ) (roundEnergy : Fin M → ℝ) (axis : Fin M → Bool)
      (center : Fin M → ℕ → E4) (radius : Fin M → ℕ → ℝ),
      Family M τ roundEnergy axis center radius ∧ ActualOrbits M axis center radius
  have extractFor (M : ℕ) (τ : ℕ → ℕ) (roundEnergy : Fin M → ℝ) (axis : Fin M → Bool)
      (center : Fin M → ℕ → E4) (radius : Fin M → ℕ → ℝ)
      (hFamily : Family M τ roundEnergy axis center radius) :=
    @OriginalSeparatedRoundBubblesSupplyTheirActualCommonSubsequenceExtraction.the_same_separated_round_bubbles_supply_their_actual_common_subsequence_extraction.{0,v}
      (Fin M) inferInstance inferInstance ν E density roundEnergy axis (sourceIndex ∘ τ) center radius
      hν hBudget hMass hDensity hDensityNonneg hFamily.2.1 hFamily.2.2.1 hFamily.2.2.2.1
      hFamily.2.2.2.2
  have hCardinalityBound (M : ℕ) (hM : Attainable M) : (M : ℝ) ≤ cardinalityBound := by
    obtain ⟨τ, roundEnergy, axis, center, radius, hFamily, _⟩ := hM
    obtain ⟨_, _, _, _, _, _, _, hProtected⟩ := extractFor M τ roundEnergy axis center radius hFamily
    obtain ⟨_, _, _, _, hCard, _⟩ := hProtected
    simpa only [Nat.card_fin] using hCard
  have hEmpty : Attainable 0 := by
    refine ⟨id, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, ?_, ?_⟩
    · exact ⟨strictMono_id, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i),
        (fun i => Fin.elim0 i), (fun i => Fin.elim0 i)⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, (fun _ => Equiv.refl (Fin 0)),
        (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), (fun i => Fin.elim0 i),
        (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), (fun i => Fin.elim0 i),
        (fun i => Fin.elim0 i), (fun _ _ i => Fin.elim0 i), (fun i => Fin.elim0 i),
        (fun _ i => Fin.elim0 i), (fun i => Fin.elim0 i)⟩
  let upper : ℕ := Nat.floor cardinalityBound
  let N := Nat.findGreatest Attainable upper
  have hN : Attainable N := Nat.findGreatest_spec (Nat.zero_le upper) hEmpty
  have hGreatest (M : ℕ) (hM : Attainable M) : M ≤ N :=
    Nat.le_findGreatest ((Nat.le_floor_iff hBoundNonneg).2 (hCardinalityBound M hM)) hM
  have hSelectedBound := hCardinalityBound N hN
  obtain ⟨σ, roundEnergy, axis, center, radius, hFamily, hOrbits⟩ := hN
  obtain ⟨subseq, collision, scaleLimit, centerLimit, hStrict, hLimits, hSeparated, hProtected⟩ :=
    extractFor N σ roundEnergy axis center radius hFamily
  refine ⟨N, σ, roundEnergy, axis, center, radius, hFamily, hOrbits, hSelectedBound, ?_,
    subseq, collision, scaleLimit, centerLimit, hStrict, hFamily.1.comp hStrict,
    hLimits, hSeparated, hProtected⟩
  intro M τ otherEnergy otherAxis otherCenter otherRadius hOther hOtherOrbits
  exact hGreatest M ⟨τ, otherEnergy, otherAxis, otherCenter, otherRadius, hOther, hOtherOrbits⟩

end KnotHolonomy.ProofExecution20261113.OriginalRoundBubbleDeckOrbitsAttainTheirActualGlobalMaximum
