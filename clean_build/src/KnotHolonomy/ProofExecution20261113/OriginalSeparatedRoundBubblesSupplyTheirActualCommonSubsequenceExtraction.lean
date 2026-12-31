import KnotHolonomy.ProofExecution20261113.OriginalRoundBubblePacketsSupplyTheirActualFiniteProtectedExtraction
import KnotHolonomy.ProofExecution20261113.OriginalSeparatedBubbleCentersSupplyTheirActualCollisionSubsequence

noncomputable section

open Set Filter MeasureTheory Manifold Bundle KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric (S4 sphereMap conformalDensity roundInner physicalFiberSquare)
open Module (Basis)
open scoped _root_.Topology ENNReal BigOperators Classical Manifold ContDiff Matrix InnerProductSpace

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalSeparatedRoundBubblesSupplyTheirActualCommonSubsequenceExtraction

universe u v

abbrev E4 := EuclideanSpace ℝ (Fin 4)

def ExpectedWholeB2606 : Prop :=
  ∀ (J : Type u) [DecidableEq J] [Countable J]
    (ν : ℕ) (E : ℝ) (density : ℕ → E4 → ℝ)
    (roundEnergy : J → ℝ) (axis : J → Bool) (sourceIndex : ℕ → ℕ)
    (center : J → ℕ → E4) (radius : J → ℕ → ℝ),
    let ψ := fun i n (x : E4) => center i n + radius i n • x
    let μ := fun n => (volume : Measure E4).withDensity fun x => ENNReal.ofReal (density n x)
    let energy := fun i => if axis i then roundEnergy i / (ν : ℝ) else roundEnergy i
    0 < ν → 0 ≤ E → (∀ n, μ n Set.univ ≤ ENNReal.ofReal E) →
    (∀ n, Integrable (density n) (volume : Measure E4)) →
    (∀ n x, 0 ≤ density n x) →
    (∀ i, 4 * Real.pi ^ 2 ≤ roundEnergy i) →
    (∀ i n, 0 < radius i n) →
    (∀ i j, i ≠ j → Tendsto (fun n =>
      radius i n / radius j n + radius j n / radius i n +
        dist (center i n) (center j n) / radius i n) atTop atTop) →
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
        (∫ x in Q, q n x) = ∫ x in ψ i n '' Q, density (sourceIndex n) x) ∧
      roundEnergy i = (∫ p, energyUp p ∂S4RoundVolume.roundVolume)) →
    let relativeCenter := fun i j n =>
      (radius i n + radius j n)⁻¹ • (center j n - center i n)
    let scalePart := fun i j n => radius j n / (radius i n + radius j n)
    let compactCenter := fun i j n =>
      (1 + ‖relativeCenter i j n‖)⁻¹ • relativeCenter i j n
    ∃ (subseq : ℕ → ℕ) (collision : J → J → Option E4)
      (scaleLimit : J → J → ℝ) (centerLimit : J → J → E4),
      let c := fun i n => center i (subseq n)
      let r := fun i n => radius i (subseq n)
      let normalizedCenter := fun i j n => (r i n)⁻¹ • (c j n - c i n)
      let ratio := fun i j n => r j n / r i n
      StrictMono subseq ∧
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
      ∃ R : J → ℝ,
        (∀ i, 1 < R i) ∧
        (∀ I : Finset J, ∃ δ : J → ℝ,
          let P := fun i => I.image (fun j => (collision i j).getD 0)
          let W := fun i => Metric.closedBall (0 : E4) (R i) \
            ⋃ p ∈ P i, Metric.ball p (δ i)
          (∀ i ∈ I, 0 < δ i ∧ IsCompact (W i) ∧ MeasurableSet (W i)) ∧
          ∀ᶠ n in atTop,
            (∀ i ∈ I, MeasurableSet (ψ i (subseq n) '' W i) ∧
              ENNReal.ofReal (energy i / 2) ≤ μ (sourceIndex (subseq n)) (ψ i (subseq n) '' W i)) ∧
            (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (ψ i (subseq n) '' W i) (ψ j (subseq n) '' W j))) ∧
        Finite J ∧ (Nat.card J : ℝ) ≤ 2 * E / (4 * Real.pi ^ 2 / (ν : ℝ)) ∧
        ∀ I : Finset J, ∃ (n : ℕ) (K : J → Set E4),
          (∀ i ∈ I, MeasurableSet (K i) ∧
            ENNReal.ofReal (energy i / 2) ≤ μ n (K i)) ∧
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j)) ∧
          (∑ i ∈ I, energy i / 2) ≤ E


/-- Every original round packet and protected window is restricted along the
single subsequence carrying the collision data. -/
theorem the_same_separated_round_bubbles_supply_their_actual_common_subsequence_extraction :
    ExpectedWholeB2606.{u,v} := by
  intro J instDec instCount ν E density roundEnergy axis sourceIndex center radius
    ψ μ energy hν hBudget hMass hDensity hDensityNonneg hRound hRadius hSeparation hPackets
    relativeCenter scalePart compactCenter
  obtain ⟨subseq, collision, scaleLimit, centerLimit, hStrict, hLimits, hTrichotomy⟩ :=
    @OriginalSeparatedBubbleCentersSupplyTheirActualCollisionSubsequence.the_same_separated_bubble_centers_supply_their_actual_collision_subsequence.{u}
      J instCount center radius hRadius hSeparation
  refine ⟨subseq, collision, scaleLimit, centerLimit, hStrict, hLimits, hTrichotomy, ?_⟩
  refine @OriginalRoundBubblePacketsSupplyTheirActualFiniteProtectedExtraction.the_same_round_bubble_packets_supply_their_actual_finite_protected_extraction.{u,v}
    J instDec ν E density roundEnergy axis (sourceIndex ∘ subseq)
    (fun i => center i ∘ subseq) (fun i => radius i ∘ subseq) collision
    hν hBudget hMass hDensity hDensityNonneg hRound (fun i n => hRadius i (subseq n)) hTrichotomy ?_
  intro i
  obtain ⟨N, A, hA, hC, energyUp, b, fEnergy, q, hUp, hUpNonneg, hSix, hChart, hf, hfNonneg,
    hq, hqNonneg, hLocal, hChange, hRoundRead⟩ := hPackets i
  refine ⟨N, A, hA, hC, energyUp, b, fEnergy, q ∘ subseq, hUp, hUpNonneg, hSix, hChart,
    hf, hfNonneg, fun n => hq (subseq n), fun n x => hqNonneg (subseq n) x,
    ?_, fun n Q hQ => hChange (subseq n) Q hQ, hRoundRead⟩
  intro R hR
  exact (hLocal R hR).comp hStrict.tendsto_atTop

end KnotHolonomy.ProofExecution20261113.OriginalSeparatedRoundBubblesSupplyTheirActualCommonSubsequenceExtraction
