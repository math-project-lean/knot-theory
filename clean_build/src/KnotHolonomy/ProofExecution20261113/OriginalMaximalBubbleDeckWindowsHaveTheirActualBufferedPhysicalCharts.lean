import KnotHolonomy.ProofExecution20261113.OriginalMaximalBubbleDeckOrbitsSupplyTheirActualWindowAtoms
import KnotHolonomy.ProofExecution20261113.OriginalSelectedSeparatorAtomsHaveTheirActualBufferedPhysicalCover

noncomputable section

open Set Filter MeasureTheory Manifold Bundle KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric (S4 sphereMap conformalDensity roundInner physicalFiberSquare)
open Module (Basis)
open OriginalSeparatorResidualHasItsBufferedPhysicalGoodCharts (BufferedOriginalResidualCover)
open scoped _root_.Topology ENNReal NNReal BigOperators Classical Manifold ContDiff Matrix InnerProductSpace

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalMaximalBubbleDeckWindowsHaveTheirActualBufferedPhysicalCharts

universe v

abbrev E4 := EuclideanSpace ℝ (Fin 4)

set_option linter.unusedVariables false in
def ExpectedWholeB2623 : Prop :=
  ∀ (ν : ℕ) (E : ℝ) (density : ℕ → E4 → ℝ) (sourceIndex : ℕ → ℕ) (basePoint : E4),
    let μ := fun n => (volume : Measure E4).withDensity fun x => ENNReal.ofReal (density n x)
    ∀ (hν : 0 < ν), 0 ≤ E → (∀ n, μ n Set.univ ≤ ENNReal.ofReal E) →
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
          (∀ I : Finset (Fin N), ∃ (n : ℕ) (K : Fin N → Set E4),
            (∀ i ∈ I, MeasurableSet (K i) ∧
              ENNReal.ofReal (energy i / 2) ≤ μ n (K i)) ∧
            (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j)) ∧
            (∑ i ∈ I, energy i / 2) ≤ E) ∧
          letI : NeZero ν := ⟨Nat.ne_of_gt hν⟩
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
            (∀ i, axis i = true → ∀ n, ASDGeometry.normalProjection (upCenter (rep i) n) = 0) ∧
          ∀ ell : ℕ,
            let I := Fin U
            let J := Fin N
            let e := energy
            let μSep := fun n => μ (sourceIndex (σ (subseq n)))
            let sepCenter := fun i n => upCenter i (subseq n)
            let sepRadius := fun i n => upRadius i (subseq n)
            (Nat.card J : ℝ) ≤ 2 * E / (4 * Real.pi ^ 2 / (ν : ℝ)) ∧
            Nat.card I ≤ ν * Nat.card J ∧
            (∀ C : Finset J, ∃ (n : ℕ) (K : J → Set (EuclideanSpace ℝ (Fin 4))),
              (∀ i ∈ C, MeasurableSet (K i) ∧ ENNReal.ofReal (e i / 2) ≤ μSep n (K i)) ∧
              (∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (K i) (K j)) ∧ (∑ i ∈ C, e i / 2) ≤ E) ∧
            ∃ (O : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν →
                  EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
              (subseq : ℕ → ℕ) (r : Finset I → ℕ → ℝ)
              (b : Finset I → ℕ → EuclideanSpace ℝ (Fin 4))
              (limRadius : Finset I → I → ℝ) (y : Finset I → I → EuclideanSpace ℝ (Fin 4))
              (children : Finset I → Finset (Finset I)),
              let normalizedRadius := fun Q i n => sepRadius i (subseq n) / r Q (subseq n)
              let normalizedCenter := fun Q i n => (r Q (subseq n))⁻¹ • (sepCenter i (subseq n) - b Q (subseq n))
              let deckQ := fun γ (Q : Finset I) => Q.map (deckIndex γ).toEmbedding
              StrictMono subseq ∧
              (∀ (z : ℤ) x, O (Multiplicative.ofAdd (z : ZMod ν)) x = ASDAdjoint.deckCoordinates ν z x) ∧
              (∀ x, O 1 x = x) ∧ (∀ γ δ x, O (γ * δ) x = O γ (O δ x)) ∧
              KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell 1 = 1 ∧
              (∀ γ δ, KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell (γ * δ) =
                KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell γ * KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell δ) ∧
              (∀ (Q : Finset I), Q.Nonempty →
                (∀ n, 0 < r Q n ∧
                  (∀ i ∈ Q, sepRadius i n ≤ r Q n) ∧
                  (∀ i ∈ Q, ∀ j ∈ Q, dist (sepCenter i n) (sepCenter j n) ≤ r Q n) ∧
                  ((∃ i ∈ Q, r Q n = sepRadius i n) ∨
                    ∃ i ∈ Q, ∃ j ∈ Q, r Q n = dist (sepCenter i n) (sepCenter j n)) ∧
                  b Q n = (Q.card : ℝ)⁻¹ • ∑ i ∈ Q, sepCenter i n) ∧
                Tendsto (r Q) atTop (𝓝 0) ∧ Tendsto (b Q) atTop (𝓝 basePoint) ∧
                (∀ i ∈ Q, (∀ n, normalizedRadius Q i n ∈ Set.Icc 0 1 ∧ ‖normalizedCenter Q i n‖ ≤ 1) ∧
                  Tendsto (normalizedRadius Q i) atTop (𝓝 (limRadius Q i)) ∧
                  Tendsto (normalizedCenter Q i) atTop (𝓝 (y Q i)) ∧
                  limRadius Q i ∈ Set.Icc 0 1 ∧ ‖y Q i‖ ≤ 1) ∧
                (∀ i ∈ Q, ∀ j ∈ Q, 0 < limRadius Q i → 0 < limRadius Q j → i = j) ∧
                (∀ C, C ∈ children Q ↔
                  ∃ i ∈ Q, limRadius Q i = 0 ∧ ∀ j, j ∈ C ↔ j ∈ Q ∧ limRadius Q j = 0 ∧ y Q j = y Q i) ∧
                (∀ C ∈ children Q, C.Nonempty ∧ C ⊆ Q ∧ C.card < Q.card ∧
                  Tendsto (fun n => r C (subseq n) / r Q (subseq n)) atTop (𝓝 0) ∧
                  ∀ i ∈ C, Tendsto (fun n => (r Q (subseq n))⁻¹ • (b C (subseq n) - b Q (subseq n)))
                    atTop (𝓝 (y Q i))) ∧
                (∀ C ∈ children Q, ∀ D ∈ children Q, C ≠ D → Disjoint C D) ∧
                (∀ i ∈ Q, limRadius Q i = 0 ↔ ∃ C ∈ children Q, i ∈ C) ∧
                ((∀ i ∈ Q, limRadius Q i = 0) → 2 ≤ (children Q).card) ∧
                ∃ ε : ℝ, 0 < ε ∧
                  ∀ᶠ n in atTop, ∀ C ∈ children Q, ∀ D ∈ children Q, C ≠ D →
                    Disjoint (Metric.ball (b C (subseq n)) (ε * r Q (subseq n)))
                      (Metric.ball (b D (subseq n)) (ε * r Q (subseq n)))) ∧
              (∀ γ (Q : Finset I), Q.Nonempty →
                (∀ n, r (deckQ γ Q) n = r Q n ∧ b (deckQ γ Q) n = O γ (b Q n)) ∧
                (∀ i ∈ Q, limRadius (deckQ γ Q) (deckIndex γ i) = limRadius Q i ∧
                  y (deckQ γ Q) (deckIndex γ i) = O γ (y Q i)) ∧
                (∀ C, C ∈ children Q → deckQ γ C ∈ children (deckQ γ Q))) ∧
              ∃ (ε R : ℕ → ℝ),
                let edge := fun (P : Option (Finset I)) (C : Finset I) =>
                  match P with
                  | none => C = Finset.univ ∧ C.Nonempty
                  | some Q => Q.Nonempty ∧ C ∈ children Q
                let parentScale := fun (P : Option (Finset I)) (n : ℕ) =>
                  match P with
                  | none => (1 : ℝ)
                  | some Q => r Q (subseq n)
                let parentCenter := fun (P : Option (Finset I)) (n : ℕ) =>
                  match P with
                  | none => basePoint
                  | some Q => b Q (subseq n)
                let parentLimit := fun (P : Option (Finset I)) (i : I) =>
                  match P with
                  | none => (0 : EuclideanSpace ℝ (Fin 4))
                  | some Q => y Q i
                let movingCenter := fun (C : Finset I) (n : ℕ) => b C (subseq n)
                let inner := fun (C : Finset I) (n : ℕ) => R n * r C (subseq n)
                let outer := fun (P : Option (Finset I)) (n : ℕ) => ε n * parentScale P n
                let c := Real.exp 1
                let valid := fun (P : Option (Finset I)) (C : Finset I) (n : ℕ) (s : ℝ) =>
                  0 < s ∧ inner C n ≤ s / c ∧ s * c ≤ outer P n
                let band := fun (C : Finset I) (n : ℕ) (s : ℝ) =>
                  Metric.ball (movingCenter C n) (s * c) \ Metric.ball (movingCenter C n) (s / c)
                let normalizeAt := fun (C : Finset I) (n : ℕ) (s : ℝ)
                    (z : EuclideanSpace ℝ (Fin 4)) => s⁻¹ • (z - movingCenter C n)
                let standardBand : Set (EuclideanSpace ℝ (Fin 4)) :=
                  Metric.ball 0 c \ Metric.ball 0 c⁻¹
                let energy := fun (C : Finset I) (n : ℕ) (s : ℝ) => ((μSep (subseq n)) (band C n s)).toReal
                let windowSup := fun (P : Option (Finset I)) (C : Finset I) (n : ℕ) =>
                  sSup ({0} ∪ (energy C n) '' {s | valid P C n s})
                (∀ n, 0 < ε n ∧ 0 < R n) ∧
                Tendsto ε atTop (𝓝 0) ∧ Tendsto R atTop atTop ∧
                (∀ P C, edge P C →
                  (∀ i ∈ C, Tendsto (fun n =>
                    dist ((parentScale P n)⁻¹ • (movingCenter C n - parentCenter P n))
                      (parentLimit P i) / ε n) atTop (𝓝 0)) ∧
                  Tendsto (fun n => inner C n / outer P n) atTop (𝓝 0) ∧
                  (∀ᶠ n in atTop, ∃ s, valid P C n s) ∧
                  (∀ i ∈ C, ∀ᶠ n in atTop,
                    parentCenter P n + parentScale P n • parentLimit P i ∈
                      Metric.ball (movingCenter C n) (outer P n)) ∧
                  (∀ n s, valid P C n s →
                    MeasurableSet (band C n s) ∧
                    band C n s ⊆ Metric.ball (movingCenter C n) (outer P n) \
                      Metric.ball (movingCenter C n) (inner C n) ∧
                    normalizeAt C n s ⁻¹' standardBand = band C n s ∧
                    (Measure.map (normalizeAt C n s) (μSep (subseq n))) standardBand =
                      (μSep (subseq n)) (band C n s)) ∧
                  (∀ n, 0 ≤ windowSup P C n ∧ windowSup P C n ≤ E) ∧
                  (¬ Tendsto (windowSup P C) atTop (𝓝 0) →
                    ∃ (η : ℝ) (κ : ℕ → ℕ) (s : ℕ → ℝ), 0 < η ∧ StrictMono κ ∧
                      StrictMono (subseq ∘ κ) ∧
                      (∀ n, valid P C (κ n) (s n) ∧
                        ENNReal.ofReal η ≤
                          (Measure.map (normalizeAt C (κ n) (s n)) (μSep (subseq (κ n)))) standardBand) ∧
                      Tendsto (fun n => s n / r C (subseq (κ n))) atTop atTop ∧
                      Tendsto (fun n => s n / parentScale P (κ n)) atTop (𝓝 0) ∧
                      let H : Set E4 := Metric.closedBall 0 c \ Metric.ball 0 c⁻¹
                      let Kwin : Set E4 := Metric.closedBall 0 (2 * c) \ Metric.ball 0 (c⁻¹ / 2)
                      let windowIndex := subseq ∘ κ
                      let p := fun n => movingCenter C (κ n)
                      let normSelected := fun n => normalizeAt C (κ n) (s n)
                      let affSelected := fun n (x : E4) => p n + s n • x
                      let raw := fun n => Measure.map (normSelected n) (μSep (windowIndex n))
                      Tendsto p atTop (𝓝 basePoint) ∧ Tendsto s atTop (𝓝 0) ∧
                      ∃ (m : ℕ → FiniteMeasure E4) (κ₂ : ℕ → ℕ) (L : FiniteMeasure E4),
                        StrictMono κ₂ ∧ StrictMono (windowIndex ∘ κ₂) ∧
                        (∀ n, (m n : Measure E4) = (raw n).restrict Kwin) ∧
                        Tendsto (m ∘ κ₂) atTop (𝓝 L) ∧
                        (L : Measure E4) Kwinᶜ = 0 ∧ (L : Measure E4) univ ≤ ENNReal.ofReal E ∧
                        ENNReal.ofReal η ≤ (L : Measure E4) H ∧
                        (∀ n (B : Set E4), MeasurableSet B → B ⊆ Kwin →
                          normSelected n ⁻¹' B = affSelected n '' B ∧ (m n : Measure E4) B = μSep (windowIndex n) (affSelected n '' B)) ∧
                        ∀ δ : ℝ, 0 < δ →
                          ∃ T : Finset E4,
                            (∀ x, x ∈ T ↔ x ∈ H ∧ ENNReal.ofReal δ ≤ (L : Measure E4) {x}) ∧
                            (∀ x ∈ H, x ∉ T → ∃ r > 0,
                              Metric.closedBall x r ⊆ interior Kwin ∧
                              (L : Measure E4) (Metric.closedBall x r) < ENNReal.ofReal δ ∧
                              ∀ᶠ n in atTop, (m (κ₂ n) : Measure E4) (Metric.closedBall x r) < ENNReal.ofReal δ) ∧
                            ((T.Nonempty ∧
                              ∃ (κ₃ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono κ₃ ∧
                                StrictMono (windowIndex ∘ κ₂ ∘ κ₃) ∧ Tendsto τ atTop (𝓝 0) ∧ (∀ n, 0 < τ n) ∧
                                (∀ n x, x ∈ T →
                                  let k := κ₂ (κ₃ n)
                                  let q := affSelected k x
                                  let ρ := s k * τ n
                                  Metric.ball x (τ n) ⊆ Kwin ∧ 0 < ρ ∧
                                  dist q (p k) = s k * ‖x‖ ∧
                                  normSelected k ⁻¹' Metric.ball x (τ n) = Metric.ball q ρ ∧
                                  (m k : Measure E4) (Metric.ball x (τ n)) = μSep (windowIndex k) (Metric.ball q ρ) ∧
                                  ENNReal.ofReal (δ / 2) ≤ μSep (windowIndex k) (Metric.ball q ρ)) ∧
                                (∀ᶠ n in atTop, ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
                                  let k := κ₂ (κ₃ n)
                                  Disjoint (Metric.ball (affSelected k x) (s k * τ n)) (Metric.ball (affSelected k y) (s k * τ n))) ∧
                                Tendsto (fun n => (s (κ₂ (κ₃ n)) * τ n) / s (κ₂ (κ₃ n))) atTop (𝓝 0)) ∨
                              (T = ∅ ∧ ∃ x ∈ H, ∃ r > 0,
                                Metric.closedBall x r ⊆ interior Kwin ∧
                                0 < (L : Measure E4) (Metric.ball x r) ∧
                                (L : Measure E4) (Metric.closedBall x r) < ENNReal.ofReal δ ∧
                                (∀ᶠ n in atTop, 0 < (m (κ₂ n) : Measure E4) (Metric.ball x r) ∧
                                  (m (κ₂ n) : Measure E4) (Metric.closedBall x r) < ENNReal.ofReal δ))) ∧
                            (∀ εGeom : ℝ, 0 < εGeom →
                              let stage := fun n => (m (κ₂ n) : Measure E4)
                              let physical := fun n => μSep (windowIndex (κ₂ n))
                              ∃ (rAtom oldRadius : E4 → ℝ) (old : Finset E4),
                                let residual := H \ ⋃ x ∈ T, Metric.ball x (rAtom x)
                                (∀ x ∈ T, 0 < rAtom x ∧ rAtom x < εGeom ∧ Metric.closedBall x (rAtom x) ⊆ interior Kwin ∧
                                  (L : Measure E4) {x} ≤ (L : Measure E4) (H ∩ Metric.ball x (rAtom x)) ∧
                                  (L : Measure E4) (H ∩ Metric.ball x (rAtom x)) ≤
                                    (L : Measure E4) {x} + ENNReal.ofReal εGeom) ∧
                                (∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (Metric.closedBall x (rAtom x)) (Metric.closedBall y (rAtom y))) ∧
                                (L : Measure E4) H = (L : Measure E4) residual +
                                  ∑ x ∈ T, (L : Measure E4) (H ∩ Metric.ball x (rAtom x)) ∧
                                IsCompact residual ∧
                                (∀ y ∈ old, y ∈ residual ∧ 0 < oldRadius y ∧ oldRadius y < εGeom ∧
                                  Metric.closedBall y (oldRadius y) ⊆ interior Kwin ∧
                                  Disjoint (Metric.closedBall y (oldRadius y)) (↑T : Set E4) ∧
                                  (L : Measure E4) (Metric.closedBall y (oldRadius y)) < ENNReal.ofReal δ) ∧
                                residual ⊆ ⋃ y ∈ old, Metric.ball y (oldRadius y) ∧
                                (∀ᶠ n in atTop, ∀ y ∈ old, stage n (Metric.closedBall y (oldRadius y)) < ENNReal.ofReal δ) ∧
                                (∀ n y, y ∈ old →
                                  0 < s (κ₂ n) * oldRadius y ∧
                                  normSelected (κ₂ n) ⁻¹' Metric.closedBall y (oldRadius y) =
                                    Metric.closedBall (affSelected (κ₂ n) y) (s (κ₂ n) * oldRadius y) ∧
                                  stage n (Metric.closedBall y (oldRadius y)) =
                                    physical n (Metric.closedBall (affSelected (κ₂ n) y) (s (κ₂ n) * oldRadius y))) ∧
                                BufferedOriginalResidualCover residual Kwin old oldRadius (L : Measure E4)
                                  stage physical (p ∘ κ₂) (s ∘ κ₂) δ εGeom))) ∧
                (∀ Q, Q.Nonempty → ∀ᶠ n in atTop, ∀ C ∈ children Q, ∀ D ∈ children Q, C ≠ D →
                  Disjoint (Metric.ball (movingCenter C n) (outer (some Q) n))
                    (Metric.ball (movingCenter D n) (outer (some Q) n))) ∧
                (∀ γ P C, edge P C → ∀ n s, valid P C n s →
                  edge (P.map (deckQ γ)) (deckQ γ C) ∧
                  valid (P.map (deckQ γ)) (deckQ γ C) n s ∧
                  (O γ) '' band C n s = band (deckQ γ C) n s ∧
                  ∀ z, normalizeAt (deckQ γ C) n s (O γ z) = O γ (normalizeAt C n s z))

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem the_same_maximal_bubble_deck_windows_have_their_actual_buffered_physical_charts :
    ExpectedWholeB2623.{v} := by
  intro ν E density sourceIndex basePoint μ hν hBudget hMass hDensity hDensityNonneg Family ActualOrbits
  obtain ⟨N, σ, roundEnergy, axis, center, radius, hFamily, hOrbits, hBound, hMaximal,
    subseq, collision, scaleLimit, centerLimit, hSubseq, hComposition, hLimits, hSeparation,
    R, hR, hWindows, hFinite, hCard, hAtOriginal, hSeparators⟩ :=
    OriginalMaximalBubbleDeckOrbitsSupplyTheirActualWindowAtoms.the_same_maximal_bubble_deck_orbits_supply_their_actual_window_atoms.{v}
      ν E density sourceIndex basePoint hν hBudget hMass hDensity hDensityNonneg
  refine ⟨N, σ, roundEnergy, axis, center, radius, hFamily, hOrbits, hBound, hMaximal,
    subseq, collision, scaleLimit, centerLimit, hSubseq, hComposition, hLimits, hSeparation,
    R, hR, hWindows, hFinite, hCard, hAtOriginal, ?_⟩
  obtain ⟨U, physical, rep, upCenter, upRadius, deckIndex, hRep, hRepRead, hFibers, hRadius,
    hBase, hSeparated, hDeckOne, hDeckMul, hTransitive, hDeckRead, hAxis, hForEll⟩ := hSeparators
  refine ⟨U, physical, rep, upCenter, upRadius, deckIndex, hRep, hRepRead, hFibers, hRadius,
    hBase, hSeparated, hDeckOne, hDeckMul, hTransitive, hDeckRead, hAxis, ?_⟩
  intro ell I J e μSep sepCenter sepRadius
  obtain ⟨hCardJ, hCardI, hProtected, O, sepSubseq, r, b, limRadius, y, children,
    hSepSubseq, hSpatial, hOne, hMul, hLiftOne, hLiftMul, hTree, hTreeCovariance, ε, RWindow,
    hPos, hε, hRWindow, hEdgeWindows, hSiblingWindows, hWindowCovariance⟩ := hForEll ell
  refine ⟨hCardJ, hCardI, hProtected, O, sepSubseq, r, b, limRadius, y, children, hSepSubseq,
    hSpatial, hOne, hMul, hLiftOne, hLiftMul, hTree, hTreeCovariance, ε, RWindow, ?_⟩
  intro edge parentScale parentCenter parentLimit movingCenter inner outer c valid band normalizeAt
    standardBand energy windowSup
  refine ⟨hPos, hε, hRWindow, ?_, hSiblingWindows, hWindowCovariance⟩
  intro P C hEdge
  obtain ⟨hCenters, hScaleRatio, hValidEventually, hContains, hBand, hSup, hPositive⟩ :=
    hEdgeWindows P C hEdge
  refine ⟨hCenters, hScaleRatio, hValidEventually, hContains, hBand, hSup, ?_⟩
  intro hNotSmall
  obtain ⟨η, κ, s, hη, hκ, hSelectedIndex, hSelected, hLarge, hSmall, hMeasure⟩ :=
    hPositive hNotSmall
  refine ⟨η, κ, s, hη, hκ, hSelectedIndex, hSelected, hLarge, hSmall, ?_⟩
  intro H Kwin windowIndex p normSelected affSelected raw
  have hChild : C.Nonempty := by
    cases P with
    | none => exact hEdge.2
    | some Q =>
      have hQ : Q.Nonempty ∧ C ∈ children Q := hEdge
      obtain ⟨_, _, _, _, _, _, hChildren, _⟩ := hTree Q hQ.1
      exact (hChildren C hQ.2).1
  have hCenterLimit : Tendsto p atTop (𝓝 basePoint) := by
    simpa only [p, movingCenter, Function.comp_def] using
      (hTree C hChild).2.2.1.comp hSelectedIndex.tendsto_atTop
  have hRadiusLimit : Tendsto s atTop (𝓝 0) := by
    cases P with
    | none => simpa only [parentScale, div_one] using hSmall
    | some Q =>
      have hQ : Q.Nonempty ∧ C ∈ children Q := hEdge
      have hParentRadius : Tendsto (fun n => r Q (sepSubseq (κ n))) atTop (𝓝 0) := by
        simpa only [Function.comp_def] using
          (hTree Q hQ.1).2.1.comp hSelectedIndex.tendsto_atTop
      have hParentPositive (n : ℕ) : 0 < r Q (sepSubseq (κ n)) :=
        ((hTree Q hQ.1).1 (sepSubseq (κ n))).1
      have readProduct : (fun n => s n / r Q (sepSubseq (κ n)) * r Q (sepSubseq (κ n))) = s :=
        funext fun n => div_mul_cancel₀ _ (ne_of_gt (hParentPositive n))
      simpa only [parentScale, zero_mul, readProduct] using hSmall.mul hParentRadius
  refine ⟨hCenterLimit, hRadiusLimit, ?_⟩
  obtain ⟨m, κ₂, L, hκ₂, hWindowIndex, hm, hLimit, hSupport, hMassBound, hPositiveH, hReads, hAtoms⟩ :=
    hMeasure
  refine ⟨m, κ₂, L, hκ₂, hWindowIndex, hm, hLimit, hSupport, hMassBound, hPositiveH, hReads, ?_⟩
  intro δ hδ
  obtain ⟨T, hThreshold, hSubthreshold, hAtomAlternative⟩ := hAtoms δ hδ
  refine ⟨T, hThreshold, hSubthreshold, hAtomAlternative, ?_⟩
  intro εGeom hεGeom stage physicalStage
  exact
    (OriginalSelectedSeparatorAtomsHaveTheirActualBufferedPhysicalCover.the_same_selected_separator_atoms_have_their_actual_buffered_physical_cover
      μSep windowIndex κ₂ p s m L T δ εGeom hSelectedIndex hκ₂
      (fun n => (hSelected n).1.1) hδ hεGeom hm hThreshold hSubthreshold).2

end KnotHolonomy.ProofExecution20261113.OriginalMaximalBubbleDeckWindowsHaveTheirActualBufferedPhysicalCharts
