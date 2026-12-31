import KnotHolonomy.ProofExecution20261113.OriginalRoundBubbleKeepsItsActualPuncturedProtectedMass
import KnotHolonomy.ProofExecution20261113.OriginalPuncturedBubbleWindowsSupplyTheirActualProtectedExtraction

noncomputable section

open Set Filter MeasureTheory Manifold Bundle KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric (S4 sphereMap conformalDensity roundInner physicalFiberSquare)
open Module (Basis)
open scoped _root_.Topology ENNReal BigOperators Classical Manifold ContDiff Matrix InnerProductSpace

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalRoundBubblePacketsSupplyTheirActualFiniteProtectedExtraction

universe u v

abbrev E4 := EuclideanSpace ℝ (Fin 4)

def ExpectedWholeB2604 : Prop :=
  ∀ (J : Type u) [DecidableEq J]
    (ν : ℕ) (E : ℝ) (density : ℕ → E4 → ℝ)
    (roundEnergy : J → ℝ) (axis : J → Bool) (sourceIndex : ℕ → ℕ)
    (center : J → ℕ → E4) (radius : J → ℕ → ℝ)
    (collision : J → J → Option E4),
    let ψ := fun i n (x : E4) => center i n + radius i n • x
    let normalizedCenter := fun i j n => (radius i n)⁻¹ • (center j n - center i n)
    let ratio := fun i j n => radius j n / radius i n
    let μ := fun n => (volume : Measure E4).withDensity fun x => ENNReal.ofReal (density n x)
    let energy := fun i => if axis i then roundEnergy i / (ν : ℝ) else roundEnergy i
    0 < ν → 0 ≤ E → (∀ n, μ n Set.univ ≤ ENNReal.ofReal E) →
    (∀ n, Integrable (density n) (volume : Measure E4)) →
    (∀ n x, 0 ≤ density n x) →
    (∀ i, 4 * Real.pi ^ 2 ≤ roundEnergy i) →
    (∀ i n, 0 < radius i n) →
    (∀ i j, i ≠ j →
      Tendsto (fun n => dist (center i n) (center j n) / (radius i n + radius j n))
        atTop atTop ∨
      (∃ p, collision i j = some p ∧ Tendsto (normalizedCenter i j) atTop (𝓝 p) ∧
        Tendsto (ratio i j) atTop (𝓝 0)) ∨
      (∃ p, collision j i = some p ∧ Tendsto (normalizedCenter j i) atTop (𝓝 p) ∧
        Tendsto (ratio j i) atTop (𝓝 0))) →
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
    ∃ R : J → ℝ,
      (∀ i, 1 < R i) ∧
      (∀ I : Finset J, ∃ δ : J → ℝ,
        let P := fun i => I.image (fun j => (collision i j).getD 0)
        let W := fun i => Metric.closedBall (0 : E4) (R i) \
          ⋃ p ∈ P i, Metric.ball p (δ i)
        (∀ i ∈ I, 0 < δ i ∧ IsCompact (W i) ∧ MeasurableSet (W i)) ∧
        ∀ᶠ n in atTop,
          (∀ i ∈ I, MeasurableSet (ψ i n '' W i) ∧
            ENNReal.ofReal (energy i / 2) ≤ μ (sourceIndex n) (ψ i n '' W i)) ∧
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (ψ i n '' W i) (ψ j n '' W j))) ∧
      Finite J ∧ (Nat.card J : ℝ) ≤ 2 * E / (4 * Real.pi ^ 2 / (ν : ℝ)) ∧
      ∀ I : Finset J, ∃ (n : ℕ) (K : J → Set E4),
        (∀ i ∈ I, MeasurableSet (K i) ∧
          ENNReal.ofReal (energy i / 2) ≤ μ n (K i)) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j)) ∧
        (∑ i ∈ I, energy i / 2) ≤ E

end KnotHolonomy.ProofExecution20261113.OriginalRoundBubblePacketsSupplyTheirActualFiniteProtectedExtraction


set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalRoundBubblePacketsSupplyTheirActualFiniteProtectedExtraction

universe u v

theorem the_same_round_bubble_packets_supply_their_actual_finite_protected_extraction :
    ExpectedWholeB2604.{u,v} := by
  intro J instJ ν E density roundEnergy axis sourceIndex center radius collision ψ normalizedCenter ratio μ energy
    hν hBudget hTotal hDensity hDensityNonneg hRound hRadius hSeparation hPackets
  have hνPos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hνOne : (1 : ℝ) ≤ (ν : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hν)
  have hRoundPos (i : J) : 0 < roundEnergy i :=
    lt_of_lt_of_le (by positivity : 0 < 4 * Real.pi ^ 2) (hRound i)
  have hFloor (i : J) :
      (if axis i then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) ≤ energy i := by
    cases hAxis : axis i
    · simpa [energy, hAxis] using hRound i
    · simpa [energy, hAxis] using div_le_div_of_nonneg_right (hRound i) hνPos.le
  have hHalf (i : J) : energy i / 2 ≤ roundEnergy i / 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    cases hAxis : axis i
    · simp [energy, hAxis]
    · simpa [energy, hAxis] using div_le_self (hRoundPos i).le hνOne
  refine @OriginalPuncturedBubbleWindowsSupplyTheirActualProtectedExtraction.the_same_punctured_bubble_windows_supply_their_actual_protected_extraction
    J instJ ν E μ energy axis sourceIndex center radius collision
      hν hBudget hTotal hFloor hRadius hSeparation ?_
  intro i
  obtain ⟨N, A, hA, hC, energyUp, b, fEnergy, q, hUp, hUpNonneg, hSix, hChart, hf, hfNonneg,
    hq, hqNonneg, hLocal, hChange, hRoundRead⟩ := hPackets i
  have hProtected :=
    @OriginalRoundBubbleKeepsItsActualPuncturedProtectedMass.the_same_round_bubble_keeps_its_actual_punctured_protected_mass
      N A hA hC energyUp hUp hUpNonneg hSix b fEnergy q hChart hf hfNonneg hq hqNonneg hLocal
        (center i) (radius i) sourceIndex density (hRadius i) hDensity hDensityNonneg hChange
  have hPositive : 0 < ∫ x, fEnergy x ∂(volume : Measure E4) :=
    (hRoundPos i).trans_eq (hRoundRead.trans hProtected.1)
  obtain ⟨R, hR, hWindow⟩ := hProtected.2 hPositive
  refine ⟨R, hR, ?_⟩
  intro P
  obtain ⟨δ, hδ, hCompact, hMeas, _hWindowMass, hImage, hEventually⟩ := hWindow P
  refine ⟨δ, hδ, hCompact, hMeas, hImage, ?_⟩
  intro pseq hole hpseq hhole
  have hHalfSphere : energy i / 2 ≤ (∫ p, energyUp p ∂S4RoundVolume.roundVolume) / 2 :=
    (hHalf i).trans_eq (congrArg (fun r : ℝ => r / 2) hRoundRead)
  filter_upwards [hEventually pseq hole hpseq hhole] with n hn
  exact ⟨hn.1, (ENNReal.ofReal_le_ofReal hHalfSphere).trans hn.2.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalRoundBubblePacketsSupplyTheirActualFiniteProtectedExtraction
