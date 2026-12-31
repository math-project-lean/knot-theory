import KnotHolonomy.ProofExecution20261113.OriginalRawPuncturedWindowsSupplyTheirActualProtectedExtraction
import KnotHolonomy.ProofExecution20261113.OriginalSeparatedBubbleCentersSupplyTheirActualCollisionSubsequence

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalSeparatedRawWindowsUseTheirActualCommonSubsequence

universe u

open OriginalPuncturedBubbleWindowsSupplyTheirActualProtectedExtraction (E4)

open private protectedObservedWindow from
  KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType

def ExpectedWholeB2693 : Prop :=
  ∀ (J : Type u) [DecidableEq J] [Countable J]
    (ν : ℕ) (E : ℝ) (U : Set E4)
    (raw e : ℕ → E4 → ℝ) (q : J → ℕ → E4 → ℝ) (fEnergy : J → E4 → ℝ)
    (axis : J → Bool) (sourceIndex : ℕ → ℕ)
    (center : J → ℕ → E4) (radius : J → ℕ → ℝ),
    let μ := fun n => (volume : Measure E4).withDensity (ENNReal.ofReal ∘ raw n)
    let μcut := fun n => (volume : Measure E4).withDensity (ENNReal.ofReal ∘ e n)
    let energy := fun i => ∫ x, fEnergy i x ∂(volume : Measure E4)
    let ψ := fun i n (x : E4) => center i n + radius i n • x
    0 < ν → 0 ≤ E → (∀ n, μ n Set.univ ≤ ENNReal.ofReal E) →
    (∀ i, (if axis i then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) ≤ energy i) →
    (∀ i n, 0 < radius i n) →
    (∀ i j, i ≠ j → Tendsto (fun n =>
      radius i n / radius j n + radius j n / radius i n +
        dist (center i n) (center j n) / radius i n) atTop atTop) →
    (∀ i, protectedObservedWindow U raw e (q i) (fEnergy i) sourceIndex (ψ i)) →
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
      let sourceIndex' := sourceIndex ∘ subseq
      let q' := fun i n => q i (subseq n)
      let ψ' := fun i n => ψ i (subseq n)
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
      (∀ i, protectedObservedWindow U raw e (q' i) (fEnergy i) sourceIndex' (ψ' i)) ∧
      ∃ R : J → ℝ,
        (∀ i, 1 < R i) ∧
        (∀ i n, Integrable (q' i n) (volume : Measure E4) ∧ (∀ x, 0 ≤ q' i n x) ∧
          ∀ Q : Set E4, MeasurableSet Q →
            (∫ x in Q, q' i n x) = ∫ x in ψ' i n '' Q, e (sourceIndex' n) x) ∧
        (∀ I : Finset J, ∃ δ : J → ℝ,
          let P := fun i => I.image (fun j => (collision i j).getD 0)
          let W := fun i => Metric.closedBall (0 : E4) (R i) \
            ⋃ p ∈ P i, Metric.ball p (δ i)
          (∀ i ∈ I, 0 < δ i ∧ IsCompact (W i) ∧ MeasurableSet (W i) ∧
            energy i / 2 < ∫ x in W i, fEnergy i x) ∧
          ∀ᶠ n in atTop,
            (∀ i ∈ I,
              let K := ψ' i n '' W i
              MeasurableSet K ∧ K ⊆ U ∧
              μ (sourceIndex' n) K = μcut (sourceIndex' n) K ∧
              (∫ x in K, raw (sourceIndex' n) x) = (∫ x in K, e (sourceIndex' n) x) ∧
              energy i / 2 ≤ (∫ x in W i, q' i n x) ∧
              ENNReal.ofReal (energy i / 2) ≤ μ (sourceIndex' n) K) ∧
            (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (ψ' i n '' W i) (ψ' j n '' W j))) ∧
        Finite J ∧ (Nat.card J : ℝ) ≤ 2 * E / (4 * Real.pi ^ 2 / (ν : ℝ)) ∧
        ∀ I : Finset J, ∃ (n : ℕ) (K : J → Set E4),
          (∀ i ∈ I, MeasurableSet (K i) ∧
            ENNReal.ofReal (energy i / 2) ≤ μ n (K i)) ∧
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j)) ∧
          (∑ i ∈ I, energy i / 2) ≤ E


private theorem protectedObservedWindow_subsequence
    {U : Set E4} {raw e q : ℕ → E4 → ℝ} {fEnergy : E4 → ℝ}
    {index subseq : ℕ → ℕ} {ψ : ℕ → E4 → E4}
    (hSubseq : StrictMono subseq)
    (hWindow : protectedObservedWindow U raw e q fEnergy index ψ) :
    protectedObservedWindow U raw e (q ∘ subseq) fEnergy (index ∘ subseq) (ψ ∘ subseq) := by
  obtain ⟨hIntegrable, hNonnegative, hTransfer, R, hR, hProtected⟩ := hWindow
  refine ⟨fun n => hIntegrable (subseq n), fun n => hNonnegative (subseq n),
    fun n => hTransfer (subseq n), R, hR, ?_⟩
  intro P
  obtain ⟨δ, hδ, hCompact, hMeas, hEnergy, hImage, hMoving⟩ := hProtected P
  refine ⟨δ, hδ, hCompact, hMeas, hEnergy, fun n => hImage (subseq n), ?_⟩
  intro pseq hole hpseq hhole
  let W : Set E4 := Metric.closedBall (0 : E4) R \ ⋃ p ∈ P, Metric.ball p δ
  have hAvoid (p : E4) (hp : p ∈ P) :
      ∀ᶠ n in atTop, Disjoint W (Metric.closedBall (pseq p n) (hole p n)) := by
    have hThird : 0 < δ / 3 := div_pos hδ (by norm_num)
    filter_upwards [Metric.tendsto_nhds.mp (hpseq p hp) (δ / 3) hThird,
      Metric.tendsto_nhds.mp (hhole p hp) (δ / 3) hThird] with n hnCenter hnHole
    refine Set.disjoint_left.2 ?_
    intro x hxWindow hxHole
    have hRadius : hole p n < δ / 3 :=
      lt_of_le_of_lt (by simpa only [Real.dist_eq, sub_zero] using le_abs_self (hole p n)) hnHole
    have hInHole : dist x (pseq p n) ≤ hole p n := Metric.mem_closedBall.mp hxHole
    have hTriangle := dist_triangle x (pseq p n) p
    have hxBall : x ∈ Metric.ball p δ := by
      apply Metric.mem_ball.mpr
      linarith
    exact hxWindow.2 (mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨hp, hxBall⟩⟩)
  have hOriginal := hSubseq.tendsto_atTop.eventually <|
    hMoving (fun p _ => p) (fun _ _ => 0)
      (fun _ _ => tendsto_const_nhds) (fun _ _ => tendsto_const_nhds)
  filter_upwards [(eventually_all_finset P).2 hAvoid, hOriginal] with n hnAvoid hnOriginal
  exact ⟨hnAvoid, hnOriginal.2⟩

theorem the_same_separated_raw_windows_use_their_actual_common_subsequence :
    ExpectedWholeB2693.{u} := by
  intro J instJ countableJ ν E U raw e q fEnergy axis sourceIndex center radius
    μ μcut energy ψ hν hE hMass hFloor hRadius hSeparation hWindow
  obtain ⟨subseq, collision, scaleLimit, centerLimit, hSubseq, hLimits, hCollision⟩ :=
    @OriginalSeparatedBubbleCentersSupplyTheirActualCollisionSubsequence.the_same_separated_bubble_centers_supply_their_actual_collision_subsequence.{u}
      J countableJ center radius hRadius hSeparation
  have hWindow' (i : J) : protectedObservedWindow U raw e
      (fun n => q i (subseq n)) (fEnergy i) (sourceIndex ∘ subseq) (fun n => ψ i (subseq n)) :=
    protectedObservedWindow_subsequence hSubseq (hWindow i)
  refine ⟨subseq, collision, scaleLimit, centerLimit, hSubseq, hLimits, hCollision, hWindow', ?_⟩
  exact @OriginalRawPuncturedWindowsSupplyTheirActualProtectedExtraction.the_same_raw_punctured_windows_supply_their_actual_protected_extraction.{u}
    J instJ ν E U raw e (fun i n => q i (subseq n)) fEnergy axis (sourceIndex ∘ subseq)
    (fun i n => center i (subseq n)) (fun i n => radius i (subseq n)) collision
    hν hE hMass hFloor (fun i n => hRadius i (subseq n)) hCollision hWindow'

end KnotHolonomy.ProofExecution20261113.OriginalSeparatedRawWindowsUseTheirActualCommonSubsequence
