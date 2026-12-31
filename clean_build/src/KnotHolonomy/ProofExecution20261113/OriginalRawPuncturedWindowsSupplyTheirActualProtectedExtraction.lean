import KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType
import KnotHolonomy.ProofExecution20261113.OriginalPuncturedBubbleWindowsSupplyTheirActualProtectedExtraction

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalRawPuncturedWindowsSupplyTheirActualProtectedExtraction

universe u

open OriginalPuncturedBubbleWindowsSupplyTheirActualProtectedExtraction (E4)

open private protectedObservedWindow from
  KnotHolonomy.ProofExecution20261113.OriginalObservedAtlasFglobalPuncturedMassWholeType

def ExpectedWholeB2690 : Prop :=
  ∀ (J : Type u) [DecidableEq J]
    (ν : ℕ) (E : ℝ) (U : Set E4)
    (raw e : ℕ → E4 → ℝ) (q : J → ℕ → E4 → ℝ) (fEnergy : J → E4 → ℝ)
    (axis : J → Bool) (sourceIndex : ℕ → ℕ)
    (center : J → ℕ → E4) (radius : J → ℕ → ℝ) (collision : J → J → Option E4),
    let μ := fun n => (volume : Measure E4).withDensity (ENNReal.ofReal ∘ raw n)
    let μcut := fun n => (volume : Measure E4).withDensity (ENNReal.ofReal ∘ e n)
    let energy := fun i => ∫ x, fEnergy i x ∂(volume : Measure E4)
    let ψ := fun i n (x : E4) => center i n + radius i n • x
    let normalizedCenter := fun i j n => (radius i n)⁻¹ • (center j n - center i n)
    let ratio := fun i j n => radius j n / radius i n
    0 < ν → 0 ≤ E → (∀ n, μ n Set.univ ≤ ENNReal.ofReal E) →
    (∀ i, (if axis i then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) ≤ energy i) →
    (∀ i n, 0 < radius i n) →
    (∀ i j, i ≠ j →
      Tendsto (fun n => dist (center i n) (center j n) / (radius i n + radius j n))
        atTop atTop ∨
      (∃ p, collision i j = some p ∧ Tendsto (normalizedCenter i j) atTop (𝓝 p) ∧
        Tendsto (ratio i j) atTop (𝓝 0)) ∨
      (∃ p, collision j i = some p ∧ Tendsto (normalizedCenter j i) atTop (𝓝 p) ∧
        Tendsto (ratio j i) atTop (𝓝 0))) →
    (∀ i, protectedObservedWindow U raw e (q i) (fEnergy i) sourceIndex (ψ i)) →
    ∃ R : J → ℝ,
      (∀ i, 1 < R i) ∧
      (∀ i n, Integrable (q i n) (volume : Measure E4) ∧ (∀ x, 0 ≤ q i n x) ∧
        ∀ Q : Set E4, MeasurableSet Q →
          (∫ x in Q, q i n x) = ∫ x in ψ i n '' Q, e (sourceIndex n) x) ∧
      (∀ I : Finset J, ∃ δ : J → ℝ,
        let P := fun i => I.image (fun j => (collision i j).getD 0)
        let W := fun i => Metric.closedBall (0 : E4) (R i) \
          ⋃ p ∈ P i, Metric.ball p (δ i)
        (∀ i ∈ I, 0 < δ i ∧ IsCompact (W i) ∧ MeasurableSet (W i) ∧
          energy i / 2 < ∫ x in W i, fEnergy i x) ∧
        ∀ᶠ n in atTop,
          (∀ i ∈ I,
            let K := ψ i n '' W i
            MeasurableSet K ∧ K ⊆ U ∧
            μ (sourceIndex n) K = μcut (sourceIndex n) K ∧
            (∫ x in K, raw (sourceIndex n) x) = (∫ x in K, e (sourceIndex n) x) ∧
            energy i / 2 ≤ (∫ x in W i, q i n x) ∧
            ENNReal.ofReal (energy i / 2) ≤ μ (sourceIndex n) K) ∧
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (ψ i n '' W i) (ψ j n '' W j))) ∧
      Finite J ∧ (Nat.card J : ℝ) ≤ 2 * E / (4 * Real.pi ^ 2 / (ν : ℝ)) ∧
      ∀ I : Finset J, ∃ (n : ℕ) (K : J → Set E4),
        (∀ i ∈ I, MeasurableSet (K i) ∧
          ENNReal.ofReal (energy i / 2) ≤ μ n (K i)) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j)) ∧
        (∑ i ∈ I, energy i / 2) ≤ E


open private far_affine_windows nested_affine_windows from
  KnotHolonomy.ProofExecution20261113.OriginalPuncturedBubbleWindowsSupplyTheirActualProtectedExtraction

theorem the_same_raw_punctured_windows_supply_their_actual_protected_extraction :
    ExpectedWholeB2690.{u} := by
  intro J instJ ν E U raw e q fEnergy axis sourceIndex center radius collision
    μ μcut energy ψ normalizedCenter ratio hν hE hMass hFloor hRadius hSeparation hWindow
  classical
  choose R hR hProtected using fun i => (hWindow i).2.2.2
  have hFiniteWindows (I : Finset J) : ∃ δ : J → ℝ,
      let P := fun i => I.image (fun j => (collision i j).getD 0)
      let W := fun i => Metric.closedBall (0 : E4) (R i) \
        ⋃ p ∈ P i, Metric.ball p (δ i)
      (∀ i ∈ I, 0 < δ i ∧ IsCompact (W i) ∧ MeasurableSet (W i) ∧
        energy i / 2 < ∫ x in W i, fEnergy i x) ∧
      ∀ᶠ n in atTop,
        (∀ i ∈ I,
          let K := ψ i n '' W i
          MeasurableSet K ∧ K ⊆ U ∧
          μ (sourceIndex n) K = μcut (sourceIndex n) K ∧
          (∫ x in K, raw (sourceIndex n) x) = (∫ x in K, e (sourceIndex n) x) ∧
          energy i / 2 ≤ (∫ x in W i, q i n x) ∧
          ENNReal.ofReal (energy i / 2) ≤ μ (sourceIndex n) K) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (ψ i n '' W i) (ψ j n '' W j)) := by
    let P (i : J) : Finset E4 := I.image (fun j => (collision i j).getD 0)
    choose δ hδ using fun i => hProtected i (P i)
    let W (i : J) : Set E4 := Metric.closedBall (0 : E4) (R i) \
      ⋃ p ∈ P i, Metric.ball p (δ i)
    have hWBall (i : J) : W i ⊆ Metric.closedBall 0 (R i) := sdiff_subset
    have hOneWindow (i : J) : ∀ᶠ n in atTop,
        let K := ψ i n '' W i
        MeasurableSet K ∧ K ⊆ U ∧
        μ (sourceIndex n) K = μcut (sourceIndex n) K ∧
        (∫ x in K, raw (sourceIndex n) x) = (∫ x in K, e (sourceIndex n) x) ∧
        energy i / 2 ≤ (∫ x in W i, q i n x) ∧
        ENNReal.ofReal (energy i / 2) ≤ μ (sourceIndex n) K := by
      obtain ⟨_, _, _, _, hImage, hMoving⟩ := hδ i
      filter_upwards [hMoving (fun p _ => p) (fun _ _ => 0)
        (fun _ _ => tendsto_const_nhds) (fun _ _ => tendsto_const_nhds)] with n hn
      obtain ⟨_, hQ, hCut, hU, hRawCut, hIntegral⟩ := hn
      refine ⟨hImage n, hU, hRawCut, hIntegral, hQ, ?_⟩
      exact hCut.trans_eq hRawCut.symm
    have hNested (i j : J) (hj : j ∈ I) (p : E4) (hCollision : collision i j = some p)
        (hCenter : Tendsto (normalizedCenter i j) atTop (𝓝 p))
        (hRatio : Tendsto (ratio i j) atTop (𝓝 0)) :
        ∀ᶠ n in atTop, Disjoint (ψ i n '' W i) (ψ j n '' W j) := by
      have hp : p ∈ P i :=
        Finset.mem_image.mpr ⟨j, hj, by simp [hCollision]⟩
      let pseq (q : E4) (n : ℕ) := if q = p then normalizedCenter i j n else q
      let hole (q : E4) (n : ℕ) := if q = p then ratio i j n * R j else 0
      have hpseq (q : E4) (_ : q ∈ P i) : Tendsto (pseq q) atTop (𝓝 q) := by
        by_cases hq : q = p
        · subst q
          simpa [pseq] using hCenter
        · simp [pseq, hq]
      have hhole (q : E4) (_ : q ∈ P i) : Tendsto (hole q) atTop (𝓝 0) := by
        by_cases hq : q = p
        · subst q
          have hProduct : Tendsto (fun n => ratio i j n * R j) atTop (𝓝 (0 * R j)) :=
            hRatio.mul tendsto_const_nhds
          simpa [hole] using hProduct
        · simp [hole, hq]
      obtain ⟨_, _, _, _, _, hMoving⟩ := hδ i
      filter_upwards [hMoving pseq hole hpseq hhole] with n hn
      have hHole : Disjoint (W i)
          (Metric.closedBall (normalizedCenter i j n) (ratio i j n * R j)) := by
        simpa [pseq, hole] using hn.1 p hp
      exact nested_affine_windows (hRadius i n) (hRadius j n) (hWBall j) hHole
    have hPairs : ∀ᶠ n in atTop, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        Disjoint (ψ i n '' W i) (ψ j n '' W j) := by
      refine (eventually_all_finset I).2 (fun i hi =>
        (eventually_all_finset I).2 (fun j hj => ?_))
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ hne => (hne hij).elim
      · have hpairs : ∀ᶠ n in atTop, Disjoint (ψ i n '' W i) (ψ j n '' W j) := by
          rcases hSeparation i j hij with hFar | ⟨p, hp, hc, hr⟩ | ⟨p, hp, hc, hr⟩
          · exact far_affine_windows (center i) (center j) (radius i) (radius j)
              (R i) (R j) (W i) (W j) (hRadius i) (hRadius j) (hWBall i) (hWBall j) hFar
          · exact hNested i j hj p hp hc hr
          · exact (hNested j i hi p hp hc hr).mono fun _ h => h.symm
        exact hpairs.mono fun _ h _ => h
    refine ⟨δ, ?_, ((eventually_all_finset I).2 fun i _ => hOneWindow i).and hPairs⟩
    intro i _
    exact ⟨(hδ i).1, (hδ i).2.1, (hδ i).2.2.1, (hδ i).2.2.2.1⟩
  have hExtractionInput (I : Finset J) : ∃ (n : ℕ) (K : J → Set E4),
      (∀ i ∈ I, MeasurableSet (K i) ∧ ENNReal.ofReal (energy i / 2) ≤ μ n (K i)) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j)) := by
    obtain ⟨δ, _, hEventually⟩ := hFiniteWindows I
    obtain ⟨n, hn⟩ := hEventually.exists
    refine ⟨sourceIndex n,
      fun i => ψ i n '' (Metric.closedBall (0 : E4) (R i) \
        ⋃ p ∈ I.image (fun j => (collision i j).getD 0), Metric.ball p (δ i)), ?_, hn.2⟩
    intro i hi
    exact ⟨(hn.1 i hi).1, (hn.1 i hi).2.2.2.2.2⟩
  refine ⟨R, hR, ?_, hFiniteWindows, ?_⟩
  · intro i n
    exact ⟨(hWindow i).1 n, (hWindow i).2.1 n, (hWindow i).2.2.1 n⟩
  · exact @OriginalASDRoundBubblesBoundTheirActualProtectedExtraction.the_same_protected_bubble_regions_bound_actual_extraction.{u, 0}
      J E4 instJ (inferInstance : MeasurableSpace E4) μ ν E hν hE hMass energy axis hFloor hExtractionInput

end KnotHolonomy.ProofExecution20261113.OriginalRawPuncturedWindowsSupplyTheirActualProtectedExtraction
