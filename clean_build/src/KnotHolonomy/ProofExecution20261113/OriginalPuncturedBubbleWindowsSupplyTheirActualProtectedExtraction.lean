import KnotHolonomy.ProofExecution20261113.OriginalASDRoundBubblesBoundTheirActualProtectedExtraction

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal BigOperators Classical

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalPuncturedBubbleWindowsSupplyTheirActualProtectedExtraction

universe u

abbrev E4 := EuclideanSpace ℝ (Fin 4)

def ExpectedWholeB2603 : Prop :=
  ∀ (J : Type u) [DecidableEq J]
    (ν : ℕ) (E : ℝ) (μ : ℕ → Measure E4)
    (energy : J → ℝ) (axis : J → Bool) (sourceIndex : ℕ → ℕ)
    (center : J → ℕ → E4) (radius : J → ℕ → ℝ)
    (collision : J → J → Option E4),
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
    (∀ i, ∃ R : ℝ, 1 < R ∧
      ∀ P : Finset E4, ∃ δ : ℝ, 0 < δ ∧
        let W := Metric.closedBall (0 : E4) R \
          ⋃ p ∈ P, Metric.ball p δ
        IsCompact W ∧ MeasurableSet W ∧
        (∀ n, MeasurableSet (ψ i n '' W)) ∧
        ∀ (pseq : E4 → ℕ → E4) (hole : E4 → ℕ → ℝ),
          (∀ p ∈ P, Tendsto (pseq p) atTop (𝓝 p)) →
          (∀ p ∈ P, Tendsto (hole p) atTop (𝓝 0)) →
          ∀ᶠ n in atTop,
            (∀ p ∈ P, Disjoint W (Metric.closedBall (pseq p n) (hole p n))) ∧
            ENNReal.ofReal (energy i / 2) ≤ μ (sourceIndex n) (ψ i n '' W)) →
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

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private theorem affine_distance_le (a x : E4) {r R : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ Metric.closedBall (0 : E4) R) : dist (a + r • x) a ≤ r * R := by
  have hxNorm : ‖x‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hSub : (a + r • x) - a = r • x := by abel
  rw [dist_eq_norm, hSub, norm_smul, Real.norm_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left hxNorm hr

private theorem far_affine_windows
    (a b : ℕ → E4) (r s : ℕ → ℝ) (R S : ℝ) (W X : Set E4)
    (hr : ∀ n, 0 < r n) (hs : ∀ n, 0 < s n)
    (hW : W ⊆ Metric.closedBall 0 R) (hX : X ⊆ Metric.closedBall 0 S)
    (hFar : Tendsto (fun n => dist (a n) (b n) / (r n + s n)) atTop atTop) :
    ∀ᶠ n in atTop, Disjoint ((fun x => a n + r n • x) '' W)
      ((fun y => b n + s n • y) '' X) := by
  filter_upwards [(tendsto_atTop.1 hFar) (max R S + 1)] with n hn
  have hSumPos : 0 < r n + s n := add_pos (hr n) (hs n)
  have hFarNow : max R S * (r n + s n) < dist (a n) (b n) :=
    (lt_div_iff₀ hSumPos).mp (lt_of_lt_of_le (lt_add_of_pos_right _ zero_lt_one) hn)
  refine Set.disjoint_left.2 ?_
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  have ha : dist (a n + r n • x) (a n) ≤ r n * R :=
    affine_distance_le (a n) x (hr n).le (hW hx)
  have hb : dist (a n + r n • x) (b n) ≤ s n * S := by
    change b n + s n • y = a n + r n • x at hyx
    rw [← hyx]
    exact affine_distance_le (b n) y (hs n).le (hX hy)
  have hNear : dist (a n) (b n) ≤ max R S * (r n + s n) := by
    calc
      dist (a n) (b n) ≤ dist (a n) (a n + r n • x) + dist (a n + r n • x) (b n) :=
        dist_triangle _ _ _
      _ ≤ r n * R + s n * S := add_le_add (by rwa [dist_comm]) hb
      _ ≤ r n * max R S + s n * max R S :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (hr n).le)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (hs n).le)
      _ = max R S * (r n + s n) := by ring
  exact (not_lt_of_ge hNear) hFarNow

private theorem nested_affine_windows {a b : E4} {r s R : ℝ} {W X : Set E4}
    (hr : 0 < r) (hs : 0 < s) (hX : X ⊆ Metric.closedBall 0 R)
    (hHole : Disjoint W (Metric.closedBall (r⁻¹ • (b - a)) ((s / r) * R))) :
    Disjoint ((fun x => a + r • x) '' W) ((fun y => b + s • y) '' X) := by
  refine Set.disjoint_left.2 ?_
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  have hScaled : r • x = (b - a) + s • y := by
    calc
      r • x = (a + r • x) - a := by abel
      _ = (b + s • y) - a := congrArg (fun w : E4 => w - a) hyx.symm
      _ = (b - a) + s • y := by abel
  have hCoords : x = r⁻¹ • (b - a) + (s / r) • y := by
    calc
      x = r⁻¹ • (r • x) := (inv_smul_smul₀ hr.ne' x).symm
      _ = _ := by rw [hScaled, smul_add, smul_smul, div_eq_inv_mul]
  have hxHole : x ∈ Metric.closedBall (r⁻¹ • (b - a)) ((s / r) * R) := by
    rw [hCoords, Metric.mem_closedBall]
    exact affine_distance_le (r⁻¹ • (b - a)) y (div_nonneg hs.le hr.le) (hX hy)
  exact Set.disjoint_left.mp hHole hx hxHole

theorem the_same_punctured_bubble_windows_supply_their_actual_protected_extraction :
    ExpectedWholeB2603.{u} := by
  intro J instJ ν E μ energy axis sourceIndex center radius collision ψ normalizedCenter ratio
    hν hE hMass hFloor hRadius hSeparation hWindow
  classical
  choose R hR hProtected using hWindow
  have hFiniteWindows (I : Finset J) : ∃ δ : J → ℝ,
      let P := fun i => I.image (fun j => (collision i j).getD 0)
      let W := fun i => Metric.closedBall (0 : E4) (R i) \
        ⋃ p ∈ P i, Metric.ball p (δ i)
      (∀ i ∈ I, 0 < δ i ∧ IsCompact (W i) ∧ MeasurableSet (W i)) ∧
      ∀ᶠ n in atTop,
        (∀ i ∈ I, MeasurableSet (ψ i n '' W i) ∧
          ENNReal.ofReal (energy i / 2) ≤ μ (sourceIndex n) (ψ i n '' W i)) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (ψ i n '' W i) (ψ j n '' W j)) := by
    let P (i : J) : Finset E4 := I.image (fun j => (collision i j).getD 0)
    choose δ hδ using fun i => hProtected i (P i)
    let W (i : J) : Set E4 := Metric.closedBall (0 : E4) (R i) \
        ⋃ p ∈ P i, Metric.ball p (δ i)
    have hWBall (i : J) : W i ⊆ Metric.closedBall 0 (R i) := sdiff_subset
    have hOneMass (i : J) : ∀ᶠ n in atTop, MeasurableSet (ψ i n '' W i) ∧
        ENNReal.ofReal (energy i / 2) ≤ μ (sourceIndex n) (ψ i n '' W i) := by
      obtain ⟨_, _, _, hImage, hMoving⟩ := hδ i
      filter_upwards [hMoving (fun p _ => p) (fun _ _ => 0)
        (fun _ _ => tendsto_const_nhds) (fun _ _ => tendsto_const_nhds)] with n hn
      exact ⟨hImage n, hn.2⟩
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
      obtain ⟨_, _, _, _, hMoving⟩ := hδ i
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
    have hMassAll : ∀ᶠ n in atTop, ∀ i ∈ I, MeasurableSet (ψ i n '' W i) ∧
        ENNReal.ofReal (energy i / 2) ≤ μ (sourceIndex n) (ψ i n '' W i) :=
      (eventually_all_finset I).2 fun i _ => hOneMass i
    refine ⟨δ, ?_, hMassAll.and hPairs⟩
    intro i _
    exact ⟨(hδ i).1, (hδ i).2.1, (hδ i).2.2.1⟩
  have hExtractionInput (I : Finset J) : ∃ (n : ℕ) (K : J → Set E4),
      (∀ i ∈ I, MeasurableSet (K i) ∧ ENNReal.ofReal (energy i / 2) ≤ μ n (K i)) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j)) := by
    obtain ⟨δ, _, hEventually⟩ := hFiniteWindows I
    obtain ⟨n, hn⟩ := hEventually.exists
    exact ⟨sourceIndex n,
      fun i => ψ i n '' (Metric.closedBall (0 : E4) (R i) \
        ⋃ p ∈ I.image (fun j => (collision i j).getD 0), Metric.ball p (δ i)), hn⟩
  refine ⟨R, hR, hFiniteWindows, ?_⟩
  exact @OriginalASDRoundBubblesBoundTheirActualProtectedExtraction.the_same_protected_bubble_regions_bound_actual_extraction.{u, 0}
    J E4 instJ (inferInstance : MeasurableSpace E4) μ ν E hν hE hMass energy axis hFloor hExtractionInput

end KnotHolonomy.ProofExecution20261113.OriginalPuncturedBubbleWindowsSupplyTheirActualProtectedExtraction
