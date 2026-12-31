import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
import KnotHolonomy.ProofExecution20261113.OriginalASDRoundBubblesBoundTheirActualProtectedExtraction

noncomputable section
open Set Filter MeasureTheory Finset KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace KnotHolonomy.ProofExecution20261113.OriginalProtectedBubbleOrbitsHaveTheirActualFiniteSeparators

universe u


private abbrev Ambient := EuclideanSpace ℝ (Fin 4)

section FiniteGeometry

variable {I : Type u}
variable (x : I → ℕ → Ambient) (ρ : I → ℕ → ℝ)

private def scaleValues (Q : Finset I) (n : ℕ) : Finset ℝ := by
  classical
  exact (Q.image fun i => ρ i n) ∪ ((Q ×ˢ Q).image fun ij => dist (x ij.1 n) (x ij.2 n))

private theorem mem_scaleValues (Q : Finset I) (n : ℕ) {z : ℝ} :
    z ∈ scaleValues x ρ Q n ↔ (∃ i ∈ Q, ρ i n = z) ∨
      ∃ i ∈ Q, ∃ j ∈ Q, dist (x i n) (x j n) = z := by
  classical
  unfold scaleValues
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (h | ⟨⟨i, j⟩, hij, he⟩)
    · exact Or.inl h
    · have hmem := Finset.mem_product.mp hij
      exact Or.inr ⟨i, hmem.1, j, hmem.2, he⟩
  · rintro (h | ⟨i, hi, j, hj, he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, he⟩

private theorem scaleValues_nonempty (Q : Finset I) (hQ : Q.Nonempty) (n : ℕ) :
    (scaleValues x ρ Q n).Nonempty := by
  obtain ⟨i, hi⟩ := hQ
  exact ⟨ρ i n, (mem_scaleValues x ρ Q n).2 (Or.inl ⟨i, hi, rfl⟩)⟩

private def separatorScale (Q : Finset I) (n : ℕ) : ℝ :=
  if hQ : Q.Nonempty then (scaleValues x ρ Q n).max' (scaleValues_nonempty x ρ Q hQ n) else 0

private theorem separatorScale_spec {Q : Finset I} (hQ : Q.Nonempty) (n : ℕ) :
    (∀ i ∈ Q, ρ i n ≤ separatorScale x ρ Q n) ∧
    (∀ i ∈ Q, ∀ j ∈ Q, dist (x i n) (x j n) ≤ separatorScale x ρ Q n) ∧
    ((∃ i ∈ Q, separatorScale x ρ Q n = ρ i n) ∨
      ∃ i ∈ Q, ∃ j ∈ Q, separatorScale x ρ Q n = dist (x i n) (x j n)) := by
  have hMaximum : separatorScale x ρ Q n = (scaleValues x ρ Q n).max'
      (scaleValues_nonempty x ρ Q hQ n) := dite_eq_left hQ
  have hUpper (z : ℝ) (hz : z ∈ scaleValues x ρ Q n) : z ≤ separatorScale x ρ Q n :=
    hMaximum.symm ▸ Finset.le_max' _ z hz
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact hUpper _ ((mem_scaleValues x ρ Q n).2 (Or.inl ⟨i, hi, rfl⟩))
  · intro i hi j hj
    exact hUpper _ ((mem_scaleValues x ρ Q n).2 (Or.inr ⟨i, hi, j, hj, rfl⟩))
  · have hAttained : separatorScale x ρ Q n ∈ scaleValues x ρ Q n :=
      hMaximum.symm ▸ Finset.max'_mem _ _
    rcases (mem_scaleValues x ρ Q n).1 hAttained with ⟨i, hi, he⟩ | ⟨i, hi, j, hj, he⟩
    · exact Or.inl ⟨i, hi, he.symm⟩
    · exact Or.inr ⟨i, hi, j, hj, he.symm⟩

private theorem separatorScale_pos (hρ : ∀ i n, 0 < ρ i n) {Q : Finset I}
    (hQ : Q.Nonempty) (n : ℕ) : 0 < separatorScale x ρ Q n := by
  obtain ⟨i, hi⟩ := hQ
  exact (hρ i n).trans_le ((separatorScale_spec x ρ ⟨i, hi⟩ n).1 i hi)

private def average (Q : Finset I) (f : I → Ambient) : Ambient :=
  (Q.card : ℝ)⁻¹ • ∑ i ∈ Q, f i

private theorem average_const {Q : Finset I} (hQ : Q.Nonempty) (a : Ambient) :
    average Q (fun _ => a) = a := by
  have hCard : (Q.card : ℝ) ≠ 0 := by exact_mod_cast hQ.card_pos.ne'
  rw [average, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hCard, one_smul]

private theorem average_sub {Q : Finset I} (hQ : Q.Nonempty) (f : I → Ambient) (a : Ambient) :
    average Q (fun i => f i - a) = average Q f - a := by
  have ha := average_const hQ a
  unfold average at ha ⊢
  rw [Finset.sum_sub_distrib, smul_sub, ha]

private theorem sub_average {Q : Finset I} (hQ : Q.Nonempty) (f : I → Ambient) (a : Ambient) :
    average Q (fun i => a - f i) = a - average Q f := by
  have ha := average_const hQ a
  unfold average at ha ⊢
  rw [Finset.sum_sub_distrib, smul_sub, ha]

private theorem average_smul (Q : Finset I) (f : I → Ambient) (c : ℝ) :
    average Q (fun i => c • f i) = c • average Q f := by
  unfold average
  rw [Finset.smul_sum.symm, smul_comm]

private theorem tendsto_average {Q : Finset I} (hQ : Q.Nonempty) {f : I → ℕ → Ambient}
    {a : Ambient} (h : ∀ i ∈ Q, Tendsto (f i) atTop (𝓝 a)) :
    Tendsto (fun n => average Q fun i => f i n) atTop (𝓝 a) := by
  have hSum := tendsto_finsetSum Q h
  have hAverage : Tendsto (fun n => average Q fun i => f i n) atTop
      (𝓝 (average Q fun _ => a)) :=
    tendsto_const_nhds.smul hSum
  rwa [average_const hQ a] at hAverage

private theorem center_sub_average_le {Q : Finset I} (hQ : Q.Nonempty) {i : I}
    (hi : i ∈ Q) (n : ℕ) :
    ‖x i n - average Q (fun j => x j n)‖ ≤ separatorScale x ρ Q n := by
  have hCard : 0 < (Q.card : ℝ) := by exact_mod_cast hQ.card_pos
  have hSum : ‖∑ j ∈ Q, (x i n - x j n)‖ ≤ (Q.card : ℝ) * separatorScale x ρ Q n := by
    calc
      _ ≤ ∑ j ∈ Q, ‖x i n - x j n‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Q, separatorScale x ρ Q n :=
        Finset.sum_le_sum fun j hj => by
          rw [← dist_eq_norm]
          exact (separatorScale_spec x ρ hQ n).2.1 i hi j hj
      _ = _ := by simp
  rw [← sub_average hQ (fun j => x j n) (x i n), average, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hCard)]
  calc
    _ ≤ (Q.card : ℝ)⁻¹ * ((Q.card : ℝ) * separatorScale x ρ Q n) :=
      mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hCard.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hCard.ne', one_mul]

private theorem normalized_dist {r : ℝ} (hr : 0 < r) (a b z : Ambient) :
    dist (r⁻¹ • (a - z)) (r⁻¹ • (b - z)) = dist a b / r := by
  rw [dist_eq_norm, ← smul_sub]
  have he : a - z - (b - z) = a - b := by abel
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), div_eq_inv_mul, dist_eq_norm]

private theorem tendsto_small_scale [Fintype I] (hρ : ∀ i n, 0 < ρ i n) {Q : Finset I}
    (hQ : Q.Nonempty) (φ : ℕ → ℕ) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hRadi : ∀ i ∈ Q, Tendsto (fun n => ρ i (φ n) / a n) atTop (𝓝 0))
    (hDist : ∀ i ∈ Q, ∀ j ∈ Q,
      Tendsto (fun n => dist (x i (φ n)) (x j (φ n)) / a n) atTop (𝓝 0)) :
    Tendsto (fun n => separatorScale x ρ Q (φ n) / a n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro l hl
    exact Eventually.of_forall fun n => hl.trans
      (div_pos (separatorScale_pos x ρ hρ hQ (φ n)) (ha n))
  · intro ε hε
    have hR : ∀ᶠ n in atTop, ∀ i ∈ Q, ρ i (φ n) / a n < ε :=
      (Filter.eventually_all_finset Q).2 fun i hi => (hRadi i hi).eventually_lt_const hε
    have hD : ∀ᶠ n in atTop, ∀ i ∈ Q, ∀ j ∈ Q, dist (x i (φ n)) (x j (φ n)) / a n < ε :=
      (Filter.eventually_all_finset Q).2 fun i hi =>
        (Filter.eventually_all_finset Q).2 fun j hj => (hDist i hi j hj).eventually_lt_const hε
    filter_upwards [hR, hD] with n hnR hnD
    rcases (separatorScale_spec x ρ hQ (φ n)).2.2 with ⟨i, hi, he⟩ | ⟨i, hi, j, hj, he⟩
    · rw [he]
      exact hnR i hi
    · rw [he]
      exact hnD i hi j hj

private theorem separatorScale_zero [Fintype I] (hρ : ∀ i n, 0 < ρ i n) {Q : Finset I}
    (hQ : Q.Nonempty) {a : Ambient}
    (hCenters : ∀ i, Tendsto (x i) atTop (𝓝 a))
    (hRadii : ∀ i, Tendsto (ρ i) atTop (𝓝 0)) :
    Tendsto (separatorScale x ρ Q) atTop (𝓝 0) := by
  apply (fun h => ?_) (tendsto_small_scale x ρ hρ hQ id (a := fun _ => 1) (fun _ => zero_lt_one)
    (fun i _ => by simpa using hRadii i)
    (fun i _ j _ => by simpa using (hCenters i).dist (hCenters j)))
  simpa using h

private def normalizedPair (Q : Finset I) (i : I) (n : ℕ) : ℝ × Ambient :=
  (ρ i n / separatorScale x ρ Q n,
    (separatorScale x ρ Q n)⁻¹ • (x i n - average Q (fun j => x j n)))

private theorem normalizedPair_bounds (hρ : ∀ i n, 0 < ρ i n) {Q : Finset I}
    {i : I} (hi : i ∈ Q) (n : ℕ) :
    (normalizedPair x ρ Q i n).1 ∈ Set.Icc 0 1 ∧ ‖(normalizedPair x ρ Q i n).2‖ ≤ 1 := by
  have hQ : Q.Nonempty := ⟨i, hi⟩
  have hr := separatorScale_pos x ρ hρ hQ n
  refine ⟨⟨div_nonneg (hρ i n).le hr.le, (div_le_one₀ hr).2 ?_⟩, ?_⟩
  · exact (separatorScale_spec x ρ hQ n).1 i hi
  · change ‖(separatorScale x ρ Q n)⁻¹ • (x i n - average Q (fun j => x j n))‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact (mul_le_mul_of_nonneg_left (center_sub_average_le x ρ hQ hi n)
      (inv_nonneg.mpr hr.le)).trans_eq (inv_mul_cancel₀ hr.ne')

private theorem common_subsequence [Fintype I] (hρ : ∀ i n, 0 < ρ i n) :
    ∃ (φ : ℕ → ℕ) (L : Finset I → I → ℝ × Ambient), StrictMono φ ∧
      ∀ Q i, i ∈ Q →
        Tendsto (fun n => (normalizedPair x ρ Q i (φ n)).1) atTop (𝓝 (L Q i).1) ∧
        Tendsto (fun n => (normalizedPair x ρ Q i (φ n)).2) atTop (𝓝 (L Q i).2) ∧
        (L Q i).1 ∈ Set.Icc 0 1 ∧ ‖(L Q i).2‖ ≤ 1 := by
  classical
  let D : Set (ℝ × Ambient) := (Set.Icc 0 1) ×ˢ Metric.closedBall 0 1
  let S : Set (Finset I → I → ℝ × Ambient) := Set.univ.pi (fun _ => Set.univ.pi (fun _ => D))
  let f (n : ℕ) (Q : Finset I) (i : I) :=
    if i ∈ Q then normalizedPair x ρ Q i n else (0, 0)
  have hD : IsCompact D := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hD
  have hMem (n : ℕ) : f n ∈ S := by
    intro Q _ i _
    by_cases hi : i ∈ Q
    · have h := normalizedPair_bounds x ρ hρ hi n
      simpa [f, hi, D, Metric.mem_closedBall, dist_zero_right] using h
    · simp [f, hi, D, Metric.mem_closedBall]
  obtain ⟨L, hL, φ, hφ, hlim⟩ := hS.tendsto_subseq hMem
  refine ⟨φ, L, hφ, ?_⟩
  intro Q i hi
  have hPair : Tendsto (fun n => f (φ n) Q i) atTop (𝓝 (L Q i)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim Q) i
  have hBounds : L Q i ∈ D := hL Q (Set.mem_univ _) i (Set.mem_univ _)
  have hFirst := (continuous_fst.tendsto (L Q i)).comp hPair
  have hSecond := (continuous_snd.tendsto (L Q i)).comp hPair
  exact ⟨by simpa [Function.comp_def, f, hi] using hFirst,
    by simpa [Function.comp_def, f, hi] using hSecond, hBounds.1,
    by simpa [Metric.mem_closedBall, dist_zero_right] using hBounds.2⟩

end FiniteGeometry

section Children

variable {I : Type u}
variable (L : Finset I → I → ℝ × Ambient)

private def childClass (Q : Finset I) (i : I) : Finset I := by
  classical
  exact Q.filter fun j => (L Q j).1 = 0 ∧ (L Q j).2 = (L Q i).2

private def separatorChildren (Q : Finset I) : Finset (Finset I) := by
  classical
  exact (Q.filter fun i => (L Q i).1 = 0).image (childClass L Q)

private theorem mem_childClass {Q : Finset I} {i j : I} :
    j ∈ childClass L Q i ↔ j ∈ Q ∧ (L Q j).1 = 0 ∧ (L Q j).2 = (L Q i).2 := by
  classical
  exact Finset.mem_filter

private theorem mem_separatorChildren {Q C : Finset I} :
    C ∈ separatorChildren L Q ↔ ∃ i ∈ Q, (L Q i).1 = 0 ∧
      ∀ j, j ∈ C ↔ j ∈ Q ∧ (L Q j).1 = 0 ∧ (L Q j).2 = (L Q i).2 := by
  classical
  rw [separatorChildren, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    exact ⟨i, hi.1, hi.2, fun _ => mem_childClass L⟩
  · rintro ⟨i, hi, hZero, hClass⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hZero⟩, Finset.ext fun j =>
      (mem_childClass L).trans (hClass j).symm⟩

private theorem childClass_data {Q C : Finset I} (hC : C ∈ separatorChildren L Q) :
    C.Nonempty ∧ C ⊆ Q ∧ (∀ i ∈ C, (L Q i).1 = 0) ∧
      ∀ i ∈ C, ∀ j ∈ C, (L Q i).2 = (L Q j).2 := by
  obtain ⟨a, ha, hZero, hClass⟩ := (mem_separatorChildren L).mp hC
  exact ⟨⟨a, (hClass a).mpr ⟨ha, hZero, rfl⟩⟩,
    fun _ hi => ((hClass _).mp hi).1, fun i hi => ((hClass i).mp hi).2.1,
    fun i hi j hj => ((hClass i).mp hi).2.2.trans ((hClass j).mp hj).2.2.symm⟩

private theorem different_child_locations {Q C D : Finset I}
    (hC : C ∈ separatorChildren L Q) (hD : D ∈ separatorChildren L Q) (hCD : C ≠ D)
    {i j : I} (hi : i ∈ C) (hj : j ∈ D) :
    (L Q i).2 ≠ (L Q j).2 := by
  obtain ⟨a, _, _, hClass⟩ := (mem_separatorChildren L).mp hC
  obtain ⟨b, _, _, hOther⟩ := (mem_separatorChildren L).mp hD
  intro h
  have hab : (L Q a).2 = (L Q b).2 :=
    ((hClass i).mp hi).2.2.symm.trans (h.trans ((hOther j).mp hj).2.2)
  apply hCD
  ext k
  rw [hClass k, hOther k, hab]

private theorem separatorChildren_disjoint {Q C D : Finset I}
    (hC : C ∈ separatorChildren L Q) (hD : D ∈ separatorChildren L Q) (hCD : C ≠ D) :
    Disjoint C D := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact different_child_locations L hC hD hCD hi hj rfl

private theorem separatorChildren_cover {Q : Finset I} {i : I} (hi : i ∈ Q) :
    (L Q i).1 = 0 ↔ ∃ C ∈ separatorChildren L Q, i ∈ C := by
  constructor
  · intro hZero
    refine ⟨childClass L Q i, ?_, (mem_childClass L).mpr ⟨hi, hZero, rfl⟩⟩
    exact (mem_separatorChildren L).mpr ⟨i, hi, hZero, fun _ => mem_childClass L⟩
  · rintro ⟨C, hC, hMem⟩
    exact (childClass_data L hC).2.2.1 i hMem

variable (x : I → ℕ → Ambient) (ρ : I → ℕ → ℝ)

private theorem normalized_gap_formula {a b r d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : r ≠ 0) :
    a / b + b / a + d / a =
      (a / r) / (b / r) + (b / r) / (a / r) + (d / r) / (a / r) := by
  field_simp [ha, hb, hr]

private theorem at_most_one_positive_scale (hρ : ∀ i n, 0 < ρ i n)
    (hSeparated : ∀ i j : I, i ≠ j → Tendsto (fun n =>
      ρ i n / ρ j n + ρ j n / ρ i n + dist (x i n) (x j n) / ρ i n) atTop atTop)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {Q : Finset I}
    (hLimit : ∀ i ∈ Q,
      Tendsto (fun n => (normalizedPair x ρ Q i (φ n)).1) atTop (𝓝 (L Q i).1) ∧
      Tendsto (fun n => (normalizedPair x ρ Q i (φ n)).2) atTop (𝓝 (L Q i).2))
    {i j : I} (hi : i ∈ Q) (hj : j ∈ Q) (hLi : 0 < (L Q i).1) (hLj : 0 < (L Q j).1) :
    i = j := by
  by_contra hne
  have hiL := hLimit i hi
  have hjL := hLimit j hj
  have hFinite := ((hiL.1.div hjL.1 hLj.ne').add (hjL.1.div hiL.1 hLi.ne')).add
    ((hiL.2.dist hjL.2).div hiL.1 hLi.ne')
  have hScale (n : ℕ) : 0 < separatorScale x ρ Q (φ n) :=
    separatorScale_pos x ρ hρ ⟨i, hi⟩ (φ n)
  have hDist (n : ℕ) :
      dist (normalizedPair x ρ Q i (φ n)).2 (normalizedPair x ρ Q j (φ n)).2 =
        dist (x i (φ n)) (x j (φ n)) / separatorScale x ρ Q (φ n) :=
    normalized_dist (hScale n) _ _ _
  have hRewrite (n : ℕ) :
      ρ i (φ n) / ρ j (φ n) + ρ j (φ n) / ρ i (φ n) +
          dist (x i (φ n)) (x j (φ n)) / ρ i (φ n) =
        (ρ i (φ n) / separatorScale x ρ Q (φ n)) /
          (ρ j (φ n) / separatorScale x ρ Q (φ n)) +
        (ρ j (φ n) / separatorScale x ρ Q (φ n)) /
          (ρ i (φ n) / separatorScale x ρ Q (φ n)) +
        (dist (x i (φ n)) (x j (φ n)) / separatorScale x ρ Q (φ n)) /
          (ρ i (φ n) / separatorScale x ρ Q (φ n)) :=
    normalized_gap_formula (hρ i (φ n)).ne' (hρ j (φ n)).ne' (hScale n).ne'
  have hTop := (hSeparated i j hne).comp hφ.tendsto_atTop
  apply not_tendsto_atTop_of_tendsto_nhds hFinite
  refine hTop.congr fun n => ?_
  change _ = (normalizedPair x ρ Q i (φ n)).1 / (normalizedPair x ρ Q j (φ n)).1 +
    (normalizedPair x ρ Q j (φ n)).1 / (normalizedPair x ρ Q i (φ n)).1 +
    dist (normalizedPair x ρ Q i (φ n)).2 (normalizedPair x ρ Q j (φ n)).2 /
      (normalizedPair x ρ Q i (φ n)).1
  rw [hDist n]
  exact hRewrite n

private theorem child_geometry [Fintype I] (hρ : ∀ i n, 0 < ρ i n)
    (φ : ℕ → ℕ) {Q C : Finset I} (hQ : Q.Nonempty)
    (hLimit : ∀ i ∈ Q,
      Tendsto (fun n => (normalizedPair x ρ Q i (φ n)).1) atTop (𝓝 (L Q i).1) ∧
      Tendsto (fun n => (normalizedPair x ρ Q i (φ n)).2) atTop (𝓝 (L Q i).2))
    (hC : C ∈ separatorChildren L Q) :
    C.Nonempty ∧ C ⊆ Q ∧ C.card < Q.card ∧
      Tendsto (fun n => separatorScale x ρ C (φ n) / separatorScale x ρ Q (φ n)) atTop (𝓝 0) ∧
      ∀ i ∈ C, Tendsto (fun n => (separatorScale x ρ Q (φ n))⁻¹ •
        (average C (fun j => x j (φ n)) - average Q (fun j => x j (φ n)))) atTop (𝓝 (L Q i).2) := by
  obtain ⟨hNonempty, hSubset, hZero, hShared⟩ := childClass_data L hC
  have hr (n : ℕ) : 0 < separatorScale x ρ Q (φ n) :=
    separatorScale_pos x ρ hρ hQ (φ n)
  have hRadius : Tendsto (fun n =>
      separatorScale x ρ C (φ n) / separatorScale x ρ Q (φ n)) atTop (𝓝 0) := by
    apply tendsto_small_scale x ρ hρ hNonempty φ hr
    · intro i hi
      simpa only [normalizedPair, hZero i hi] using (hLimit i (hSubset hi)).1
    · intro i hi j hj
      have ht := (hLimit i (hSubset hi)).2.dist (hLimit j (hSubset hj)).2
      have hDist (n : ℕ) :
          dist (normalizedPair x ρ Q i (φ n)).2 (normalizedPair x ρ Q j (φ n)).2 =
            dist (x i (φ n)) (x j (φ n)) / separatorScale x ρ Q (φ n) :=
        normalized_dist (hr n) _ _ _
      simpa only [hDist, hShared i hi j hj, dist_self] using ht
  have hNe : C ≠ Q := by
    intro he
    subst C
    have hOne : (fun n => separatorScale x ρ Q (φ n) / separatorScale x ρ Q (φ n)) =
        fun _ => (1 : ℝ) := funext fun n => div_self (hr n).ne'
    rw [hOne] at hRadius
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hRadius)
  refine ⟨hNonempty, hSubset,
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSubset, hNe⟩), hRadius, ?_⟩
  intro i hi
  have hAvg := tendsto_average hNonempty (f := fun j n => (normalizedPair x ρ Q j (φ n)).2)
    (fun j hj => by simpa only [hShared j hj i hi] using (hLimit j (hSubset hj)).2)
  have hEq (n : ℕ) : (separatorScale x ρ Q (φ n))⁻¹ •
      (average C (fun j => x j (φ n)) - average Q (fun j => x j (φ n))) =
        average C (fun j => (normalizedPair x ρ Q j (φ n)).2) := by
    rw [← average_sub hNonempty, ← average_smul]
    rfl
  exact hAvg.congr (fun n => (hEq n).symm)

private theorem all_zero_children_branch {Q : Finset I} (hQ : Q.Nonempty)
    (hProper : ∀ C ∈ separatorChildren L Q, C.card < Q.card)
    (hAll : ∀ i ∈ Q, (L Q i).1 = 0) :
    2 ≤ (separatorChildren L Q).card := by
  obtain ⟨i, hi⟩ := hQ
  obtain ⟨C, hC, _⟩ := (separatorChildren_cover L hi).mp (hAll i hi)
  by_contra hMany
  have hCard : (separatorChildren L Q).card ≤ 1 := by omega
  have hSub : Q ⊆ C := by
    intro j hj
    obtain ⟨D, hD, hMem⟩ := (separatorChildren_cover L hj).mp (hAll j hj)
    simpa only [Finset.card_le_one.mp hCard D hD C hC] using hMem
  exact (not_le_of_gt (hProper C hC)) (Finset.card_le_card hSub)

private theorem finite_positive_margin {A : Type*} [Fintype A] (P : A → Prop) (d : A → ℝ)
    (hPositive : ∀ a, P a → 0 < d a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, P a → 2 * ε < d a := by
  classical
  let S := (Finset.univ.filter P).image d
  have hMem (a : A) (ha : P a) : d a ∈ S :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
  by_cases hS : S.Nonempty
  · have hmin : 0 < S.min' hS := by
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
      rw [← he]
      exact hPositive a (Finset.mem_filter.mp ha).2
    refine ⟨S.min' hS / 4, by positivity, ?_⟩
    intro a ha
    have hle := Finset.min'_le S (d a) (hMem a ha)
    linarith
  · exact ⟨1, zero_lt_one, fun a ha => (hS ⟨d a, hMem a ha⟩).elim⟩

private theorem eventual_disjoint_child_balls [Fintype I] (hρ : ∀ i n, 0 < ρ i n)
    (φ : ℕ → ℕ) {Q : Finset I} (hQ : Q.Nonempty)
    (hBary : ∀ C ∈ separatorChildren L Q, ∀ i ∈ C,
      Tendsto (fun n => (separatorScale x ρ Q (φ n))⁻¹ •
        (average C (fun j => x j (φ n)) - average Q (fun j => x j (φ n)))) atTop (𝓝 (L Q i).2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
      ∀ C ∈ separatorChildren L Q, ∀ D ∈ separatorChildren L Q, C ≠ D →
        Disjoint (Metric.ball (average C (fun j => x j (φ n))) (ε * separatorScale x ρ Q (φ n)))
          (Metric.ball (average D (fun j => x j (φ n))) (ε * separatorScale x ρ Q (φ n))) := by
  classical
  let T := ↥(separatorChildren L Q)
  let repr (C : T) : I := (childClass_data L C.property).1.choose
  have hRepr (C : T) : repr C ∈ (C : Finset I) :=
    (childClass_data L C.property).1.choose_spec
  let z (C : T) : Ambient := (L Q (repr C)).2
  obtain ⟨ε, hε, hMargin⟩ := finite_positive_margin
    (fun CD : T × T => (CD.1 : Finset I) ≠ (CD.2 : Finset I))
    (fun CD : T × T => dist (z CD.1) (z CD.2)) (by
      rintro ⟨C, D⟩ hCD
      exact dist_pos.mpr (different_child_locations L C.property D.property hCD
        (hRepr C) (hRepr D)))
  let scaled (C : T) (n : ℕ) : Ambient := (separatorScale x ρ Q (φ n))⁻¹ •
    (average (C : Finset I) (fun j => x j (φ n)) - average Q (fun j => x j (φ n)))
  have hTendsto (C : T) : Tendsto (scaled C) atTop (𝓝 (z C)) :=
    hBary C C.property _ (hRepr C)
  have hEventually : ∀ᶠ n in atTop, ∀ C D : T, (C : Finset I) ≠ (D : Finset I) →
      2 * ε < dist (scaled C n) (scaled D n) := by
    refine Filter.eventually_all.2 fun C => Filter.eventually_all.2 fun D => ?_
    by_cases hCD : (C : Finset I) = (D : Finset I)
    · exact Eventually.of_forall fun _ h => (h hCD).elim
    · exact ((hTendsto C).dist (hTendsto D)).eventually_const_lt
        (hMargin (C,D) hCD) |>.mono (fun _ hn _ => hn)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hEventually] with n hn
  intro C hC D hD hCD
  have hr : 0 < separatorScale x ρ Q (φ n) :=
    separatorScale_pos x ρ hρ hQ (φ n)
  have h := hn ⟨C, hC⟩ ⟨D, hD⟩ hCD
  change 2 * ε < dist ((separatorScale x ρ Q (φ n))⁻¹ •
    (average C (fun j => x j (φ n)) - average Q (fun j => x j (φ n))))
    ((separatorScale x ρ Q (φ n))⁻¹ •
    (average D (fun j => x j (φ n)) - average Q (fun j => x j (φ n)))) at h
  rw [normalized_dist hr] at h
  have hSeparated := (lt_div_iff₀ hr).mp h
  apply Metric.ball_disjoint_ball
  linarith

end Children

section DeckNaturality

variable {I : Type u}
variable (e : I ≃ I)

private theorem mem_equiv_map {Q : Finset I} {i : I} :
    e i ∈ Q.map e.toEmbedding ↔ i ∈ Q := by
  constructor
  · intro h
    obtain ⟨j, hj, hej⟩ := Finset.mem_map.mp h
    exact e.injective hej ▸ hj
  · intro hi
    exact Finset.mem_map.mpr ⟨i, hi, rfl⟩

variable (O : Ambient ≃ₗᵢ[ℝ] Ambient)
variable (x : I → ℕ → Ambient) (ρ : I → ℕ → ℝ)

private theorem separatorScale_map
    (hRadius : ∀ i n, ρ (e i) n = ρ i n)
    (hCenter : ∀ i n, x (e i) n = O (x i n))
    {Q : Finset I} (hQ : Q.Nonempty) (n : ℕ) :
    separatorScale x ρ (Q.map e.toEmbedding) n = separatorScale x ρ Q n := by
  have hMapped : (Q.map e.toEmbedding).Nonempty := hQ.map
  have hA := separatorScale_spec x ρ hQ n
  have hB := separatorScale_spec x ρ hMapped n
  apply le_antisymm
  · rcases hB.2.2 with ⟨a, ha, he⟩ | ⟨a, ha, b, hb, he⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
      change _ = ρ (e i) n at he
      rw [he, hRadius]
      exact hA.1 i hi
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
      change _ = dist (x (e i) n) (x (e j) n) at he
      rw [he, hCenter, hCenter, O.isometry.dist_eq]
      exact hA.2.1 i hi j hj
  · rcases hA.2.2 with ⟨i, hi, he⟩ | ⟨i, hi, j, hj, he⟩
    · rw [he, ← hRadius i n]
      exact hB.1 (e i) ((mem_equiv_map e).2 hi)
    · have hd := hB.2.1 (e i) ((mem_equiv_map e).2 hi) (e j) ((mem_equiv_map e).2 hj)
      rw [hCenter, hCenter, O.isometry.dist_eq] at hd
      rwa [he]

private theorem average_map (hCenter : ∀ i n, x (e i) n = O (x i n))
    (Q : Finset I) (n : ℕ) :
    average (Q.map e.toEmbedding) (fun i => x i n) = O (average Q (fun i => x i n)) := by
  simp only [average, Finset.card_map, Finset.sum_map, Equiv.toEmbedding_apply, hCenter, map_smul]
  rw [map_sum]

private theorem normalizedPair_map
    (hRadius : ∀ i n, ρ (e i) n = ρ i n)
    (hCenter : ∀ i n, x (e i) n = O (x i n))
    {Q : Finset I} (hQ : Q.Nonempty) (i : I) (n : ℕ) :
    normalizedPair x ρ (Q.map e.toEmbedding) (e i) n =
      ((normalizedPair x ρ Q i n).1, O (normalizedPair x ρ Q i n).2) := by
  simp only [normalizedPair, hRadius, hCenter,
    separatorScale_map e O x ρ hRadius hCenter hQ, average_map e O x hCenter, map_smul, map_sub]

private theorem limits_map
    (hRadius : ∀ i n, ρ (e i) n = ρ i n)
    (hCenter : ∀ i n, x (e i) n = O (x i n))
    (φ : ℕ → ℕ) (L : Finset I → I → ℝ × Ambient)
    (hLim : ∀ Q i, i ∈ Q →
      Tendsto (fun n => (normalizedPair x ρ Q i (φ n)).1) atTop (𝓝 (L Q i).1) ∧
      Tendsto (fun n => (normalizedPair x ρ Q i (φ n)).2) atTop (𝓝 (L Q i).2))
    {Q : Finset I} {i : I} (hi : i ∈ Q) :
    (L (Q.map e.toEmbedding) (e i)).1 = (L Q i).1 ∧
      (L (Q.map e.toEmbedding) (e i)).2 = O (L Q i).2 := by
  have hOld := hLim Q i hi
  have hNew := hLim (Q.map e.toEmbedding) (e i) ((mem_equiv_map e).2 hi)
  have hPair := normalizedPair_map e O x ρ hRadius hCenter ⟨i, hi⟩ i
  have hFirst (n : ℕ) :
      (normalizedPair x ρ (Q.map e.toEmbedding) (e i) (φ n)).1 =
        (normalizedPair x ρ Q i (φ n)).1 := by
    have h := congrArg (fun pair : ℝ × Ambient => pair.1) (hPair (φ n))
    exact h
  have hSecond (n : ℕ) :
      (normalizedPair x ρ (Q.map e.toEmbedding) (e i) (φ n)).2 =
        O (normalizedPair x ρ Q i (φ n)).2 := by
    have h := congrArg (fun pair : ℝ × Ambient => pair.2) (hPair (φ n))
    exact h
  have hTargetSecond := (O.continuous.tendsto (L Q i).2).comp hOld.2
  exact ⟨tendsto_nhds_unique (hNew.1.congr hFirst) hOld.1,
    tendsto_nhds_unique (hNew.2.congr hSecond) hTargetSecond⟩

private theorem children_map (L : Finset I → I → ℝ × Ambient)
    {Q C : Finset I}
    (hL : ∀ i ∈ Q, (L (Q.map e.toEmbedding) (e i)).1 = (L Q i).1 ∧
      (L (Q.map e.toEmbedding) (e i)).2 = O (L Q i).2)
    (hC : C ∈ separatorChildren L Q) :
    C.map e.toEmbedding ∈ separatorChildren L (Q.map e.toEmbedding) := by
  obtain ⟨i, hi, hZero, hClass⟩ := (mem_separatorChildren L).mp hC
  refine (mem_separatorChildren L).mpr
    ⟨e i, (mem_equiv_map e).2 hi, (hL i hi).1.trans hZero, ?_⟩
  intro j
  obtain ⟨k, rfl⟩ := e.surjective j
  rw [mem_equiv_map, mem_equiv_map, hClass k]
  by_cases hk : k ∈ Q
  · rw [(hL k hk).1, (hL k hk).2, (hL i hi).2]
    exact and_congr_right fun _ => and_congr_right fun _ => O.injective.eq_iff.symm
  · simp [hk]

end DeckNaturality

private theorem upstairs_card_bound {I J : Type u}
    [Fintype I] [Fintype J] [DecidableEq J] (ν : ℕ) (hν : 0 < ν)
    (physical : I → J) (axis : J → Bool)
    (hFibers : ∀ j : J, ((Finset.univ : Finset I).filter fun i => physical i = j).card =
      (if axis j then 1 else ν)) :
    Nat.card I ≤ ν * Nat.card J := by
  have hCard := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset J)) (f := physical)
    (fun _ _ => Finset.mem_univ _)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  calc
    Fintype.card I = ∑ j : J, ((Finset.univ : Finset I).filter fun i => physical i = j).card := by
      simpa only [Finset.card_univ] using hCard
    _ ≤ ∑ _j : J, ν := by
      apply Finset.sum_le_sum
      intro j _
      rw [hFibers]
      split
      · exact hν
      · exact le_rfl
    _ = ν * Fintype.card J := by simp [Nat.mul_comm]

/-- The same protected upstairs orbits have a common finite separator hierarchy. -/
theorem the_same_protected_upstairs_bubble_orbits_have_their_actual_finite_separators :
(
  ∀ (I J : Type u) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (ν ell : ℕ) [NeZero ν] (E : ℝ)
      (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 4))) (e : J → ℝ) (axis : J → Bool)
      (physical : I → J) (center : I → ℕ → EuclideanSpace ℝ (Fin 4)) (radius : I → ℕ → ℝ)
      (basePoint : EuclideanSpace ℝ (Fin 4))
      (deckIndex : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν → I ≃ I),
    0 < ν → 0 ≤ E →
    (∀ n, μ n Set.univ ≤ ENNReal.ofReal E) →
    (∀ i, (if axis i then 4 * Real.pi ^ 2 / (ν : ℝ) else 4 * Real.pi ^ 2) ≤ e i) →
    (∀ C : Finset J, ∃ (n : ℕ) (K : J → Set (EuclideanSpace ℝ (Fin 4))),
      (∀ i ∈ C, MeasurableSet (K i) ∧ ENNReal.ofReal (e i / 2) ≤ μ n (K i)) ∧
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (K i) (K j))) →
    (∀ i : J, ((Finset.univ : Finset I).filter fun j => physical j = i).card =
      (if axis i then 1 else ν)) →
    (∀ i n, 0 < radius i n) →
    (∀ i, Tendsto (center i) atTop (𝓝 basePoint) ∧ Tendsto (radius i) atTop (𝓝 0)) →
    (∀ i j : I, i ≠ j → Tendsto (fun n =>
      radius i n / radius j n + radius j n / radius i n +
        dist (center i n) (center j n) / radius i n) atTop atTop) →
    (∀ i, deckIndex 1 i = i) →
    (∀ γ δ i, deckIndex (γ * δ) i = deckIndex γ (deckIndex δ i)) →
    (∀ γ i n, physical (deckIndex γ i) = physical i ∧ radius (deckIndex γ i) n = radius i n ∧
      center (deckIndex γ i) n =
        ASDAdjoint.deckCoordinates ν (Int.ofNat (Multiplicative.toAdd γ).val) (center i n)) →
    (Nat.card J : ℝ) ≤ 2 * E / (4 * Real.pi ^ 2 / (ν : ℝ)) ∧
    Nat.card I ≤ ν * Nat.card J ∧
    (∀ C : Finset J, ∃ (n : ℕ) (K : J → Set (EuclideanSpace ℝ (Fin 4))),
      (∀ i ∈ C, MeasurableSet (K i) ∧ ENNReal.ofReal (e i / 2) ≤ μ n (K i)) ∧
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (K i) (K j)) ∧ (∑ i ∈ C, e i / 2) ≤ E) ∧
    ∃ (O : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν →
          EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
      (subseq : ℕ → ℕ) (r : Finset I → ℕ → ℝ)
      (b : Finset I → ℕ → EuclideanSpace ℝ (Fin 4))
      (limRadius : Finset I → I → ℝ) (y : Finset I → I → EuclideanSpace ℝ (Fin 4))
      (children : Finset I → Finset (Finset I)),
      let normalizedRadius := fun Q i n => radius i (subseq n) / r Q (subseq n)
      let normalizedCenter := fun Q i n => (r Q (subseq n))⁻¹ • (center i (subseq n) - b Q (subseq n))
      let deckQ := fun γ (Q : Finset I) => Q.map (deckIndex γ).toEmbedding
      StrictMono subseq ∧
      (∀ (z : ℤ) x, O (Multiplicative.ofAdd (z : ZMod ν)) x = ASDAdjoint.deckCoordinates ν z x) ∧
      (∀ x, O 1 x = x) ∧ (∀ γ δ x, O (γ * δ) x = O γ (O δ x)) ∧
      KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell 1 = 1 ∧
      (∀ γ δ, KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell (γ * δ) =
        KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell γ * KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell δ) ∧
      (∀ (Q : Finset I), Q.Nonempty →
        (∀ n, 0 < r Q n ∧
          (∀ i ∈ Q, radius i n ≤ r Q n) ∧
          (∀ i ∈ Q, ∀ j ∈ Q, dist (center i n) (center j n) ≤ r Q n) ∧
          ((∃ i ∈ Q, r Q n = radius i n) ∨
            ∃ i ∈ Q, ∃ j ∈ Q, r Q n = dist (center i n) (center j n)) ∧
          b Q n = (Q.card : ℝ)⁻¹ • ∑ i ∈ Q, center i n) ∧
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
        (∀ C, C ∈ children Q → deckQ γ C ∈ children (deckQ γ Q)))
) := by
  intro I J _ _ _ _ ν ell _ E μ energy axis physical x ρ base deckIndex
    hν hE hMass hFloor hProtected hFibers hρ hBase hSeparated
    _hDeckOne _hDeckMul hDeck
  classical
  obtain ⟨_hFinite, hCard, hProtectedSum⟩ :=
    OriginalASDRoundBubblesBoundTheirActualProtectedExtraction.the_same_protected_bubble_regions_bound_actual_extraction
      J Ambient μ ν E hν hE hMass energy axis hFloor hProtected
  have hUp := upstairs_card_bound ν hν physical axis hFibers
  obtain ⟨O, hOriginal, _hInjective, _hRoot, hOne, hMul, _hLiftRead, hLiftOne, hLiftMul, _⟩ :=
    OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions
      ν ell
  obtain ⟨φ, L, hφ, hLimits⟩ := common_subsequence x ρ hρ
  have hConvergence (Q : Finset I) (i : I) (hi : i ∈ Q) :
      Tendsto (fun n => (normalizedPair x ρ Q i (φ n)).1) atTop (𝓝 (L Q i).1) ∧
      Tendsto (fun n => (normalizedPair x ρ Q i (φ n)).2) atTop (𝓝 (L Q i).2) :=
    ⟨(hLimits Q i hi).1, (hLimits Q i hi).2.1⟩
  refine ⟨hCard, hUp, hProtectedSum, O, φ, separatorScale x ρ,
    (fun Q n => average Q (fun i => x i n)), (fun Q i => (L Q i).1), (fun Q i => (L Q i).2),
    separatorChildren L, hφ, hOriginal, hOne, hMul, hLiftOne, hLiftMul, ?_, ?_⟩
  · intro Q hQ
    have hChild (C : Finset I) (hC : C ∈ separatorChildren L Q) :=
      child_geometry L x ρ hρ φ hQ (hConvergence Q) hC
    refine ⟨?_, separatorScale_zero x ρ hρ hQ (fun i => (hBase i).1) (fun i => (hBase i).2),
      tendsto_average hQ (fun i _ => (hBase i).1), ?_,
      (fun i hi j hj hPi hPj =>
        at_most_one_positive_scale L x ρ hρ hSeparated hφ (hConvergence Q) hi hj hPi hPj), ?_,
      hChild, ?_, ?_, all_zero_children_branch L hQ (fun C hC => (hChild C hC).2.2.1),
      eventual_disjoint_child_balls L x ρ hρ φ hQ (fun C hC => (hChild C hC).2.2.2.2)⟩
    · intro n
      obtain ⟨hRadiusBound, hDistBound, hAttains⟩ := separatorScale_spec x ρ hQ n
      exact ⟨separatorScale_pos x ρ hρ hQ n, hRadiusBound, hDistBound, hAttains, rfl⟩
    · intro i hi
      exact ⟨fun n => normalizedPair_bounds x ρ hρ hi (φ n), hLimits Q i hi⟩
    · intro C
      exact mem_separatorChildren L
    · intro C hC D hD hCD
      exact separatorChildren_disjoint L hC hD hCD
    · intro i hi
      exact separatorChildren_cover L hi
  · intro γ Q hQ
    have hRepr :
        Multiplicative.ofAdd ((Int.ofNat (Multiplicative.toAdd γ).val : ℤ) : ZMod ν) = γ := by
      have hc : (↑(Int.ofNat (Multiplicative.toAdd γ).val) : ZMod ν) =
          Multiplicative.toAdd γ :=
        (Int.cast_natCast _).trans (ZMod.natCast_zmod_val (Multiplicative.toAdd γ))
      exact congrArg Multiplicative.ofAdd hc
    have hCenter (i : I) (n : ℕ) : x (deckIndex γ i) n = O γ (x i n) := by
      rw [(hDeck γ i n).2.2, ← hOriginal (Int.ofNat (Multiplicative.toAdd γ).val) (x i n), hRepr]
    have hRadius (i : I) (n : ℕ) : ρ (deckIndex γ i) n = ρ i n := (hDeck γ i n).2.1
    have hL (i : I) (hi : i ∈ Q) :
        (L (Q.map (deckIndex γ).toEmbedding) (deckIndex γ i)).1 = (L Q i).1 ∧
        (L (Q.map (deckIndex γ).toEmbedding) (deckIndex γ i)).2 = O γ (L Q i).2 :=
      limits_map (deckIndex γ) (O γ) x ρ hRadius hCenter φ L hConvergence hi
    exact ⟨fun n => ⟨separatorScale_map (deckIndex γ) (O γ) x ρ hRadius hCenter hQ n,
      average_map (deckIndex γ) (O γ) x hCenter Q n⟩,
      hL, fun C hC => children_map (deckIndex γ) (O γ) L hL hC⟩

end KnotHolonomy.ProofExecution20261113.OriginalProtectedBubbleOrbitsHaveTheirActualFiniteSeparators
