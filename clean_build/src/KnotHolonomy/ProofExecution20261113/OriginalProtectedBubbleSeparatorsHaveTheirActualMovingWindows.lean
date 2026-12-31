import KnotHolonomy.ProofExecution20261113.OriginalProtectedBubbleOrbitsHaveTheirActualFiniteSeparators

noncomputable section
open Set Filter MeasureTheory Finset KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalProtectedBubbleSeparatorsHaveTheirActualMovingWindows

universe u

private theorem d190_squeeze_nonnegative {f g : ℕ → ℝ}
    (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n ≤ g n)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro l hl
    exact Eventually.of_forall fun n => lt_of_lt_of_le hl (h0 n)
  · intro z hz
    exact (hg.eventually_lt_const hz).mono fun n hn => (h1 n).trans_lt hn

private theorem d190_common_slow_cutoffs
    {A B : Type*} [Fintype A] [Fintype B]
    (P : A → Prop) (Q : B → Prop) (ρ : A → ℕ → ℝ) (δ : B → ℕ → ℝ)
    (hρ0 : ∀ k, P k → ∀ n, 0 ≤ ρ k n)
    (hδ0 : ∀ k, Q k → ∀ n, 0 ≤ δ k n)
    (hρ : ∀ k, P k → Tendsto (ρ k) atTop (𝓝 0))
    (hδ : ∀ k, Q k → Tendsto (δ k) atTop (𝓝 0)) :
    ∃ ε R : ℕ → ℝ,
      (∀ n, 0 < ε n ∧ 0 < R n) ∧
      Tendsto ε atTop (𝓝 0) ∧ Tendsto R atTop atTop ∧
      (∀ k, P k → Tendsto (fun n => R n * ρ k n / ε n) atTop (𝓝 0)) ∧
      (∀ k, Q k → Tendsto (fun n => δ k n / ε n) atTop (𝓝 0)) := by
  classical
  let F := (Finset.univ : Finset A).filter P
  let G := (Finset.univ : Finset B).filter Q
  let a : ℕ → ℝ := fun n =>
    (∑ k ∈ F, ρ k n) + (∑ k ∈ G, δ k n) + 1 / ((n : ℝ) + 1)
  have hF (n : ℕ) : 0 ≤ ∑ k ∈ F, ρ k n :=
    Finset.sum_nonneg fun k hk => hρ0 k (Finset.mem_filter.mp hk).2 n
  have hG (n : ℕ) : 0 ≤ ∑ k ∈ G, δ k n :=
    Finset.sum_nonneg fun k hk => hδ0 k (Finset.mem_filter.mp hk).2 n
  have ha (n : ℕ) : 0 < a n :=
    add_pos_of_nonneg_of_pos (add_nonneg (hF n) (hG n)) (by positivity)
  have hFa : Tendsto (fun n => ∑ k ∈ F, ρ k n) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum F fun k hk => hρ k (Finset.mem_filter.mp hk).2)
  have hGa : Tendsto (fun n => ∑ k ∈ G, δ k n) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum G fun k hk => hδ k (Finset.mem_filter.mp hk).2)
  have hone : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have haLim : Tendsto a atTop (𝓝 0) := by
    simpa only [a, add_zero] using (hFa.add hGa).add hone
  let ε : ℕ → ℝ := fun n => Real.sqrt (Real.sqrt (a n))
  let R : ℕ → ℝ := fun n => (ε n)⁻¹
  have hε0 (n : ℕ) : 0 < ε n :=
    Real.sqrt_pos.2 (Real.sqrt_pos.2 (ha n))
  have hεLim : Tendsto ε atTop (𝓝 0) := by
    have hs : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using Real.continuous_sqrt.tendsto (0 : ℝ)
    exact hs.comp (hs.comp haLim)
  have hRLim : Tendsto R atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro M
    let q := max M 1
    have hq : 0 < q := zero_lt_one.trans_le (le_max_right M 1)
    filter_upwards [hεLim.eventually_lt_const (inv_pos.mpr hq)] with n hn
    have hsmall : ε n * q < 1 :=
      (lt_div_iff₀ hq).1 (by simpa only [one_div] using hn)
    change M ≤ (ε n)⁻¹
    calc
      M ≤ q := le_max_left M 1
      _ ≤ (ε n)⁻¹ := by
        rw [← one_div]
        exact (le_div_iff₀ (hε0 n)).2 (by simpa only [mul_comm] using hsmall.le)
  have hquartic (n : ℕ) : ε n ^ 4 = a n := by
    have hs : ε n ^ 2 = Real.sqrt (a n) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    calc
      ε n ^ 4 = (ε n ^ 2) ^ 2 := by ring
      _ = a n := by rw [hs, Real.sq_sqrt (ha n).le]
  have hρa (k : A) (hk : P k) (n : ℕ) : ρ k n ≤ a n := by
    have hmem : k ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    calc
      ρ k n ≤ ∑ j ∈ F, ρ j n :=
        Finset.single_le_sum (fun j hj => hρ0 j (Finset.mem_filter.mp hj).2 n) hmem
      _ ≤ a n := by
        have hp : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
        change (∑ j ∈ F, ρ j n) ≤ (∑ j ∈ F, ρ j n) + (∑ j ∈ G, δ j n) + _
        linarith [hG n]
  have hδa (k : B) (hk : Q k) (n : ℕ) : δ k n ≤ a n := by
    have hmem : k ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    calc
      δ k n ≤ ∑ j ∈ G, δ j n :=
        Finset.single_le_sum (fun j hj => hδ0 j (Finset.mem_filter.mp hj).2 n) hmem
      _ ≤ a n := by
        have hp : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
        change (∑ j ∈ G, δ j n) ≤ (∑ j ∈ F, ρ j n) + (∑ j ∈ G, δ j n) + _
        linarith [hF n]
  refine ⟨ε, R, fun n => ⟨hε0 n, inv_pos.mpr (hε0 n)⟩, hεLim, hRLim, ?_, ?_⟩
  · intro k hk
    have hP : Tendsto (fun n => ε n ^ 2) atTop (𝓝 (0 : ℝ)) := by
      simpa using hεLim.pow 2
    apply d190_squeeze_nonnegative (g := fun n => ε n ^ 2) _ _ hP
    · intro n
      exact div_nonneg (mul_nonneg (inv_nonneg.mpr (hε0 n).le) (hρ0 k hk n)) (hε0 n).le
    · intro n
      have hrw : R n * ρ k n / ε n = ρ k n / (ε n)^2 := by
        change (ε n)⁻¹ * ρ k n / ε n = ρ k n / (ε n)^2
        field_simp [(hε0 n).ne']
      rw [hrw]
      refine (div_le_iff₀ (pow_pos (hε0 n) 2)).2 ?_
      calc
        ρ k n ≤ a n := hρa k hk n
        _ = ε n ^ 2 * ε n ^ 2 := by rw [← hquartic n]; ring
  · intro k hk
    have hP : Tendsto (fun n => ε n ^ 3) atTop (𝓝 (0 : ℝ)) := by
      simpa using hεLim.pow 3
    apply d190_squeeze_nonnegative (g := fun n => ε n ^ 3) _ _ hP
    · exact fun n => div_nonneg (hδ0 k hk n) (hε0 n).le
    · intro n
      refine (div_le_iff₀ (hε0 n)).2 ?_
      calc
        δ k n ≤ a n := hδa k hk n
        _ = ε n ^ 3 * ε n := by rw [← hquartic n]; ring


private abbrev MovingWindowAmbient := EuclideanSpace ℝ (Fin 4)

private theorem d190_affine_point_dist {s : ℝ} (hs : 0 < s)
    (b z y : MovingWindowAmbient) :
    dist (b + s • y) z = s * dist (s⁻¹ • (z - b)) y := by
  have hz : s • (s⁻¹ • (z - b)) = z - b := by
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have he : b + s • y - z = s • (y - s⁻¹ • (z - b)) := by
    rw [smul_sub, hz]
    abel
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
    dist_comm (s⁻¹ • (z - b)) y, dist_eq_norm]

private theorem d190_eventual_valid_scale {inner outer : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hi : ∀ n, 0 < inner n) (ho : ∀ n, 0 < outer n)
    (hLim : Tendsto (fun n => inner n / outer n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ s, 0 < s ∧ inner n ≤ s / c ∧ s * c ≤ outer n := by
  have hcc : 0 < c * c := mul_pos hc hc
  filter_upwards [hLim.eventually_lt_const (inv_pos.mpr hcc)] with n hn
  have h : inner n < (c * c)⁻¹ * outer n := (div_lt_iff₀ (ho n)).1 hn
  refine ⟨inner n * c, mul_pos (hi n) hc, ?_, ?_⟩
  · exact le_of_eq ((mul_div_cancel_right₀ (inner n) hc.ne').symm)
  · apply le_of_lt
    calc
      inner n * c * c = inner n * (c * c) := by ring
      _ < ((c * c)⁻¹ * outer n) * (c * c) := mul_lt_mul_of_pos_right h hcc
      _ = outer n := by
        rw [mul_right_comm, inv_mul_cancel₀ hcc.ne', one_mul]

private theorem d190_eventual_original_point_mem_ball
    {parentScale ε : ℕ → ℝ} {parentCenter movingCenter : ℕ → MovingWindowAmbient}
    {v : MovingWindowAmbient}
    (hp : ∀ n, 0 < parentScale n) (he : ∀ n, 0 < ε n)
    (h : Tendsto (fun n =>
      dist ((parentScale n)⁻¹ • (movingCenter n - parentCenter n)) v / ε n)
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop, parentCenter n + parentScale n • v ∈
      Metric.ball (movingCenter n) (ε n * parentScale n) := by
  filter_upwards [h.eventually_lt_const (show (0 : ℝ) < 1 from zero_lt_one)] with n hn
  have hδ : dist ((parentScale n)⁻¹ • (movingCenter n - parentCenter n)) v < ε n := by
    simpa only [one_mul] using (div_lt_iff₀ (he n)).1 hn
  rw [Metric.mem_ball, d190_affine_point_dist (hp n)]
  simpa only [mul_comm] using mul_lt_mul_of_pos_left hδ (hp n)

private theorem d190_eventual_original_siblings_disjoint
    {I : Type*} [DecidableEq I] {children : Finset I → Finset (Finset I)}
    {r : Finset I → ℕ → ℝ} {b : Finset I → ℕ → MovingWindowAmbient}
    {φ : ℕ → ℕ} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hPositive : ∀ Q : Finset I, Q.Nonempty → ∀ n, 0 < r Q n)
    (hParents : ∀ Q : Finset I, Q.Nonempty → ∃ d : ℝ, 0 < d ∧
      ∀ᶠ n in atTop, ∀ C ∈ children Q, ∀ D ∈ children Q, C ≠ D →
        Disjoint (Metric.ball (b C (φ n)) (d * r Q (φ n)))
          (Metric.ball (b D (φ n)) (d * r Q (φ n)))) :
    ∀ Q : Finset I, Q.Nonempty →
      ∀ᶠ n in atTop, ∀ C ∈ children Q, ∀ D ∈ children Q, C ≠ D →
        Disjoint (Metric.ball (b C (φ n)) (ε n * r Q (φ n)))
          (Metric.ball (b D (φ n)) (ε n * r Q (φ n))) := by
  intro Q hQ
  obtain ⟨d, hd, hFixed⟩ := hParents Q hQ
  filter_upwards [hε.eventually_lt_const hd, hFixed] with n hn hSep
  intro C hC D hD hCD
  have hRad : ε n * r Q (φ n) ≤ d * r Q (φ n) :=
    mul_le_mul_of_nonneg_right hn.le (hPositive Q hQ (φ n)).le
  exact (hSep C hC D hD hCD).mono (Metric.ball_subset_ball hRad) (Metric.ball_subset_ball hRad)


private theorem d190_same_original_annulus
    (m : Measure MovingWindowAmbient) (x : MovingWindowAmbient) (s c inner outer : ℝ)
    (hs : 0 < s) (hInner : inner ≤ s / c) (hOuter : s * c ≤ outer) :
    let B := Metric.ball x (s * c) \ Metric.ball x (s / c)
    let N := fun z : MovingWindowAmbient => s⁻¹ • (z - x)
    let D := Metric.ball (0 : MovingWindowAmbient) c \ Metric.ball 0 c⁻¹
    MeasurableSet B ∧ B ⊆ Metric.ball x outer \ Metric.ball x inner ∧
      N ⁻¹' D = B ∧ (Measure.map N m) D = m B := by
  let B := Metric.ball x (s * c) \ Metric.ball x (s / c)
  let N := fun z : MovingWindowAmbient => s⁻¹ • (z - x)
  let D := Metric.ball (0 : MovingWindowAmbient) c \ Metric.ball 0 c⁻¹
  change MeasurableSet B ∧ B ⊆ Metric.ball x outer \ Metric.ball x inner ∧
    N ⁻¹' D = B ∧ (Measure.map N m) D = m B
  have hD : MeasurableSet D := MeasurableSet.diff Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet
  have hSub : Continuous (fun z : MovingWindowAmbient => z - x) :=
    continuous_id.sub continuous_const
  have hScalar : Continuous (fun _ : MovingWindowAmbient => (s⁻¹ : ℝ)) := continuous_const
  have hN : Measurable N := (hScalar.smul hSub).measurable
  have hdist (z : MovingWindowAmbient) : dist (N z) 0 = dist z x / s := by
    change dist (s⁻¹ • (z - x)) 0 = dist z x / s
    rw [dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
      div_eq_inv_mul, dist_eq_norm]
  have hpre : N ⁻¹' D = B := by
    ext z
    change (dist (N z) 0 < c ∧ ¬ dist (N z) 0 < c⁻¹) ↔
      (dist z x < s * c ∧ ¬ dist z x < s / c)
    have houter : dist (N z) 0 < c ↔ dist z x < s * c := by
      rw [hdist, div_lt_iff₀ hs, mul_comm c s]
    have hinner : dist (N z) 0 < c⁻¹ ↔ dist z x < s / c := by
      rw [hdist, div_lt_iff₀ hs, div_eq_mul_inv, mul_comm c⁻¹ s]
    rw [houter, hinner]
  refine ⟨MeasurableSet.diff Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet, ?_, hpre, ?_⟩
  · rintro z ⟨hz, hzi⟩
    exact ⟨Metric.ball_subset_ball hOuter hz, fun hi => hzi (Metric.ball_subset_ball hInner hi)⟩
  · rw [Measure.map_apply hN hD, hpre]


private theorem d190_window_sup_bound {V : ℝ → Prop} {f : ℝ → ℝ} {E : ℝ}
    (hE : 0 ≤ E) (hf : ∀ s, V s → f s ≤ E) :
    0 ≤ sSup ({0} ∪ f '' {s | V s}) ∧ sSup ({0} ∪ f '' {s | V s}) ≤ E := by
  have hmem : (0 : ℝ) ∈ ({0} ∪ f '' {s | V s}) := Or.inl rfl
  have hupper : ∀ z ∈ ({0} ∪ f '' {s | V s}), z ≤ E := by
    rintro z (hz | ⟨s, hs, rfl⟩)
    · simpa only [Set.mem_singleton_iff.mp hz] using hE
    · exact hf s hs
  exact ⟨le_csSup ⟨E, hupper⟩ hmem, csSup_le ⟨0, hmem⟩ hupper⟩

private theorem d190_window_sup_select {V : ℕ → ℝ → Prop} {f : ℕ → ℝ → ℝ}
    {E : ℝ} (hE : 0 ≤ E) (hf : ∀ n s, V n s → f n s ≤ E)
    (hn : ¬ Tendsto (fun n => sSup ({0} ∪ f n '' {s | V n s})) atTop (𝓝 0)) :
    ∃ (η : ℝ) (κ : ℕ → ℕ) (s : ℕ → ℝ), 0 < η ∧ StrictMono κ ∧
      ∀ n, V (κ n) (s n) ∧ η ≤ f (κ n) (s n) := by
  classical
  let G : ℕ → ℝ := fun n => sSup ({0} ∪ f n '' {s | V n s})
  have hn0 : ∀ n, 0 ≤ G n := fun n => (d190_window_sup_bound hE (hf n)).1
  have hpos : ∃ η : ℝ, 0 < η ∧ ∃ᶠ n in atTop, η ≤ G n := by
    by_contra hc
    apply hn
    apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall fun n => lt_of_lt_of_le ha (hn0 n)
    · intro a ha
      have ha' : ¬ (∃ᶠ n in atTop, a ≤ G n) := fun hf' => hc ⟨a, ha, hf'⟩
      simpa only [Filter.Frequently, not_not, not_le] using ha'
  obtain ⟨η₀, hη₀, hfrequent⟩ := hpos
  obtain ⟨κ, hκ, hlarge⟩ := extraction_of_frequently_atTop hfrequent
  have hchoice : ∀ n, ∃ s, V (κ n) s ∧ η₀ / 2 ≤ f (κ n) s := by
    intro n
    let A : Set ℝ := {0} ∪ f (κ n) '' {s | V (κ n) s}
    have hmem : (0 : ℝ) ∈ A := Or.inl rfl
    have hbd : BddAbove A := by
      refine ⟨E, ?_⟩
      rintro z (hz | ⟨s, hs, rfl⟩)
      · simpa only [Set.mem_singleton_iff.mp hz] using hE
      · exact hf (κ n) s hs
    have hlt : η₀ / 2 < sSup A :=
      lt_of_lt_of_le (by linarith only [hη₀]) (hlarge n)
    obtain ⟨z, hz, hz'⟩ := (lt_csSup_iff hbd ⟨0, hmem⟩).1 hlt
    rcases hz with hz | ⟨s, hs, rfl⟩
    · have hzero : z = 0 := Set.mem_singleton_iff.mp hz
      linarith only [hz', hzero, hη₀]
    · exact ⟨s, hs, hz'.le⟩
  choose s hs using hchoice
  exact ⟨η₀ / 2, κ, s, by positivity, hκ, hs⟩

private theorem d190_window_scale_limits {R ε r p : ℕ → ℝ} {κ : ℕ → ℕ} {s : ℕ → ℝ}
    {c : ℝ} (hc : 1 ≤ c) (hκ : StrictMono κ)
    (hR : Tendsto R atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hr : ∀ n, 0 < r n) (hp : ∀ n, 0 < p n)
    (hs : ∀ n, 0 < s n ∧ R (κ n) * r (κ n) ≤ s n / c ∧
      s n * c ≤ ε (κ n) * p (κ n)) :
    Tendsto (fun n => s n / r (κ n)) atTop atTop ∧
    Tendsto (fun n => s n / p (κ n)) atTop (𝓝 0) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hleft (n : ℕ) : R (κ n) ≤ s n / r (κ n) := by
    apply (le_div_iff₀ (hr (κ n))).2
    exact (hs n).2.1.trans ((div_le_iff₀ hc0).2 (le_mul_of_one_le_right (hs n).1.le hc))
  have hright (n : ℕ) : s n / p (κ n) ≤ ε (κ n) := by
    apply (div_le_iff₀ (hp (κ n))).2
    exact (le_mul_of_one_le_right (hs n).1.le hc).trans (hs n).2.2
  constructor
  · exact tendsto_atTop.2 fun b =>
      ((tendsto_atTop.1 (hR.comp hκ.tendsto_atTop)) b).mono fun n hn => hn.trans (hleft n)
  · exact d190_squeeze_nonnegative
      (fun n => div_nonneg (hs n).1.le (hp (κ n)).le)
      hright (hε.comp hκ.tendsto_atTop)


theorem the_same_protected_bubble_separators_have_their_actual_moving_windows :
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
        let energy := fun (C : Finset I) (n : ℕ) (s : ℝ) => ((μ (subseq n)) (band C n s)).toReal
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
            (Measure.map (normalizeAt C n s) (μ (subseq n))) standardBand =
              (μ (subseq n)) (band C n s)) ∧
          (∀ n, 0 ≤ windowSup P C n ∧ windowSup P C n ≤ E) ∧
          (¬ Tendsto (windowSup P C) atTop (𝓝 0) →
            ∃ (η : ℝ) (κ : ℕ → ℕ) (s : ℕ → ℝ), 0 < η ∧ StrictMono κ ∧
              StrictMono (subseq ∘ κ) ∧
              (∀ n, valid P C (κ n) (s n) ∧
                ENNReal.ofReal η ≤
                  (Measure.map (normalizeAt C (κ n) (s n)) (μ (subseq (κ n)))) standardBand) ∧
              Tendsto (fun n => s n / r C (subseq (κ n))) atTop atTop ∧
              Tendsto (fun n => s n / parentScale P (κ n)) atTop (𝓝 0))) ∧
        (∀ Q, Q.Nonempty → ∀ᶠ n in atTop, ∀ C ∈ children Q, ∀ D ∈ children Q, C ≠ D →
          Disjoint (Metric.ball (movingCenter C n) (outer (some Q) n))
            (Metric.ball (movingCenter D n) (outer (some Q) n))) ∧
        (∀ γ P C, edge P C → ∀ n s, valid P C n s →
          edge (P.map (deckQ γ)) (deckQ γ C) ∧
          valid (P.map (deckQ γ)) (deckQ γ C) n s ∧
          (O γ) '' band C n s = band (deckQ γ C) n s ∧
          ∀ z, normalizeAt (deckQ γ C) n s (O γ z) = O γ (normalizeAt C n s z))
) := by
  intro I J _ _ _ _ ν ell _ E μ e axis physical center radius basePoint deckIndex
    hν hE hMass hFloor hProtected hFibers hRadius hBase hSeparated hDeckOne hDeckMul hDeck
  classical
  obtain ⟨hCard, hUp, hProtectedSum, O, subseq, r, b, limRadius, y, children,
      hSubseq, hOriginal, hOne, hMul, hLiftOne, hLiftMul, hParents, hDeckParents⟩ :=
    OriginalProtectedBubbleOrbitsHaveTheirActualFiniteSeparators.the_same_protected_upstairs_bubble_orbits_have_their_actual_finite_separators
      I J ν ell E μ e axis physical center radius basePoint deckIndex
      hν hE hMass hFloor hProtected hFibers hRadius hBase hSeparated hDeckOne hDeckMul hDeck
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
    | none => (0 : MovingWindowAmbient)
    | some Q => y Q i
  let movingCenter := fun (C : Finset I) (n : ℕ) => b C (subseq n)
  let childScale := fun (C : Finset I) (n : ℕ) => r C (subseq n)
  let deckQ := fun γ (Q : Finset I) => Q.map (deckIndex γ).toEmbedding
  have hChild (Q : Finset I) (hQ : Q.Nonempty) (C : Finset I) (hC : C ∈ children Q) :
      C.Nonempty ∧ Tendsto (fun n => childScale C n / childScale Q n) atTop (𝓝 0) ∧
      ∀ i ∈ C, Tendsto (fun n => (childScale Q n)⁻¹ • (movingCenter C n - movingCenter Q n))
        atTop (𝓝 (y Q i)) := by
    obtain ⟨_, _, _, _, _, _, hg, _, _, _, _⟩ := hParents Q hQ
    have hh := hg C hC
    exact ⟨hh.1, hh.2.2.2.1, hh.2.2.2.2⟩
  have hCNon (P : Option (Finset I)) (C : Finset I) (hPC : edge P C) : C.Nonempty := by
    cases P with
    | none => exact hPC.2
    | some Q => exact (hChild Q hPC.1 C hPC.2).1
  have hrPos (C : Finset I) (hC : C.Nonempty) (n : ℕ) : 0 < r C n :=
    ((hParents C hC).1 n).1
  have hpPos (P : Option (Finset I)) (C : Finset I) (hPC : edge P C) (n : ℕ) :
      0 < parentScale P n := by
    cases P with
    | none => exact zero_lt_one
    | some Q => exact hrPos Q hPC.1 (subseq n)
  have hChildPos (P : Option (Finset I)) (C : Finset I) (hPC : edge P C) (n : ℕ) :
      0 < childScale C n := hrPos C (hCNon P C hPC) (subseq n)
  have hRatio (P : Option (Finset I)) (C : Finset I) (hPC : edge P C) :
      Tendsto (fun n => childScale C n / parentScale P n) atTop (𝓝 0) := by
    cases P with
    | none =>
      have h := ((hParents C hPC.2).2.1).comp hSubseq.tendsto_atTop
      simpa only [parentScale, childScale, Function.comp_def, div_one] using h
    | some Q => exact (hChild Q hPC.1 C hPC.2).2.1
  have hError (P : Option (Finset I)) (C : Finset I) (hPC : edge P C)
      (i : I) (hi : i ∈ C) :
      Tendsto (fun n => dist ((parentScale P n)⁻¹ • (movingCenter C n - parentCenter P n))
        (parentLimit P i)) atTop (𝓝 0) := by
    cases P with
    | none =>
      have hb := ((hParents C hPC.2).2.2.1).comp hSubseq.tendsto_atTop
      have h := hb.dist (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => basePoint) atTop (𝓝 basePoint))
      simpa only [parentScale, parentCenter, parentLimit, movingCenter, Function.comp_apply,
        inv_one, one_smul, dist_eq_norm, sub_zero, sub_self, norm_zero] using h
    | some Q =>
      have h := ((hChild Q hPC.1 C hPC.2).2.2 i hi).dist (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => y Q i) atTop (𝓝 (y Q i)))
      simpa only [parentScale, childScale, movingCenter, parentCenter, parentLimit, dist_self] using h
  let A := Option (Finset I) × Finset I
  let B := A × I
  let activeRatio : A → Prop := fun k => edge k.1 k.2
  let activeError : B → Prop := fun k => edge k.1.1 k.1.2 ∧ k.2 ∈ k.1.2
  let ratio : A → ℕ → ℝ := fun k n => childScale k.2 n / parentScale k.1 n
  let centerError : B → ℕ → ℝ := fun k n =>
    dist ((parentScale k.1.1 n)⁻¹ • (movingCenter k.1.2 n - parentCenter k.1.1 n))
      (parentLimit k.1.1 k.2)
  obtain ⟨ε, R, hCutPos, hε, hR, hSlowRatio, hSlowError⟩ :=
    d190_common_slow_cutoffs activeRatio activeError ratio centerError
      (fun k hk n => div_nonneg (hChildPos k.1 k.2 hk n).le (hpPos k.1 k.2 hk n).le)
      (fun _ _ _ => dist_nonneg) (fun k hk => hRatio k.1 k.2 hk)
      (fun k hk => hError k.1.1 k.1.2 hk.1 k.2 hk.2)
  let inner := fun C n => R n * childScale C n
  let outer := fun P n => ε n * parentScale P n
  let c := Real.exp 1
  let valid := fun P C n s => 0 < s ∧ inner C n ≤ s / c ∧ s * c ≤ outer P n
  let band := fun C n s => Metric.ball (movingCenter C n) (s * c) \
    Metric.ball (movingCenter C n) (s / c)
  let normalizeAt := fun C n (s : ℝ) (z : MovingWindowAmbient) => s⁻¹ • (z - movingCenter C n)
  let standardBand : Set MovingWindowAmbient := Metric.ball 0 c \ Metric.ball 0 c⁻¹
  let energy := fun C n s => ((μ (subseq n)) (band C n s)).toReal
  let windowSup := fun P C n => sSup ({0} ∪ (energy C n) '' {s | valid P C n s})
  have hc : 0 < c := Real.exp_pos _
  have hCollar (P : Option (Finset I)) (C : Finset I) (hPC : edge P C) :
      (∀ i ∈ C, Tendsto (fun n => dist ((parentScale P n)⁻¹ • (movingCenter C n - parentCenter P n))
        (parentLimit P i) / ε n) atTop (𝓝 0)) ∧
      Tendsto (fun n => inner C n / outer P n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, ∃ s, valid P C n s) ∧
      (∀ i ∈ C, ∀ᶠ n in atTop, parentCenter P n + parentScale P n • parentLimit P i ∈
        Metric.ball (movingCenter C n) (outer P n)) := by
    have hSmall (i : I) (hi : i ∈ C) :
        Tendsto (fun n => dist ((parentScale P n)⁻¹ • (movingCenter C n - parentCenter P n))
          (parentLimit P i) / ε n) atTop (𝓝 0) :=
      hSlowError ((P, C), i) ⟨hPC, hi⟩
    have hRad : Tendsto (fun n => inner C n / outer P n) atTop (𝓝 0) := by
      have hOld := hSlowRatio (P, C) hPC
      refine hOld.congr ?_
      intro n
      change R n * (childScale C n / parentScale P n) / ε n =
        (R n * childScale C n) / (ε n * parentScale P n)
      field_simp [(hCutPos n).1.ne', (hpPos P C hPC n).ne'] <;> ring
    refine ⟨hSmall, hRad, d190_eventual_valid_scale hc
      (fun n => mul_pos (hCutPos n).2 (hChildPos P C hPC n))
      (fun n => mul_pos (hCutPos n).1 (hpPos P C hPC n)) hRad, ?_⟩
    intro i hi
    exact d190_eventual_original_point_mem_ball (hpPos P C hPC)
      (fun n => (hCutPos n).1) (hSmall i hi)
  have hSiblings : ∀ Q : Finset I, Q.Nonempty → ∀ᶠ n in atTop,
      ∀ C ∈ children Q, ∀ D ∈ children Q, C ≠ D →
        Disjoint (Metric.ball (movingCenter C n) (outer (some Q) n))
          (Metric.ball (movingCenter D n) (outer (some Q) n)) := by
    refine d190_eventual_original_siblings_disjoint (children := children)
      (r := r) (b := b) (φ := subseq) hε hrPos ?_
    intro Q hQ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hs⟩ := hParents Q hQ
    exact hs

  have hDeckWindows : ∀ γ P C, edge P C → ∀ n s, valid P C n s →
      edge (P.map (deckQ γ)) (deckQ γ C) ∧
      valid (P.map (deckQ γ)) (deckQ γ C) n s ∧
      (O γ) '' band C n s = band (deckQ γ C) n s ∧
      ∀ z, normalizeAt (deckQ γ C) n s (O γ z) = O γ (normalizeAt C n s z) := by
    intro γ P C hPC n s hs
    have mapNonempty (Q : Finset I) (hQ : Q.Nonempty) : (deckQ γ Q).Nonempty := by
      obtain ⟨i, hi⟩ := hQ
      exact ⟨deckIndex γ i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
    have hMappedEdge : edge (P.map (deckQ γ)) (deckQ γ C) := by
      cases P with
      | none =>
        change C = Finset.univ ∧ C.Nonempty at hPC
        have huniv : deckQ γ (Finset.univ : Finset I) = Finset.univ := by
          ext i
          simp [deckQ]
        exact ⟨(congrArg (deckQ γ) hPC.1).trans huniv, mapNonempty C hPC.2⟩
      | some Q =>
        change Q.Nonempty ∧ C ∈ children Q at hPC
        exact ⟨mapNonempty Q hPC.1, (hDeckParents γ Q hPC.1).2.2 C hPC.2⟩
    have hParentScale : parentScale (P.map (deckQ γ)) n = parentScale P n := by
      cases P with
      | none => rfl
      | some Q => exact ((hDeckParents γ Q hPC.1).1 (subseq n)).1
    have hChildDeck := (hDeckParents γ C (hCNon P C hPC)).1 (subseq n)
    have hChildScale : childScale (deckQ γ C) n = childScale C n := hChildDeck.1
    have hChildCenter : movingCenter (deckQ γ C) n = O γ (movingCenter C n) := hChildDeck.2
    refine ⟨hMappedEdge, ?_, ?_, ?_⟩
    · simpa only [valid, inner, outer, hParentScale, hChildScale] using hs
    · simp only [band, Set.image_sdiff (O γ).injective,
        LinearIsometryEquiv.image_ball, hChildCenter]
    · intro z
      simp only [normalizeAt, hChildCenter, map_smul, map_sub]

  have hBand (P : Option (Finset I)) (C : Finset I) (n : ℕ) (s : ℝ)
      (hs : valid P C n s) :
      MeasurableSet (band C n s) ∧
      band C n s ⊆ Metric.ball (movingCenter C n) (outer P n) \
        Metric.ball (movingCenter C n) (inner C n) ∧
      normalizeAt C n s ⁻¹' standardBand = band C n s ∧
      (Measure.map (normalizeAt C n s) (μ (subseq n))) standardBand =
        (μ (subseq n)) (band C n s) :=
    d190_same_original_annulus (μ (subseq n)) (movingCenter C n) s c
      (inner C n) (outer P n) hs.1 hs.2.1 hs.2.2
  have hFinEnergy (C : Finset I) (n : ℕ) (s : ℝ) :
      μ (subseq n) (band C n s) ≤ ENNReal.ofReal E :=
    (measure_mono (Set.subset_univ _)).trans (hMass (subseq n))
  have hBoundEnergy (C : Finset I) (n : ℕ) (s : ℝ) : energy C n s ≤ E := by
    change (μ (subseq n) (band C n s)).toReal ≤ E
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hFinEnergy C n s)
    simpa only [ENNReal.toReal_ofReal hE] using hh
  have hcOne : 1 ≤ c := by
    change 1 ≤ Real.exp 1
    simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr zero_le_one)
  refine ⟨hCard, hUp, hProtectedSum, O, subseq, r, b, limRadius, y, children, hSubseq,
    hOriginal, hOne, hMul, hLiftOne, hLiftMul, hParents, hDeckParents,
    ε, R, hCutPos, hε, hR, ?_, hSiblings, hDeckWindows⟩
  intro P C hPC
  obtain ⟨hSmall, hRatioSmall, hValidExists, hPoint⟩ := hCollar P C hPC
  refine ⟨hSmall, hRatioSmall, hValidExists, hPoint, hBand P C, ?_, ?_⟩
  · intro n
    exact d190_window_sup_bound hE (fun s _ => hBoundEnergy C n s)
  · intro hNot
    obtain ⟨η, κ, s, hη, hκ, hSelect⟩ := d190_window_sup_select
      (V := valid P C) (f := energy C) hE (fun n s _ => hBoundEnergy C n s) hNot
    have hLimits := d190_window_scale_limits hcOne hκ hR hε (hChildPos P C hPC)
      (hpPos P C hPC) (fun n => (hSelect n).1)
    refine ⟨η, κ, s, hη, hκ, hSubseq.comp hκ, ?_, hLimits.1, hLimits.2⟩
    intro n
    have hS := (hSelect n).1
    refine ⟨hS, ?_⟩
    rw [(hBand P C (κ n) (s n) hS).2.2.2]
    have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFinEnergy C (κ n) (s n))
    have h := ENNReal.ofReal_le_ofReal (hSelect n).2
    exact h.trans_eq (ENNReal.ofReal_toReal hne)


#print axioms the_same_protected_bubble_separators_have_their_actual_moving_windows

end KnotHolonomy.ProofExecution20261113.OriginalProtectedBubbleSeparatorsHaveTheirActualMovingWindows
