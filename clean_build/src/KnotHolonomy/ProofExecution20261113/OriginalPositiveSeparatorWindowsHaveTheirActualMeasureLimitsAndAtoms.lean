import KnotHolonomy.ProofExecution20261113.OriginalProtectedBubbleSeparatorsHaveTheirActualMovingWindows
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau

noncomputable section
open Set Filter MeasureTheory Finset KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal NNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveSeparatorWindowsHaveTheirActualMeasureLimitsAndAtoms

universe u
private abbrev WindowAmbient := EuclideanSpace ℝ (Fin 4)

private theorem d191_closed_mass_lower {m : ℕ → FiniteMeasure WindowAmbient}
    {L : FiniteMeasure WindowAmbient} {F : Set WindowAmbient} {a : ℝ≥0∞}
    (hm : Tendsto m atTop (𝓝 L)) (hF : IsClosed F)
    (ha : ∀ n, a ≤ (m n : Measure WindowAmbient) F) :
    a ≤ (L : Measure WindowAmbient) F := by
  apply le_trans _ (FiniteMeasure.limsup_measure_closed_le_of_tendsto hm hF)
  exact le_limsup_of_le (by isBoundedDefault) fun _ hu => by
    obtain ⟨n, hn⟩ := hu.exists
    exact (ha n).trans hn

private theorem d191_closed_eventual_upper {m : ℕ → FiniteMeasure WindowAmbient}
    {L : FiniteMeasure WindowAmbient} {F : Set WindowAmbient} {a : ℝ≥0∞}
    (hm : Tendsto m atTop (𝓝 L)) (hF : IsClosed F)
    (ha : (L : Measure WindowAmbient) F < a) :
    ∀ᶠ n in atTop, (m n : Measure WindowAmbient) F < a :=
  eventually_lt_of_limsup_lt
    ((FiniteMeasure.limsup_measure_closed_le_of_tendsto hm hF).trans_lt ha)

private theorem d191_restricted_window_subsequence
    (raw : ℕ → Measure WindowAmbient) (H K : Set WindowAmbient) (E η : ℝ)
    (hK : IsCompact K) (hH : IsClosed H) (hHK : H ⊆ K)
    (hE : 0 ≤ E) (hη : 0 < η)
    (hMass : ∀ n, raw n Set.univ ≤ ENNReal.ofReal E)
    (hPositive : ∀ n, ENNReal.ofReal η ≤ raw n H) :
    ∃ (m : ℕ → FiniteMeasure WindowAmbient) (κ₂ : ℕ → ℕ)
      (L : FiniteMeasure WindowAmbient),
      StrictMono κ₂ ∧ (∀ n, (m n : Measure WindowAmbient) = (raw n).restrict K) ∧
      Tendsto (m ∘ κ₂) atTop (𝓝 L) ∧ (L : Measure WindowAmbient) Kᶜ = 0 ∧
      (L : Measure WindowAmbient) Set.univ ≤ ENNReal.ofReal E ∧
      ENNReal.ofReal η ≤ (L : Measure WindowAmbient) H := by
  let m : ℕ → FiniteMeasure WindowAmbient := fun n =>
    ⟨(raw n).restrict K, ⟨lt_of_le_of_lt
      ((Measure.restrict_apply_le _ _).trans (hMass n)) ENNReal.ofReal_lt_top⟩⟩
  have hmMass (n : ℕ) : (m n : Measure WindowAmbient) Set.univ ≤ ENNReal.ofReal E :=
    (Measure.restrict_apply_le _ _).trans (hMass n)
  have hmPositive (n : ℕ) : ENNReal.ofReal η ≤ (m n : Measure WindowAmbient) H := by
    change ENNReal.ofReal η ≤ ((raw n).restrict K) H
    rw [Measure.restrict_apply hH.measurableSet, Set.inter_eq_left.mpr hHK]
    exact hPositive n
  have hmSupp (n : ℕ) : (m n : Measure WindowAmbient) Kᶜ = 0 := by
    change ((raw n).restrict K) Kᶜ = 0
    rw [Measure.restrict_apply hK.isClosed.measurableSet.compl]
    simp
  have hmNe (n : ℕ) : m n ≠ 0 := by
    intro hn
    have hn' := hmPositive n
    rw [hn] at hn'
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hη)) (by simpa using hn')
  let p : ℕ → ProbabilityMeasure WindowAmbient := fun n => (m n).normalize
  let B : ℝ≥0 := Real.toNNReal E
  let S : Set (ProbabilityMeasure WindowAmbient) := {q | ∀ _n : ℕ, q Kᶜ ≤ 0}
  have hC : IsCompact S :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _n : ℕ => (0 : ℝ≥0)) (K := fun _n : ℕ => K)
      tendsto_const_nhds (fun _ => hK) (Or.inr monotone_const)
  have hmB (n : ℕ) : (m n).mass ≤ B := by
    apply ENNReal.coe_le_coe.mp
    rw [FiniteMeasure.ennreal_mass]
    simpa only [B, ENNReal.ofNNReal_toNNReal] using hmMass n
  have hpS (n : ℕ) : p n ∈ S := by
    have hz : m n Kᶜ = 0 := (FiniteMeasure.null_iff_toMeasure_null (m n) _).mpr (hmSupp n)
    intro j
    change (m n).normalize Kᶜ ≤ 0
    simp [(m n).normalize_eq_of_nonzero (hmNe n), hz]
  let seq : ℕ → ℝ≥0 × ProbabilityMeasure WindowAmbient := fun n => ((m n).mass, p n)
  have hProd : IsCompact (Set.Icc (0 : ℝ≥0) B ×ˢ S) := isCompact_Icc.prod hC
  obtain ⟨⟨M, P⟩, hp, κ₂, hκ₂, hlim⟩ :=
    hProd.isSeqCompact (x := seq) (fun n => ⟨⟨bot_le, hmB n⟩, hpS n⟩)
  have hMP : Tendsto (fun n => (m (κ₂ n)).mass) atTop (𝓝 M) :=
    (continuous_fst.tendsto (M, P)).comp hlim
  have hP : Tendsto (fun n => p (κ₂ n)) atTop (𝓝 P) :=
    (continuous_snd.tendsto (M, P)).comp hlim
  have hPFinite : Tendsto (fun n => (p (κ₂ n)).toFiniteMeasure) atTop (𝓝 P.toFiniteMeasure) :=
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp hP
  let L : FiniteMeasure WindowAmbient := M • P.toFiniteMeasure
  have hmLim : Tendsto (m ∘ κ₂) atTop (𝓝 L) := by
    refine (hMP.smul hPFinite).congr ?_
    intro n
    exact ((m (κ₂ n)).self_eq_mass_smul_normalize).symm
  have hp0 : (P : Measure WindowAmbient) Kᶜ = 0 := by
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    have hzero : P Kᶜ = 0 := le_antisymm (hp.2 0) bot_le
    simp [hzero]
  have hL0 : (L : Measure WindowAmbient) Kᶜ = 0 := by
    dsimp only [L]
    rw [FiniteMeasure.toMeasure_smul, Measure.smul_apply]
    change M • (P : Measure WindowAmbient) Kᶜ = 0
    rw [hp0, smul_zero]
  have hLmass : (L : Measure WindowAmbient) Set.univ ≤ ENNReal.ofReal E := by
    have hMLE : L.mass ≤ B :=
      le_of_tendsto hmLim.mass (Eventually.of_forall fun n => hmB (κ₂ n))
    rw [← FiniteMeasure.ennreal_mass]
    simpa only [B, ENNReal.ofNNReal_toNNReal] using ENNReal.coe_le_coe.mpr hMLE
  exact ⟨m, κ₂, L, hκ₂, fun _ => rfl, hmLim, hL0, hLmass,
    d191_closed_mass_lower hmLim hH (fun n => hmPositive (κ₂ n))⟩


private theorem d191_window_shell_geometry (c : ℝ) (hc : 0 < c) :
    let H : Set WindowAmbient := Metric.closedBall 0 c \ Metric.ball 0 c⁻¹
    let K : Set WindowAmbient := Metric.closedBall 0 (2 * c) \ Metric.ball 0 (c⁻¹ / 2)
    let S : Set WindowAmbient := Metric.ball 0 c \ Metric.ball 0 c⁻¹
    let d := min (c / 2) (c⁻¹ / 4)
    IsClosed H ∧ IsCompact K ∧ S ⊆ H ∧ H ⊆ interior K ∧
      0 < d ∧ ∀ x ∈ H, Metric.closedBall x d ⊆ interior K := by
  let H : Set WindowAmbient := Metric.closedBall 0 c \ Metric.ball 0 c⁻¹
  let K : Set WindowAmbient := Metric.closedBall 0 (2 * c) \ Metric.ball 0 (c⁻¹ / 2)
  let S : Set WindowAmbient := Metric.ball 0 c \ Metric.ball 0 c⁻¹
  let d := min (c / 2) (c⁻¹ / 4)
  change IsClosed H ∧ IsCompact K ∧ S ⊆ H ∧ H ⊆ interior K ∧
    0 < d ∧ ∀ x ∈ H, Metric.closedBall x d ⊆ interior K
  let W : Set WindowAmbient := Metric.ball 0 (2 * c) \ Metric.closedBall 0 (c⁻¹ / 2)
  have hOpen : IsOpen W := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hWK : W ⊆ K := fun _ hz =>
    ⟨Metric.ball_subset_closedBall hz.1, fun h => hz.2 (Metric.ball_subset_closedBall h)⟩
  have hWI := interior_maximal hWK hOpen
  have hInv : 0 < c⁻¹ := inv_pos.mpr hc
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hSmall (x : WindowAmbient) (hx : x ∈ H) : Metric.closedBall x d ⊆ interior K := by
    intro z hz
    change dist x 0 ≤ c ∧ ¬ dist x 0 < c⁻¹ at hx
    have hzd : dist z x ≤ d := Metric.mem_closedBall.mp hz
    have hz₁ : dist z x ≤ c / 2 := hzd.trans (min_le_left _ _)
    have hz₂ : dist z x ≤ c⁻¹ / 4 := hzd.trans (min_le_right _ _)
    have hupper := dist_triangle z x (0 : WindowAmbient)
    have hlower := dist_triangle x z (0 : WindowAmbient)
    rw [dist_comm x z] at hlower
    apply hWI
    change dist z 0 < 2 * c ∧ ¬ dist z 0 ≤ c⁻¹ / 2
    refine ⟨by linarith [hx.1], ?_⟩
    have hxi := le_of_not_gt hx.2
    intro hcontra
    linarith
  refine ⟨Metric.isClosed_closedBall.sdiff Metric.isOpen_ball,
    (isCompact_closedBall (0 : WindowAmbient) (2 * c)).diff Metric.isOpen_ball, ?_, ?_, hd, hSmall⟩
  · exact fun _ hx => ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩
  · exact fun x hx => hSmall x hx (Metric.mem_closedBall.mpr (by simpa using hd.le))

private theorem d191_raw_map_univ (m : Measure WindowAmbient) (p : WindowAmbient) (s : ℝ) :
    (Measure.map (fun z : WindowAmbient => s⁻¹ • (z - p)) m) Set.univ = m Set.univ := by
  have h : Measurable (fun z : WindowAmbient => s⁻¹ • (z - p)) :=
    (show Continuous (fun z : WindowAmbient => s⁻¹ • (z - p)) from
      by fun_prop).measurable
  rw [Measure.map_apply h MeasurableSet.univ, Set.preimage_univ]

private theorem d191_original_physical_ball
    (m : Measure WindowAmbient) (p x : WindowAmbient) (s r : ℝ) (hs : 0 < s) :
    let N := fun z : WindowAmbient => s⁻¹ • (z - p)
    let q := p + s • x
    let ρ := s * r
    dist q p = s * ‖x‖ ∧
      N ⁻¹' Metric.ball x r = Metric.ball q ρ ∧
      (Measure.map N m) (Metric.ball x r) = m (Metric.ball q ρ) := by
  let N := fun z : WindowAmbient => s⁻¹ • (z - p)
  let q := p + s • x
  change dist q p = s * ‖x‖ ∧ N ⁻¹' Metric.ball x r = Metric.ball q (s * r) ∧
    (Measure.map N m) (Metric.ball x r) = m (Metric.ball q (s * r))
  have hDist (z : WindowAmbient) : dist z q = s * dist (N z) x := by
    have he : z - q = s • (N z - x) := by
      change z - (p + s • x) = s • (s⁻¹ • (z - p) - x)
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      abel
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_pos hs, dist_eq_norm]
  have hPre : N ⁻¹' Metric.ball x r = Metric.ball q (s * r) := by
    ext z
    change dist (N z) x < r ↔ dist z q < s * r
    rw [hDist, mul_lt_mul_iff_right₀ hs]
  have hN : Measurable N :=
    (show Continuous (fun z : WindowAmbient => s⁻¹ • (z - p)) from
      by fun_prop).measurable
  refine ⟨?_, hPre, ?_⟩
  · change dist (p + s • x) p = s * ‖x‖
    have h : p + s • x - p = s • x := by abel
    rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  · rw [Measure.map_apply hN Metric.isOpen_ball.measurableSet, hPre]


private theorem d191_finite_threshold_atoms
    (L : FiniteMeasure WindowAmbient) (H : Set WindowAmbient) (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : Finset WindowAmbient, ∀ x,
      x ∈ T ↔ x ∈ H ∧ ENNReal.ofReal δ ≤ (L : Measure WindowAmbient) {x} := by
  classical
  let μ : Measure WindowAmbient := L
  let S : Set WindowAmbient := {x | x ∈ H ∧ ENNReal.ofReal δ ≤ μ {x}}
  have hS : S.Finite := by
    by_contra hn
    obtain ⟨N, hN⟩ := exists_nat_gt (μ.real Set.univ / δ)
    obtain ⟨F, hF, hCard⟩ := (show S.Infinite from hn).exists_subset_card_eq N
    have hu : μ.real Set.univ < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    have hl : (N : ℝ) * δ ≤ μ.real Set.univ := calc
      (N : ℝ) * δ = ∑ _x ∈ F, δ := by simp [hCard, nsmul_eq_mul]
      _ ≤ ∑ x ∈ F, μ.real {x} := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hb : ENNReal.ofReal δ ≤ μ {x} := (hF hx).2
        exact (ENNReal.ofReal_le_iff_le_toReal (measure_lt_top μ _).ne).mp hb
      _ = μ.real F := sum_measureReal_singleton F
      _ ≤ μ.real Set.univ := ENNReal.toReal_mono (measure_lt_top μ _).ne
        (measure_mono (Set.subset_univ _))
    exact (not_le_of_gt hu) hl
  exact ⟨hS.toFinset, fun _ => hS.mem_toFinset⟩

private theorem d191_nonatom_closed_ball
    (L : FiniteMeasure WindowAmbient) {K : Set WindowAmbient}
    {x : WindowAmbient} {a : ℝ≥0∞} (hx : x ∈ interior K)
    (ha : (L : Measure WindowAmbient) {x} < a) :
    ∃ r > 0, Metric.closedBall x r ⊆ interior K ∧
      (L : Measure WindowAmbient) (Metric.closedBall x r) < a := by
  obtain ⟨U, hsub, hU, hMass⟩ := ({x} : Set WindowAmbient).exists_isOpen_lt_of_lt
    (μ := (L : Measure WindowAmbient)) a ha
  have hxU : x ∈ U := hsub (Set.mem_singleton x)
  obtain ⟨r, hr, hBall⟩ :=
    (Metric.isOpen_iff.mp (hU.inter isOpen_interior)) x ⟨hxU, hx⟩
  have hClosed : Metric.closedBall x (r / 2) ⊆ U ∩ interior K :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hBall
  exact ⟨r / 2, half_pos hr, fun z hz => (hClosed hz).2,
    (measure_mono fun z hz => (hClosed hz).1).trans_lt hMass⟩

private theorem d191_nonatom_eventual_closed_ball
    {m : ℕ → FiniteMeasure WindowAmbient} {L : FiniteMeasure WindowAmbient}
    {H K : Set WindowAmbient} {T : Finset WindowAmbient} {δ : ℝ}
    (hm : Tendsto m atTop (𝓝 L)) (hH : H ⊆ interior K)
    (hT : ∀ x, x ∈ T ↔ x ∈ H ∧ ENNReal.ofReal δ ≤ (L : Measure WindowAmbient) {x}) :
    ∀ x ∈ H, x ∉ T → ∃ r > 0, Metric.closedBall x r ⊆ interior K ∧
      (L : Measure WindowAmbient) (Metric.closedBall x r) < ENNReal.ofReal δ ∧
      ∀ᶠ n in atTop, (m n : Measure WindowAmbient) (Metric.closedBall x r) < ENNReal.ofReal δ := by
  intro x hx hn
  have hNot : (L : Measure WindowAmbient) {x} < ENNReal.ofReal δ :=
    lt_of_not_ge fun h => hn ((hT x).2 ⟨hx, h⟩)
  obtain ⟨r, hr, hsub, hMass⟩ := d191_nonatom_closed_ball L (hH hx) hNot
  exact ⟨r, hr, hsub, hMass, d191_closed_eventual_upper hm Metric.isClosed_closedBall hMass⟩

private theorem d191_finite_open_eventual_lower {m : ℕ → FiniteMeasure WindowAmbient}
    {L : FiniteMeasure WindowAmbient} {G : Set WindowAmbient} {a : ℝ≥0∞}
    (hm : Tendsto m atTop (𝓝 L)) (hG : IsOpen G)
    (ha : a < (L : Measure WindowAmbient) G) :
    ∀ᶠ n in atTop, a < (m n : Measure WindowAmbient) G := by
  have haFin : a ≠ ∞ :=
    (ha.trans (measure_lt_top (L : Measure WindowAmbient) G)).ne
  have hGap : a.toReal < ((L : Measure WindowAmbient) G).toReal :=
    (ENNReal.toReal_lt_toReal haFin (measure_lt_top (L : Measure WindowAmbient) G).ne).2 ha
  let d := (((L : Measure WindowAmbient) G).toReal - a.toReal) / 3
  have hd : 0 < d := by dsimp [d]; linarith
  have hTotal : Tendsto (fun n => ((m n : Measure WindowAmbient) Set.univ).toReal)
      atTop (𝓝 (((L : Measure WindowAmbient) Set.univ).toReal)) := by
    have h := (NNReal.continuous_coe.tendsto L.mass).comp hm.mass
    simpa only [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, Function.comp_def] using h
  have hComp : (L : Measure WindowAmbient) Gᶜ <
      ENNReal.ofReal (((L : Measure WindowAmbient) Gᶜ).toReal + d) :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_lt_top (L : Measure WindowAmbient) _).ne).2
      (lt_add_of_pos_right _ hd)
  have hAdd (M : FiniteMeasure WindowAmbient) :
      ((M : Measure WindowAmbient) G).toReal + ((M : Measure WindowAmbient) Gᶜ).toReal =
        ((M : Measure WindowAmbient) Set.univ).toReal := by
    rw [← ENNReal.toReal_add (measure_lt_top (M : Measure WindowAmbient) G).ne
      (measure_lt_top (M : Measure WindowAmbient) Gᶜ).ne,
      measure_add_measure_compl hG.measurableSet]
  filter_upwards [hTotal.eventually_const_lt (sub_lt_self _ hd),
    d191_closed_eventual_upper hm hG.isClosed_compl hComp] with n hTotalN hCompN
  have hCompN' : ((m n : Measure WindowAmbient) Gᶜ).toReal <
      ((L : Measure WindowAmbient) Gᶜ).toReal + d :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_lt_top (m n : Measure WindowAmbient) _).ne).1 hCompN
  apply (ENNReal.toReal_lt_toReal haFin (measure_lt_top (m n : Measure WindowAmbient) G).ne).1
  dsimp [d] at hTotalN hCompN'
  linarith [hAdd L, hAdd (m n)]

private theorem d191_empty_atoms_same_positive_window
    {m : ℕ → FiniteMeasure WindowAmbient} {L : FiniteMeasure WindowAmbient}
    {H K : Set WindowAmbient} {T : Finset WindowAmbient} {δ : ℝ}
    (hm : Tendsto m atTop (𝓝 L)) (hH : IsCompact H) (hHK : H ⊆ interior K)
    (hPos : 0 < (L : Measure WindowAmbient) H)
    (hT : ∀ x, x ∈ T ↔ x ∈ H ∧ ENNReal.ofReal δ ≤ (L : Measure WindowAmbient) {x})
    (hEmpty : T = ∅) :
    ∃ x ∈ H, ∃ r > 0, Metric.closedBall x r ⊆ interior K ∧
      0 < (L : Measure WindowAmbient) (Metric.ball x r) ∧
      (L : Measure WindowAmbient) (Metric.closedBall x r) < ENNReal.ofReal δ ∧
      (∀ᶠ n in atTop, 0 < (m n : Measure WindowAmbient) (Metric.ball x r) ∧
        (m n : Measure WindowAmbient) (Metric.closedBall x r) < ENNReal.ofReal δ) := by
  classical
  let M := (L : Measure WindowAmbient).restrict H
  have hM : 0 < M H := by
    change 0 < ((L : Measure WindowAmbient).restrict H) H
    rw [Measure.restrict_apply hH.isClosed.measurableSet, Set.inter_self]
    exact hPos
  have hCenter : ∃ x ∈ H, ∀ t : ℝ, 0 < t → 0 < M (Metric.ball x t) := by
    by_contra hn
    push_neg at hn
    have hEvery (x : H) : ∃ t : ℝ, 0 < t ∧ M (Metric.ball (x : WindowAmbient) t) = 0 := by
      obtain ⟨t, ht, hNull⟩ := hn (x : WindowAmbient) x.property
      exact ⟨t, ht, le_antisymm hNull bot_le⟩
    choose t ht hNull using hEvery
    let U : H → Set WindowAmbient := fun x => Metric.ball (x : WindowAmbient) (t x)
    have hCover : H ⊆ ⋃ x : H, U x := by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (ht ⟨x, hx⟩)⟩
    obtain ⟨F, hSub⟩ := hH.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hCover
    have hNullUnion : M (⋃ x ∈ F, U x) = 0 :=
      (measure_biUnion_null_iff (μ := M) F.countable_toSet).2 fun x _ => hNull x
    exact (not_le_of_gt hM) ((measure_mono hSub).trans_eq hNullUnion)
  obtain ⟨x, hxH, hxPos⟩ := hCenter
  have hxT : x ∉ T := by simp [hEmpty]
  obtain ⟨r, hr, hBall, hLt, hEventually⟩ :=
    d191_nonatom_eventual_closed_ball hm hHK hT x hxH hxT
  have hPositive : 0 < (L : Measure WindowAmbient) (Metric.ball x r) :=
    (hxPos r hr).trans_le (Measure.restrict_apply_le _ _)
  exact ⟨x, hxH, r, hr, hBall, hPositive, hLt,
    (d191_finite_open_eventual_lower hm Metric.isOpen_ball hPositive).and hEventually⟩


private theorem d191_common_shrinking_threshold_balls
    {m : ℕ → FiniteMeasure WindowAmbient} {L : FiniteMeasure WindowAmbient}
    {H K : Set WindowAmbient} {T : Finset WindowAmbient} {δ d : ℝ}
    (hm : Tendsto m atTop (𝓝 L)) (hδ : 0 < δ) (hd : 0 < d)
    (hSmall : ∀ x ∈ H, Metric.closedBall x d ⊆ interior K)
    (hT : ∀ x ∈ T, x ∈ H ∧ ENNReal.ofReal δ ≤ (L : Measure WindowAmbient) {x}) :
    ∃ (κ₃ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono κ₃ ∧ Tendsto τ atTop (𝓝 0) ∧
      (∀ n, 0 < τ n) ∧
      (∀ n x, x ∈ T → Metric.ball x (τ n) ⊆ K ∧
        ENNReal.ofReal (δ / 2) ≤ (m (κ₃ n) : Measure WindowAmbient) (Metric.ball x (τ n))) ∧
      (∀ᶠ n in atTop, ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
        Disjoint (Metric.ball x (τ n)) (Metric.ball y (τ n))) := by
  let τ : ℕ → ℝ := fun n => min d (1 / ((n : ℝ) + 1))
  have hτ0 (n : ℕ) : 0 < τ n := lt_min hd (by positivity)
  have hτ : Tendsto τ atTop (𝓝 0) := by
    have hA : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_order.2 ⟨?_, ?_⟩
    · exact fun _ hl => Eventually.of_forall fun n => hl.trans (hτ0 n)
    · intro l hl
      exact (hA.eventually_lt_const hl).mono fun n hn => (min_le_right d _).trans_lt hn
  have hHalf : ENNReal.ofReal (δ / 2) < ENNReal.ofReal δ :=
    (ENNReal.ofReal_lt_ofReal_iff hδ).2 (half_lt_self hδ)
  have hEvery (n : ℕ) : ∀ᶠ j in atTop, ∀ x ∈ T,
      ENNReal.ofReal (δ / 2) ≤ (m j : Measure WindowAmbient) (Metric.ball x (τ n)) := by
    refine (Filter.eventually_all_finset T).2 fun x hx => ?_
    have hsub : ({x} : Set WindowAmbient) ⊆ Metric.ball x (τ n) :=
      Set.singleton_subset_iff.mpr (Metric.mem_ball_self (hτ0 n))
    have hLim : ENNReal.ofReal (δ / 2) < (L : Measure WindowAmbient) (Metric.ball x (τ n)) :=
      hHalf.trans_le ((hT x hx).2.trans (measure_mono hsub))
    exact (d191_finite_open_eventual_lower hm Metric.isOpen_ball hLim).mono fun _ h => h.le
  choose N hN using fun n => Filter.eventually_atTop.mp (hEvery n)
  let κ₃ : ℕ → ℕ := Nat.rec (N 0) (fun n k => max (N (n + 1)) (k + 1))
  have hκ₃ : StrictMono κ₃ := by
    apply strictMono_nat_of_lt_succ
    intro n
    change κ₃ n < max (N (n + 1)) (κ₃ n + 1)
    exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hNle (n : ℕ) : N n ≤ κ₃ n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  refine ⟨κ₃, τ, hκ₃, hτ, hτ0, ?_, ?_⟩
  · intro n x hx
    have hb : Metric.ball x (τ n) ⊆ Metric.closedBall x d :=
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (min_le_left _ _))
    exact ⟨hb.trans ((hSmall x (hT x hx).1).trans interior_subset), hN n _ (hNle n) x hx⟩
  · refine (Filter.eventually_all_finset T).2 fun x hx =>
      (Filter.eventually_all_finset T).2 fun y hy => ?_
    by_cases hxy : x = y
    · exact Eventually.of_forall fun _ hn => (hn hxy).elim
    · filter_upwards [hτ.eventually_lt_const (half_pos (dist_pos.mpr hxy))] with n hn
      intro _
      apply Metric.ball_disjoint_ball
      linarith

private theorem d191_threshold_balls_in_original_coordinates
    (μ : ℕ → Measure WindowAmbient) (ι κ₂ : ℕ → ℕ)
    (p : ℕ → WindowAmbient) (s : ℕ → ℝ)
    (m : ℕ → FiniteMeasure WindowAmbient) (L : FiniteMeasure WindowAmbient)
    (H K : Set WindowAmbient) (T : Finset WindowAmbient) (δ d : ℝ)
    (hι : StrictMono ι) (hκ₂ : StrictMono κ₂) (hs : ∀ k, 0 < s k)
    (hM : ∀ k, (m k : Measure WindowAmbient) =
      (Measure.map (fun z : WindowAmbient => (s k)⁻¹ • (z - p k)) (μ (ι k))).restrict K)
    (hm : Tendsto (m ∘ κ₂) atTop (𝓝 L)) (hδ : 0 < δ) (hd : 0 < d)
    (hSmall : ∀ x ∈ H, Metric.closedBall x d ⊆ interior K)
    (hT : ∀ x ∈ T, x ∈ H ∧ ENNReal.ofReal δ ≤ (L : Measure WindowAmbient) {x}) :
    ∃ (κ₃ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono κ₃ ∧ StrictMono (ι ∘ κ₂ ∘ κ₃) ∧
      Tendsto τ atTop (𝓝 0) ∧ (∀ n, 0 < τ n) ∧
      (∀ n x, x ∈ T →
        let k := κ₂ (κ₃ n)
        let q := p k + s k • x
        let ρ := s k * τ n
        Metric.ball x (τ n) ⊆ K ∧ 0 < ρ ∧ dist q (p k) = s k * ‖x‖ ∧
          (fun z : WindowAmbient => (s k)⁻¹ • (z - p k)) ⁻¹' Metric.ball x (τ n) = Metric.ball q ρ ∧
          (m k : Measure WindowAmbient) (Metric.ball x (τ n)) = μ (ι k) (Metric.ball q ρ) ∧
          ENNReal.ofReal (δ / 2) ≤ μ (ι k) (Metric.ball q ρ)) ∧
      (∀ᶠ n in atTop, ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
        let k := κ₂ (κ₃ n)
        Disjoint (Metric.ball (p k + s k • x) (s k * τ n))
          (Metric.ball (p k + s k • y) (s k * τ n))) ∧
      Tendsto (fun n => (s (κ₂ (κ₃ n)) * τ n) / s (κ₂ (κ₃ n))) atTop (𝓝 0) := by
  obtain ⟨κ₃, τ, hκ₃, hτ, hτ0, hB, hSep⟩ :=
    d191_common_shrinking_threshold_balls hm hδ hd hSmall hT
  refine ⟨κ₃, τ, hκ₃, hι.comp (hκ₂.comp hκ₃), hτ, hτ0, ?_, ?_, ?_⟩
  · intro n x hx
    let k := κ₂ (κ₃ n)
    obtain ⟨hSub, hPositive⟩ := hB n x hx
    obtain ⟨hDist, hPre, hMap⟩ :=
      d191_original_physical_ball (μ (ι k)) (p k) x (s k) (τ n) (hs k)
    have hmMap : (m k : Measure WindowAmbient) (Metric.ball x (τ n)) =
        μ (ι k) (Metric.ball (p k + s k • x) (s k * τ n)) := by
      rw [hM k, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        Set.inter_eq_left.mpr hSub]
      exact hMap
    exact ⟨hSub, mul_pos (hs k) (hτ0 n), hDist, hPre, hmMap, hPositive.trans_eq hmMap⟩
  · filter_upwards [hSep] with n hn
    intro x hx y hy hxy
    let k := κ₂ (κ₃ n)
    let N := fun z : WindowAmbient => (s k)⁻¹ • (z - p k)
    have hxP : N ⁻¹' Metric.ball x (τ n) =
        Metric.ball (p k + s k • x) (s k * τ n) :=
      (d191_original_physical_ball (μ (ι k)) (p k) x (s k) (τ n) (hs k)).2.1
    have hyP : N ⁻¹' Metric.ball y (τ n) =
        Metric.ball (p k + s k • y) (s k * τ n) :=
      (d191_original_physical_ball (μ (ι k)) (p k) y (s k) (τ n) (hs k)).2.1
    change Disjoint (Metric.ball (p k + s k • x) (s k * τ n))
      (Metric.ball (p k + s k • y) (s k * τ n))
    rw [← hxP, ← hyP]
    exact Disjoint.preimage N (hn x hx y hy hxy)
  · refine hτ.congr ?_
    intro n
    rw [mul_comm (s (κ₂ (κ₃ n))) (τ n),
      mul_div_cancel_right₀ _ (hs (κ₂ (κ₃ n))).ne']


theorem the_same_positive_separator_windows_have_their_actual_measures_and_atoms :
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
              Tendsto (fun n => s n / parentScale P (κ n)) atTop (𝓝 0) ∧
              let V := EuclideanSpace ℝ (Fin 4)
              let H : Set V := Metric.closedBall 0 c \ Metric.ball 0 c⁻¹
              let Kwin : Set V := Metric.closedBall 0 (2 * c) \ Metric.ball 0 (c⁻¹ / 2)
              let raw := fun n => Measure.map (normalizeAt C (κ n) (s n)) (μ (subseq (κ n)))
              ∃ (m : ℕ → FiniteMeasure V) (κ₂ : ℕ → ℕ) (limitMeasure : FiniteMeasure V),
                StrictMono κ₂ ∧ StrictMono (subseq ∘ κ ∘ κ₂) ∧
                (∀ n, (m n : Measure V) = (raw n).restrict Kwin) ∧
                Tendsto (m ∘ κ₂) atTop (𝓝 limitMeasure) ∧
                (limitMeasure : Measure V) Kwinᶜ = 0 ∧
                (limitMeasure : Measure V) Set.univ ≤ ENNReal.ofReal E ∧
                ENNReal.ofReal η ≤ (limitMeasure : Measure V) H ∧
                ∀ δ : ℝ, 0 < δ →
                  ∃ atoms : Finset V,
                    (∀ x, x ∈ atoms ↔ x ∈ H ∧ ENNReal.ofReal δ ≤ (limitMeasure : Measure V) {x}) ∧
                    (∀ x ∈ H, x ∉ atoms → ∃ r > 0,
                      Metric.closedBall x r ⊆ interior Kwin ∧
                      (limitMeasure : Measure V) (Metric.closedBall x r) < ENNReal.ofReal δ ∧
                      ∀ᶠ n in atTop, (m (κ₂ n) : Measure V) (Metric.closedBall x r) < ENNReal.ofReal δ) ∧
                    ((atoms.Nonempty ∧
                      ∃ (κ₃ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono κ₃ ∧
                        StrictMono (subseq ∘ κ ∘ κ₂ ∘ κ₃) ∧ Tendsto τ atTop (𝓝 0) ∧
                        (∀ n, 0 < τ n) ∧
                        (∀ n x, x ∈ atoms →
                          let k := κ₂ (κ₃ n)
                          let q := movingCenter C (κ k) + s k • x
                          let ρ := s k * τ n
                          Metric.ball x (τ n) ⊆ Kwin ∧ 0 < ρ ∧
                          dist q (movingCenter C (κ k)) = s k * ‖x‖ ∧
                          normalizeAt C (κ k) (s k) ⁻¹' Metric.ball x (τ n) = Metric.ball q ρ ∧
                          (m k : Measure V) (Metric.ball x (τ n)) = μ (subseq (κ k)) (Metric.ball q ρ) ∧
                          ENNReal.ofReal (δ / 2) ≤ μ (subseq (κ k)) (Metric.ball q ρ)) ∧
                        (∀ᶠ n in atTop, ∀ x ∈ atoms, ∀ y ∈ atoms, x ≠ y →
                          let k := κ₂ (κ₃ n)
                          Disjoint (Metric.ball (movingCenter C (κ k) + s k • x) (s k * τ n))
                            (Metric.ball (movingCenter C (κ k) + s k • y) (s k * τ n))) ∧
                        Tendsto (fun n => (s (κ₂ (κ₃ n)) * τ n) / s (κ₂ (κ₃ n))) atTop (𝓝 0))
                    ∨ (atoms = ∅ ∧ ∃ x ∈ H, ∃ r > 0,
                        Metric.closedBall x r ⊆ interior Kwin ∧
                        0 < (limitMeasure : Measure V) (Metric.ball x r) ∧
                        (limitMeasure : Measure V) (Metric.closedBall x r) < ENNReal.ofReal δ ∧
                        (∀ᶠ n in atTop, 0 < (m (κ₂ n) : Measure V) (Metric.ball x r) ∧
                          (m (κ₂ n) : Measure V) (Metric.closedBall x r) < ENNReal.ofReal δ))))) ∧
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
  obtain ⟨hJ, hI, hProtectedSum, O, subseq, r, b, limRadius, y, children,
      hSubseq, hOriginal, hOne, hMul, hLiftOne, hLiftMul, hParents, hDeckParents,
      ε, R, hCutPos, hε, hR, hEach, hSiblings, hCov⟩ :=
    OriginalProtectedBubbleSeparatorsHaveTheirActualMovingWindows.the_same_protected_bubble_separators_have_their_actual_moving_windows
      I J ν ell E μ e axis physical center radius basePoint deckIndex
      hν hE hMass hFloor hProtected hFibers hRadius hBase hSeparated hDeckOne hDeckMul hDeck
  refine ⟨hJ, hI, hProtectedSum, O, subseq, r, b, limRadius, y, children,
    hSubseq, hOriginal, hOne, hMul, hLiftOne, hLiftMul, hParents, hDeckParents,
    ε, R, hCutPos, hε, hR, ?_, hSiblings, hCov⟩
  intro P C hedge
  obtain ⟨hError, hRatio, hValidEventually, hExcision, hBand, hSup, hExist⟩ := hEach P C hedge
  refine ⟨hError, hRatio, hValidEventually, hExcision, hBand, hSup, ?_⟩
  intro hFail
  obtain ⟨η, κ, s, hη, hκ, hSubκ, hs, hChild, hPar⟩ := hExist hFail
  let c := Real.exp 1
  let H : Set WindowAmbient := Metric.closedBall 0 c \ Metric.ball 0 c⁻¹
  let Kwin : Set WindowAmbient := Metric.closedBall 0 (2 * c) \ Metric.ball 0 (c⁻¹ / 2)
  let d := min (c / 2) (c⁻¹ / 4)
  let p : ℕ → WindowAmbient := fun n => b C (subseq (κ n))
  let raw : ℕ → Measure WindowAmbient :=
    fun n => Measure.map (fun z : WindowAmbient => (s n)⁻¹ • (z - p n)) (μ (subseq (κ n)))
  obtain ⟨hH, hK, hStandardH, hHI, hd, hSmall⟩ :=
    d191_window_shell_geometry c (Real.exp_pos _)
  have hRawBound (n : ℕ) : raw n Set.univ ≤ ENNReal.ofReal E := by
    change (Measure.map (fun z : WindowAmbient => (s n)⁻¹ • (z - p n)) (μ (subseq (κ n))))
      Set.univ ≤ ENNReal.ofReal E
    rw [d191_raw_map_univ]
    exact hMass (subseq (κ n))
  have hRawPos (n : ℕ) : ENNReal.ofReal η ≤ raw n H :=
    (hs n).2.trans (measure_mono hStandardH)
  have hHsub : H ⊆ Kwin := hHI.trans interior_subset
  obtain ⟨m, κ₂, L, hκ₂, hM, hL, hSupp, hBound, hPositive⟩ :=
    d191_restricted_window_subsequence raw H Kwin E η hK hH hHsub hE hη hRawBound hRawPos
  refine ⟨η, κ, s, hη, hκ, hSubκ, hs, hChild, hPar, m, κ₂, L,
    hκ₂, hSubκ.comp hκ₂, hM, hL, hSupp, hBound, hPositive, ?_⟩
  intro δ hδ
  obtain ⟨T, hT⟩ := d191_finite_threshold_atoms L H δ hδ
  refine ⟨T, hT, d191_nonatom_eventual_closed_ball hL hHI hT, ?_⟩
  by_cases hNE : T.Nonempty
  · left
    refine ⟨hNE, ?_⟩
    exact d191_threshold_balls_in_original_coordinates μ (subseq ∘ κ) κ₂ p s m L
      H Kwin T δ d hSubκ hκ₂ (fun n => (hs n).1.1) hM hL hδ hd hSmall
      (fun x hx => (hT x).1 hx)
  · right
    have hEmpty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNE
    have hLPositive : 0 < (L : Measure WindowAmbient) H :=
      (ENNReal.ofReal_pos.mpr hη).trans_le hPositive
    exact ⟨hEmpty, d191_empty_atoms_same_positive_window hL (hK.of_isClosed_subset hH hHsub) hHI hLPositive hT hEmpty⟩

#print axioms the_same_positive_separator_windows_have_their_actual_measures_and_atoms

end KnotHolonomy.ProofExecution20261113.OriginalPositiveSeparatorWindowsHaveTheirActualMeasureLimitsAndAtoms
