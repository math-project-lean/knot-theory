import KnotHolonomy.ProofExecution20261113.OriginalPositiveSeparatorWindowsHaveTheirActualMeasureLimitsAndAtoms
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau

noncomputable section
open Set Filter MeasureTheory Finset KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSeparatorAtomsAndResidualHaveTheirActualPhysicalBallCover

universe u
private abbrev WindowAmbient192 := EuclideanSpace ℝ (Fin 4)

private theorem d192_original_physical_closed_ball
    (m : Measure WindowAmbient192) (p x : WindowAmbient192) (s r : ℝ) (hs : 0 < s) :
    let N := fun z : WindowAmbient192 => s⁻¹ • (z - p)
    let q := p + s • x
    let ρ := s * r
    N ⁻¹' Metric.closedBall x r = Metric.closedBall q ρ ∧
      (Measure.map N m) (Metric.closedBall x r) = m (Metric.closedBall q ρ) := by
  let N := fun z : WindowAmbient192 => s⁻¹ • (z - p)
  let q := p + s • x
  change N ⁻¹' Metric.closedBall x r = Metric.closedBall q (s * r) ∧
    (Measure.map N m) (Metric.closedBall x r) = m (Metric.closedBall q (s * r))
  have hDist (z : WindowAmbient192) : dist z q = s * dist (N z) x := by
    have he : z - q = s • (N z - x) := by
      change z - (p + s • x) = s • (s⁻¹ • (z - p) - x)
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      abel
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_pos hs, dist_eq_norm]
  have hPre : N ⁻¹' Metric.closedBall x r = Metric.closedBall q (s * r) := by
    ext z
    change dist (N z) x ≤ r ↔ dist z q ≤ s * r
    rw [hDist, mul_le_mul_iff_right₀ hs]
  have hN : Measurable N :=
    (show Continuous (fun z : WindowAmbient192 => s⁻¹ • (z - p)) from
      by fun_prop).measurable
  refine ⟨hPre, ?_⟩
  rw [Measure.map_apply hN Metric.isClosed_closedBall.measurableSet, hPre]


private abbrev CoverAmbient := EuclideanSpace ℝ (Fin 4)

private theorem d192_exact_shell (c : ℝ) (hc : 0 < c) :
    let H : Set CoverAmbient := Metric.closedBall 0 c \ Metric.ball 0 c⁻¹
    let K : Set CoverAmbient := Metric.closedBall 0 (2 * c) \ Metric.ball 0 (c⁻¹ / 2)
    IsCompact H ∧ H ⊆ interior K := by
  let H : Set CoverAmbient := Metric.closedBall 0 c \ Metric.ball 0 c⁻¹
  let K : Set CoverAmbient := Metric.closedBall 0 (2 * c) \ Metric.ball 0 (c⁻¹ / 2)
  let A : Set CoverAmbient := Metric.ball 0 (2 * c) \ Metric.closedBall 0 (c⁻¹ / 2)
  have hA : IsOpen A := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hAK : A ⊆ K := fun _ hx =>
    ⟨Metric.ball_subset_closedBall hx.1, fun h => hx.2 (Metric.ball_subset_closedBall h)⟩
  have hHA : H ⊆ A := by
    intro x hx
    change dist x 0 ≤ c ∧ ¬ dist x 0 < c⁻¹ at hx
    change dist x 0 < 2 * c ∧ ¬ dist x 0 ≤ c⁻¹ / 2
    have hInv : 0 < c⁻¹ := inv_pos.mpr hc
    have hLower := le_of_not_gt hx.2
    refine ⟨by linarith [hx.1], ?_⟩
    intro hContra
    linarith
  exact ⟨(isCompact_closedBall (0 : CoverAmbient) c).diff Metric.isOpen_ball,
    hHA.trans (interior_maximal hAK hA)⟩

private theorem d192_small_disjoint_atom_excisions
    (L : FiniteMeasure CoverAmbient) (H K : Set CoverAmbient) (atoms : Finset CoverAmbient)
    (ε : ℝ) (hε : 0 < ε) (hH : H ⊆ interior K) (ha : ∀ x ∈ atoms, x ∈ H) :
    ∃ r : CoverAmbient → ℝ,
      (∀ x ∈ atoms, 0 < r x ∧ r x < ε ∧ Metric.closedBall x (r x) ⊆ interior K ∧
        (L : Measure CoverAmbient) {x} ≤ (L : Measure CoverAmbient) (H ∩ Metric.ball x (r x)) ∧
        (L : Measure CoverAmbient) (H ∩ Metric.ball x (r x)) ≤
          (L : Measure CoverAmbient) {x} + ENNReal.ofReal ε) ∧
      (∀ x ∈ atoms, ∀ y ∈ atoms, x ≠ y →
        Disjoint (Metric.closedBall x (r x)) (Metric.closedBall y (r y))) := by
  classical
  let q : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hq0 (n : ℕ) : 0 < q n := by dsimp [q]; positivity
  have hq : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hAt : ∀ᶠ n in atTop, ∀ x ∈ atoms, Metric.closedBall x (q n) ⊆ interior K ∧
      (L : Measure CoverAmbient) (Metric.closedBall x (q n)) ≤
        (L : Measure CoverAmbient) {x} + ENNReal.ofReal ε := by
    refine (Filter.eventually_all_finset atoms).2 fun x hx => ?_
    let l : ℝ≥0∞ := (L : Measure CoverAmbient) {x} + ENNReal.ofReal ε
    have hlt : (L : Measure CoverAmbient) {x} < l :=
      ENNReal.lt_add_right (measure_lt_top (L : Measure CoverAmbient) _).ne
        (ENNReal.ofReal_pos.mpr hε).ne'
    obtain ⟨U, hxU, hOpen, hMass⟩ :=
      ({x} : Set CoverAmbient).exists_isOpen_lt_of_lt (μ := (L : Measure CoverAmbient)) l hlt
    obtain ⟨a, hA, hSub⟩ := (Metric.isOpen_iff.mp (hOpen.inter isOpen_interior)) x
      ⟨hxU (Set.mem_singleton x), hH (ha x hx)⟩
    filter_upwards [hq.eventually_lt_const hA] with n hn
    have hBall : Metric.closedBall x (q n) ⊆ U ∩ interior K :=
      (Metric.closedBall_subset_ball hn).trans hSub
    exact ⟨hBall.trans inter_subset_right,
      ((measure_mono (hBall.trans inter_subset_left)).trans_lt hMass).le⟩
  have hSep : ∀ᶠ n in atTop, ∀ x ∈ atoms, ∀ y ∈ atoms, x ≠ y →
      Disjoint (Metric.closedBall x (q n)) (Metric.closedBall y (q n)) := by
    refine (Filter.eventually_all_finset atoms).2 fun x _ =>
      (Filter.eventually_all_finset atoms).2 fun y _ => ?_
    by_cases hxy : x = y
    · exact Eventually.of_forall fun _ hn => (hn hxy).elim
    · filter_upwards [hq.eventually_lt_const (half_pos (dist_pos.mpr hxy))] with n hn
      intro _
      apply Metric.closedBall_disjoint_closedBall
      linarith
  obtain ⟨n, hnε, hnAt, hnSep⟩ := ((hq.eventually_lt_const hε).and (hAt.and hSep)).exists
  refine ⟨fun _ => q n, ?_, hnSep⟩
  intro x hx
  obtain ⟨hIn, hUpper⟩ := hnAt x hx
  have hSingleton : ({x} : Set CoverAmbient) ⊆ H ∩ Metric.ball x (q n) :=
    Set.singleton_subset_iff.mpr ⟨ha x hx, Metric.mem_ball_self (hq0 n)⟩
  exact ⟨hq0 n, hnε, hIn, measure_mono hSingleton,
    (measure_mono (Set.inter_subset_right.trans Metric.ball_subset_closedBall)).trans hUpper⟩

private theorem d192_exact_limiting_mass_split
    (L : FiniteMeasure CoverAmbient) (H : Set CoverAmbient) (atoms : Finset CoverAmbient)
    (r : CoverAmbient → ℝ) (hH : MeasurableSet H)
    (hDis : ∀ x ∈ atoms, ∀ y ∈ atoms, x ≠ y →
      Disjoint (Metric.closedBall x (r x)) (Metric.closedBall y (r y))) :
    let removed := ⋃ x ∈ atoms, Metric.ball x (r x)
    let residual := H \ removed
    (L : Measure CoverAmbient) H = (L : Measure CoverAmbient) residual +
      ∑ x ∈ atoms, (L : Measure CoverAmbient) (H ∩ Metric.ball x (r x)) := by
  let U := ⋃ x ∈ atoms, Metric.ball x (r x)
  change (L : Measure CoverAmbient) H = (L : Measure CoverAmbient) (H \ U) +
    ∑ x ∈ atoms, (L : Measure CoverAmbient) (H ∩ Metric.ball x (r x))
  have hU : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hInter : H ∩ U = ⋃ x ∈ atoms, H ∩ Metric.ball x (r x) := by
    simp only [U, Set.inter_iUnion]
  have hPair : Set.PairwiseDisjoint (↑atoms : Set CoverAmbient)
      (fun x => H ∩ Metric.ball x (r x)) := by
    intro x hx y hy hxy
    exact (hDis x hx y hy hxy).mono (Set.inter_subset_right.trans Metric.ball_subset_closedBall)
      (Set.inter_subset_right.trans Metric.ball_subset_closedBall)
  have hSum : (L : Measure CoverAmbient) (H ∩ U) =
      ∑ x ∈ atoms, (L : Measure CoverAmbient) (H ∩ Metric.ball x (r x)) := by
    rw [hInter]
    exact measure_biUnion_finset hPair (fun _ _ => hH.inter Metric.isOpen_ball.measurableSet)
  rw [← hSum]
  exact (measure_sdiff_add_inter (μ := (L : Measure CoverAmbient)) H hU.measurableSet).symm


private theorem d192_residual_finite_same_ball_cover
    (L : FiniteMeasure CoverAmbient) (m : ℕ → FiniteMeasure CoverAmbient)
    (H K : Set CoverAmbient) (atoms : Finset CoverAmbient) (r : CoverAmbient → ℝ)
    (ε δ : ℝ) (hε : 0 < ε) (hH : IsCompact H)
    (hr : ∀ x ∈ atoms, 0 < r x)
    (hNonatom : ∀ x ∈ H, x ∉ atoms → ∃ a > 0, Metric.closedBall x a ⊆ interior K ∧
      (L : Measure CoverAmbient) (Metric.closedBall x a) < ENNReal.ofReal δ ∧
      ∀ᶠ n in atTop, (m n : Measure CoverAmbient) (Metric.closedBall x a) < ENNReal.ofReal δ) :
    ∃ (ρ : CoverAmbient → ℝ) (good : Finset CoverAmbient),
      let residual := H \ ⋃ x ∈ atoms, Metric.ball x (r x)
      IsCompact residual ∧
      (∀ y ∈ good, y ∈ residual ∧ 0 < ρ y ∧ ρ y < ε ∧
        Metric.closedBall y (ρ y) ⊆ interior K ∧
        Disjoint (Metric.closedBall y (ρ y)) (↑atoms : Set CoverAmbient) ∧
        (L : Measure CoverAmbient) (Metric.closedBall y (ρ y)) < ENNReal.ofReal δ) ∧
      residual ⊆ ⋃ y ∈ good, Metric.ball y (ρ y) ∧
      (∀ᶠ n in atTop, ∀ y ∈ good,
        (m n : Measure CoverAmbient) (Metric.closedBall y (ρ y)) < ENNReal.ofReal δ) := by
  classical
  let removed := ⋃ x ∈ atoms, Metric.ball x (r x)
  let W := H \ removed
  have hRemoved : IsOpen removed := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hW : IsCompact W := hH.diff hRemoved
  have hWNon (x : W) : (x : CoverAmbient) ∉ atoms := by
    intro hx
    have hmem : (x : CoverAmbient) ∈ removed := Set.mem_iUnion.mpr
      ⟨(x : CoverAmbient), Set.mem_iUnion.mpr
        ⟨hx, Metric.mem_ball_self (hr (x : CoverAmbient) hx)⟩⟩
    exact x.property.2 hmem
  have hAtomsClosed : IsClosed (↑atoms : Set CoverAmbient) := atoms.finite_toSet.isClosed
  have hEach (x : W) : ∃ t : ℝ, 0 < t ∧ t < ε ∧
      Metric.closedBall (x : CoverAmbient) t ⊆ interior K ∧
      Disjoint (Metric.closedBall (x : CoverAmbient) t) (↑atoms : Set CoverAmbient) ∧
      (L : Measure CoverAmbient) (Metric.closedBall (x : CoverAmbient) t) < ENNReal.ofReal δ ∧
      ∀ᶠ n in atTop,
        (m n : Measure CoverAmbient) (Metric.closedBall (x : CoverAmbient) t) < ENNReal.ofReal δ := by
    obtain ⟨a, ha0, haK, haMass, haEv⟩ :=
      hNonatom x x.property.1 (hWNon x)
    obtain ⟨b, hb0, hbAvoid⟩ :=
      (Metric.isOpen_iff.mp hAtomsClosed.isOpen_compl) x (hWNon x)
    obtain ⟨t, ht0, ht⟩ := exists_between (lt_min hε (lt_min ha0 hb0))
    have htε : t < ε := ht.trans_le (min_le_left _ _)
    have hta : t < a := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have htb : t < b := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have htOld : Metric.closedBall (x : CoverAmbient) t ⊆ Metric.closedBall x a :=
      Metric.closedBall_subset_closedBall hta.le
    have htAvoid : Metric.closedBall (x : CoverAmbient) t ⊆ (↑atoms : Set CoverAmbient)ᶜ :=
      (Metric.closedBall_subset_ball htb).trans hbAvoid
    have htDis : Disjoint (Metric.closedBall (x : CoverAmbient) t) (↑atoms : Set CoverAmbient) :=
      Set.disjoint_left.mpr fun z hz hza => htAvoid hz hza
    exact ⟨t, ht0, htε, htOld.trans haK, htDis,
      (measure_mono htOld).trans_lt haMass,
      haEv.mono fun n hn => (measure_mono htOld).trans_lt hn⟩
  choose ρ₀ hρ₀ using hEach
  let ρ : CoverAmbient → ℝ := fun x => if h : x ∈ W then ρ₀ ⟨x, h⟩ else 1
  let U : W → Set CoverAmbient := fun x => Metric.ball (x : CoverAmbient) (ρ x)
  have hρ (x : W) : ρ x = ρ₀ x := by simp [ρ, x.property]
  have hCover : W ⊆ ⋃ x : W, U x := by
    intro x hx
    let z : W := ⟨x, hx⟩
    have hRadius : 0 < ρ x := by
      change 0 < ρ z
      rw [hρ z]
      exact (hρ₀ z).1
    exact Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self hRadius⟩
  obtain ⟨F, hF⟩ := hW.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hCover
  let good := F.map (Function.Embedding.subtype (· ∈ W))
  have hGoodW (y : CoverAmbient) (hy : y ∈ good) : y ∈ W := by
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hy
    have hxy : (x : CoverAmbient) = y := hx
    exact hxy ▸ x.property
  have hGoodInfo (y : CoverAmbient) (hy : y ∈ good) :
      0 < ρ y ∧ ρ y < ε ∧ Metric.closedBall y (ρ y) ⊆ interior K ∧
      Disjoint (Metric.closedBall y (ρ y)) (↑atoms : Set CoverAmbient) ∧
      (L : Measure CoverAmbient) (Metric.closedBall y (ρ y)) < ENNReal.ofReal δ ∧
      ∀ᶠ n in atTop, (m n : Measure CoverAmbient) (Metric.closedBall y (ρ y)) < ENNReal.ofReal δ := by
    have h := hρ₀ ⟨y, hGoodW y hy⟩
    simpa only [ρ, dif_pos (hGoodW y hy)] using h
  refine ⟨ρ, good, hW, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨h₁, h₂, h₃, h₄, h₅, _⟩ := hGoodInfo y hy
    exact ⟨hGoodW y hy, h₁, h₂, h₃, h₄, h₅⟩
  · intro z hz
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hF hz)
    obtain ⟨hxF, hzU⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨(x : CoverAmbient), Set.mem_iUnion.mpr
      ⟨Finset.mem_map.mpr ⟨x, hxF, rfl⟩, hzU⟩⟩
  · refine (Filter.eventually_all_finset good).2 fun y hy => ?_
    obtain ⟨_, _, _, _, _, hEv⟩ := hGoodInfo y hy
    exact hEv


theorem the_same_separator_atom_excisions_have_their_actual_good_physical_ball_cover :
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
                    (∀ ε : ℝ, 0 < ε →
                      ∃ (r ρ : V → ℝ) (good : Finset V),
                        let removed := ⋃ x ∈ atoms, Metric.ball x (r x)
                        let residual := H \ removed
                        (∀ x ∈ atoms, 0 < r x ∧ r x < ε ∧
                          Metric.closedBall x (r x) ⊆ interior Kwin ∧
                          (limitMeasure : Measure V) {x} ≤
                            (limitMeasure : Measure V) (H ∩ Metric.ball x (r x)) ∧
                          (limitMeasure : Measure V) (H ∩ Metric.ball x (r x)) ≤
                            (limitMeasure : Measure V) {x} + ENNReal.ofReal ε) ∧
                        (∀ x ∈ atoms, ∀ y ∈ atoms, x ≠ y →
                          Disjoint (Metric.closedBall x (r x)) (Metric.closedBall y (r y))) ∧
                        IsCompact residual ∧
                        (∀ y ∈ good, y ∈ residual ∧ 0 < ρ y ∧ ρ y < ε ∧
                          Metric.closedBall y (ρ y) ⊆ interior Kwin ∧
                          Disjoint (Metric.closedBall y (ρ y)) (↑atoms : Set V) ∧
                          (limitMeasure : Measure V) (Metric.closedBall y (ρ y)) < ENNReal.ofReal δ) ∧
                        residual ⊆ ⋃ y ∈ good, Metric.ball y (ρ y) ∧
                        (∀ᶠ n in atTop, ∀ y ∈ good,
                          (m (κ₂ n) : Measure V) (Metric.closedBall y (ρ y)) < ENNReal.ofReal δ) ∧
                        (∀ n y, y ∈ good →
                          let k := κ₂ n
                          let p := movingCenter C (κ k) + s k • y
                          let t := s k * ρ y
                          0 < t ∧ t / s k < ε ∧
                          normalizeAt C (κ k) (s k) ⁻¹' Metric.closedBall y (ρ y) =
                            Metric.closedBall p t ∧
                          (m k : Measure V) (Metric.closedBall y (ρ y)) =
                            μ (subseq (κ k)) (Metric.closedBall p t)) ∧
                        (limitMeasure : Measure V) H =
                          (limitMeasure : Measure V) residual +
                            ∑ x ∈ atoms, (limitMeasure : Measure V) (H ∩ Metric.ball x (r x))) ∧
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
      ε, R, hCutPos, hε, hR, hEach, hSiblings, hDeckCover⟩ :=
    OriginalPositiveSeparatorWindowsHaveTheirActualMeasureLimitsAndAtoms.the_same_positive_separator_windows_have_their_actual_measures_and_atoms
      I J ν ell E μ e axis physical center radius basePoint deckIndex
      hν hE hMass hFloor hProtected hFibers hRadius hBase hSeparated hDeckOne hDeckMul hDeck
  refine ⟨hJ, hI, hProtectedSum, O, subseq, r, b, limRadius, y, children,
    hSubseq, hOriginal, hOne, hMul, hLiftOne, hLiftMul, hParents, hDeckParents,
    ε, R, hCutPos, hε, hR, ?_, hSiblings, hDeckCover⟩
  intro P C hEdge
  obtain ⟨hError, hRatio, hValidEventually, hExcision, hBand, hSup, hExist⟩ := hEach P C hEdge
  refine ⟨hError, hRatio, hValidEventually, hExcision, hBand, hSup, ?_⟩
  intro hFail
  obtain ⟨η, κ, s, hη, hκ, hSubκ, hs, hChild, hPar, m, κ₂, L, hκ₂, hSubκ₂,
      hM, hL, hSupp, hBound, hPositive, hThreshold⟩ := hExist hFail
  refine ⟨η, κ, s, hη, hκ, hSubκ, hs, hChild, hPar, m, κ₂, L, hκ₂, hSubκ₂,
    hM, hL, hSupp, hBound, hPositive, ?_⟩
  intro δ hδ
  obtain ⟨atoms, hAtoms, hNonatom, hBranches⟩ := hThreshold δ hδ
  refine ⟨atoms, hAtoms, hNonatom, ?_, hBranches⟩
  intro ε' hε'
  let c := Real.exp 1
  let H : Set CoverAmbient := Metric.closedBall 0 c \ Metric.ball 0 c⁻¹
  let Kwin : Set CoverAmbient := Metric.closedBall 0 (2 * c) \ Metric.ball 0 (c⁻¹ / 2)
  obtain ⟨hH, hHI⟩ := d192_exact_shell c (Real.exp_pos _)
  obtain ⟨rA, hrA, hDis⟩ := d192_small_disjoint_atom_excisions L H Kwin atoms ε' hε' hHI
    (fun x hx => ((hAtoms x).1 hx).1)
  obtain ⟨ρ, good, hW, hGood, hCover, hEventually⟩ :=
    d192_residual_finite_same_ball_cover L (m ∘ κ₂) H Kwin atoms rA ε' δ hε' hH
      (fun x hx => (hrA x hx).1) hNonatom
  refine ⟨rA, ρ, good, hrA, hDis, hW, hGood, hCover, hEventually, ?_, ?_⟩
  · intro n x hx
    let k := κ₂ n
    let p₀ := b C (subseq (κ k))
    have hScale : 0 < s k := (hs k).1.1
    obtain ⟨_, hρPos, hρLt, hInside, _, _⟩ := hGood x hx
    obtain ⟨hPre, hMap⟩ :=
      d192_original_physical_closed_ball (μ (subseq (κ k))) p₀ x (s k) (ρ x) hScale
    have hRestricted : (m k : Measure CoverAmbient) (Metric.closedBall x (ρ x)) =
        μ (subseq (κ k)) (Metric.closedBall (p₀ + s k • x) (s k * ρ x)) := by
      rw [hM k, Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
        Set.inter_eq_left.mpr (hInside.trans interior_subset)]
      exact hMap
    have hRel : s k * ρ x / s k < ε' := by
      rw [mul_comm (s k) (ρ x), mul_div_cancel_right₀ _ hScale.ne']
      exact hρLt
    exact ⟨mul_pos hScale hρPos, hRel, hPre, hRestricted⟩
  · exact d192_exact_limiting_mass_split L H atoms rA hH.isClosed.measurableSet hDis

#print axioms the_same_separator_atom_excisions_have_their_actual_good_physical_ball_cover

end KnotHolonomy.ProofExecution20261113.OriginalSeparatorAtomsAndResidualHaveTheirActualPhysicalBallCover
