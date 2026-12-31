import KnotHolonomy.ProofExecution20261113.OriginalTheLastConnectedEndSelectsOneRealQuaternionSign
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Compactness.Compact

noncomputable section
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Quat" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFailingUnitControlsTheWholeConnectedChainOfReadings

open private variation_on_chart oscillation_on_chart from
  KnotHolonomy.ProofExecution20261113.OriginalTheLastConnectedEndSelectsOneRealQuaternionSign

/- The scaling is outside the real reading. The row hypothesis, in contrast,
uses the square of the same scale. A common lift is unnecessary. -/
private lemma scaled_readings
    {L K ρ : ℝ} {c : E4} {O : Set E4} {W : E4 → Quat}
    {B T A : Fin 4 → E4 → Quat}
    (hL : 0 < L) (hK : 0 ≤ K)
    (hO : IsOpen O) (hρ : ρ ≤ 1) (hsub : Metric.closedBall c ρ ⊆ O)
    (hd : ContDiffOn ℝ 1 W O)
    (hrows : ∀ z ∈ Metric.closedBall c ρ, ‖W z‖ ≤ 2 ∧
      ∀ j, ‖(L ^ 2) • T j z‖ ≤ K ∧ ‖(L ^ 2) • A j z‖ ≤ K ∧
        fderiv ℝ W z (EuclideanSpace.single j (1 : ℝ)) =
          T j z - B j z * W z + W z * (B j z + A j z))
    {y z : E4} (hy : y ∈ Metric.closedBall c ρ) (hz : z ∈ Metric.closedBall c ρ) :
    |L * (W y).re - L * (W z).re| ≤ 24 * K / L := by
  have hv := variation_on_chart hL hO hsub hd hrows
  have hos := oscillation_on_chart hK hρ hv hy hz
  rw [← mul_sub, abs_mul, abs_of_pos hL]
  calc
    L * |(W y).re - (W z).re| ≤ L * (24 * (K / L ^ 2)) :=
      mul_le_mul_of_nonneg_left hos hL.le
    _ = 24 * K / L := by field_simp

private lemma small_ratio {L : ℕ → ℕ} (hlim : Tendsto L atTop atTop)
    (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 24 * K / (L n : ℝ) < δ := by
  have hreal : Tendsto (fun n => (L n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hlim
  filter_upwards [hreal.eventually (eventually_gt_atTop (24 * K / δ)),
    hreal.eventually (eventually_gt_atTop 0)] with n hn hpos
  rw [div_lt_iff₀ hpos, mul_comm δ]
  exact (div_lt_iff₀ hδ).mp hn

/- U can depend on the point and on the moving index. Its lifts and even
the chart itself may vary with n. Only U is kept when δ is reduced. -/
private def small_on_neighborhoods {X Y : Type} [TopologicalSpace Y]
    (ι : X → Y) (a : ℕ → X → ℝ) : Prop :=
  ∀ p : Y, ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x y : X,
      ι x ∈ U → ι y ∈ U → |a n x - a n y| < δ

private lemma limits_nearby {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : X → Y} (hi : Continuous ι) {a : ℕ → X → ℝ}
    (h : small_on_neighborhoods ι a) (x : X) :
    ∀ᶠ y in 𝓝 x, Tendsto (fun n => a n y - a n x) atTop (𝓝 0) := by
  obtain ⟨U, ho, hx, hU⟩ := h (ι x)
  filter_upwards [(ho.preimage hi).mem_nhds (show x ∈ ι ⁻¹' U from hx)] with y hy
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hU δ hδ] with n hn
  rw [Real.dist_eq, sub_zero]
  exact hn y x hy hx

/- Membership in Z is locally constant even though none of the readings
is assumed continuous. Preconnectedness propagates it from x₀. -/
private lemma limits_from_base {X Y : Type} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] {ι : X → Y} (hi : Continuous ι) {a : ℕ → X → ℝ}
    (h : small_on_neighborhoods ι a) (x₀ : X) :
    ∀ x : X, Tendsto (fun n => a n x - a n x₀) atTop (𝓝 0) := by
  let Z := {x : X | Tendsto (fun n => a n x - a n x₀) atTop (𝓝 0)}
  have stable (x : X) : ∀ᶠ y in 𝓝 x, y ∈ Z ↔ x ∈ Z := by
    filter_upwards [limits_nearby hi h x] with y hy
    constructor
    · intro hzy
      change Tendsto (fun n => a n y - a n x₀) atTop (𝓝 0) at hzy
      change Tendsto (fun n => a n x - a n x₀) atTop (𝓝 0)
      simpa only [sub_sub_sub_cancel_left, sub_zero] using hzy.sub hy
    · intro hzx
      change Tendsto (fun n => a n x - a n x₀) atTop (𝓝 0) at hzx
      change Tendsto (fun n => a n y - a n x₀) atTop (𝓝 0)
      simpa only [sub_add_sub_cancel, add_zero] using hy.add hzx
  have ho : IsOpen Z := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact (stable x).mono fun _ he => he.mpr hx
  have hc : IsOpen Zᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact (stable x).mono fun _ he hy => hx (he.mp hy)
  have hz : x₀ ∈ Z := by
    change Tendsto (fun n => a n x₀ - a n x₀) atTop (𝓝 0)
    simp only [sub_self]
    exact tendsto_const_nhds
  have hall : (univ : Set X) ⊆ Z :=
    isPreconnected_univ.subset_left_of_subset_union ho hc disjoint_compl_right
      (by simp) ⟨x₀, mem_univ _, hz⟩
  exact fun x => hall (mem_univ x)

/- At p outside the range, a neighborhood can still meet the range.
Use one fixed preimage anywhere in U in that case. -/
private lemma near_compact_point {X Y : Type} [TopologicalSpace Y]
    {ι : X → Y} {a : ℕ → X → ℝ}
    (h : small_on_neighborhoods ι a) (x₀ : X)
    (hz : ∀ x : X, Tendsto (fun n => a n x - a n x₀) atTop (𝓝 0))
    (p : Y) :
    ∀ᶠ z : ℕ × Y in atTop ×ˢ 𝓝 p,
      ∀ x : X, ι x = z.2 → |a z.1 x - a z.1 x₀| < 1 / 16 := by
  obtain ⟨U, ho, hp, hU⟩ := h p
  let P := fun n => ∀ x : X, ι x ∈ U → |a n x - a n x₀| < 1 / 16
  have hev : ∀ᶠ n in atTop, P n := by
    by_cases he : ∃ y : X, ι y ∈ U
    · obtain ⟨y, hy⟩ := he
      have hbase := Metric.tendsto_nhds.mp (hz y) (1 / 32) (by norm_num)
      filter_upwards [hbase, hU (1 / 32) (by norm_num)] with n hn hpair
      rw [Real.dist_eq, sub_zero] at hn
      intro x hx
      calc
        |a n x - a n x₀| ≤ |a n x - a n y| + |a n y - a n x₀| :=
          abs_sub_le _ _ _
        _ < 1 / 32 + 1 / 32 := add_lt_add (hpair x y hx hy) hn
        _ = 1 / 16 := by norm_num
    · exact Eventually.of_forall fun _ x hx => (he ⟨x, hx⟩).elim
  refine eventually_prod_iff.mpr ⟨P, hev, fun y => y ∈ U, ho.mem_nhds hp, ?_⟩
  intro n hn y hy x hxy
  change ι x = y at hxy
  exact hn x (by rw [hxy]; exact hy)

private lemma uniform_readings {X Y : Type} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {ι : X → Y} (hi : Continuous ι)
    {a : ℕ → X → ℝ} (h : small_on_neighborhoods ι a) :
    ∀ᶠ n in atTop, ∀ x y : X, |a n x - a n y| ≤ 1 / 8 := by
  by_cases he : Nonempty X
  · obtain ⟨x₀⟩ := he
    have hz := limits_from_base hi h x₀
    let R := fun (n : ℕ) (p : Y) =>
      ∀ x : X, ι x = p → |a n x - a n x₀| < 1 / 16
    have hh : ∀ p ∈ (univ : Set Y), ∀ᶠ z : ℕ × Y in atTop ×ˢ 𝓝 p, R z.1 z.2 :=
      fun p _ => near_compact_point h x₀ hz p
    have hK : IsCompact (univ : Set Y) := isCompact_univ
    simp only [← eventually_iSup, ← hK.prod_nhdsSet_eq_biSup] at hh
    have hall : ∀ᶠ n in atTop, ∀ p ∈ (univ : Set Y), R n p :=
      hh.curry.mono fun _ hn => hn.self_of_nhdsSet
    filter_upwards [hall] with n hn
    intro x y
    have hx := hn (ι x) (mem_univ _) x rfl
    have hy := hn (ι y) (mem_univ _) y rfl
    rw [abs_sub_comm (a n y)] at hy
    calc
      |a n x - a n y| ≤ |a n x - a n x₀| + |a n x₀ - a n y| := abs_sub_le _ _ _
      _ ≤ 1 / 16 + 1 / 16 := add_le_add hx.le hy.le
      _ = 1 / 8 := by norm_num
  · exact Eventually.of_forall fun _ x => (he ⟨x⟩).elim

/- Select once, before invoking the chart hypothesis. If there is no
failure the index zero is admissible because each length is positive. -/
private lemma one_index {L : ℕ → ℕ} (hL : ∀ n, 0 < L n)
    (P : ℕ → ℕ → Prop) :
    ∃ d : ℕ → ℕ, (∀ n, d n < L n) ∧
      ∀ n, P n (d n) → ∀ j, j < L n → P n j := by
  have h (n : ℕ) : ∃ i, i < L n ∧ (P n i → ∀ j, j < L n → P n j) := by
    by_cases he : ∃ j, j < L n ∧ ¬P n j
    · obtain ⟨j, hj, hbad⟩ := he
      exact ⟨j, hj, fun hgood => (hbad hgood).elim⟩
    · refine ⟨0, hL n, ?_⟩
      intro _ j hj
      by_contra hbad
      exact he ⟨j, hj, hbad⟩
  choose d hd ht using h
  exact ⟨d, hd, ht⟩

/- The shared reading at each step may come from two unrelated points.
The induction allows the current point to be arbitrary. -/
private lemma sum_along_chain {X : Type} {l : ℕ} (a : ℕ → X → ℝ)
    (hadj : ∀ d, d + 1 < l → ∃ x y, a d x = a (d + 1) y)
    (hos : ∀ d, d < l → ∀ x y, |a d x - a d y| ≤ 1 / 8)
    (x₀ : X) :
    ∀ d, d < l → ∀ x, |a d x - a 0 x₀| ≤ ((d : ℝ) + 1) / 8 := by
  intro d
  induction d with
  | zero =>
    intro hd x
    simpa only [Nat.cast_zero, zero_add] using hos 0 hd x x₀
  | succ d ih =>
    intro hd x
    obtain ⟨y, z, heq⟩ := hadj d hd
    have hy := ih (Nat.lt_of_succ_lt hd) y
    rw [heq] at hy
    calc
      |a (d + 1) x - a 0 x₀| ≤
          |a (d + 1) x - a (d + 1) z| + |a (d + 1) z - a 0 x₀| :=
        abs_sub_le _ _ _
      _ ≤ 1 / 8 + ((d : ℝ) + 1) / 8 := add_le_add (hos _ hd x z) hy
      _ = (((d + 1 : ℕ) : ℝ) + 1) / 8 := by push_cast; ring

/- The only length used in cancelling the scale is the length of this
particular chain. The endpoint d = l - 1 is allowed. -/
private lemma remove_scale {l d : ℕ} {u v : ℝ}
    (hl : 0 < l) (hd : d < l)
    (h : |(l : ℝ) * u - (l : ℝ) * v| ≤ ((d : ℝ) + 1) / 8) :
    |u - v| ≤ 1 / 8 := by
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hlen : (d : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hd
  apply le_of_mul_le_mul_left _ hl'
  calc
    (l : ℝ) * |u - v| = |(l : ℝ) * u - (l : ℝ) * v| := by
      rw [← mul_sub, abs_mul, abs_of_pos hl']
    _ ≤ ((d : ℝ) + 1) / 8 := h
    _ ≤ (l : ℝ) * (1 / 8) := by linarith

private lemma sign_of_chain {X : Type} {l : ℕ} (hl : 0 < l) (w : ℕ → X → Quat)
    (hadj : ∀ d, d + 1 < l → ∃ x y, (w d x).re = (w (d + 1) y).re)
    (hos : ∀ d, d < l → ∀ x y, |(l : ℝ) * (w d x).re - (l : ℝ) * (w d y).re| ≤ 1 / 8) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ d, d < l → ∀ x, -(1 / 8 : ℝ) ≤ (ε • w d x).re := by
  by_cases he : Nonempty X
  · obtain ⟨x₀⟩ := he
    let a := fun d x => (l : ℝ) * (w d x).re
    have ha : ∀ d, d + 1 < l → ∃ x y, a d x = a (d + 1) y := by
      intro d hd
      obtain ⟨x, y, heq⟩ := hadj d hd
      exact ⟨x, y, congrArg (fun t => (l : ℝ) * t) heq⟩
    have hsum := sum_along_chain a ha hos x₀
    have hdist (d : ℕ) (hd : d < l) (x : X) :
        |(w d x).re - (w 0 x₀).re| ≤ 1 / 8 :=
      remove_scale hl hd (hsum d hd x)
    by_cases hpos : 0 ≤ (w 0 x₀).re
    · refine ⟨1, Or.inl rfl, ?_⟩
      intro d hd x
      rw [one_smul]
      linarith [(abs_le.mp (hdist d hd x)).1]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      intro d hd x
      rw [Quaternion.re_smul, smul_eq_mul, neg_one_mul]
      linarith [(abs_le.mp (hdist d hd x)).2]
  · exact ⟨1, Or.inl rfl, fun _ _ x => (he ⟨x⟩).elim⟩

theorem one_failing_unit_controls_the_whole_connected_chain_of_readings :
    ∀ (X Y : Type) [TopologicalSpace X] [PreconnectedSpace X]
      [TopologicalSpace Y] [CompactSpace Y] (ι : X → Y), Continuous ι →
    ∀ L : ℕ → ℕ, (∀ n, 0 < L n) → Tendsto L atTop atTop →
    ∀ w : ℕ → ℕ → X → Quat,
    (∀ n d : ℕ, d + 1 < L n →
      ∃ x y : X, (w n d x).re = (w n (d + 1) y).re) →
    (∀ d : ℕ → ℕ, (∀ n, d n < L n) → ∀ p : Y,
      ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n in atTop, ∃ (c : E4) (ρ : ℝ) (O : Set E4) (W : E4 → Quat)
        (B T A : Fin 4 → E4 → Quat),
        IsOpen O ∧ ρ ≤ 1 ∧ Metric.closedBall c ρ ⊆ O ∧ ContDiffOn ℝ 1 W O ∧
        (∀ z ∈ Metric.closedBall c ρ, ‖W z‖ ≤ 2 ∧
          ∀ j, ‖((L n : ℝ) ^ 2) • T j z‖ ≤ K ∧ ‖((L n : ℝ) ^ 2) • A j z‖ ≤ K ∧
            fderiv ℝ W z (EuclideanSpace.single j (1 : ℝ)) =
              T j z - B j z * W z + W z * (B j z + A j z)) ∧
        (∀ x : X, ι x ∈ U → ∃ z ∈ Metric.closedBall c ρ,
          (w n (d n) x).re = (W z).re)) →
    ∀ᶠ n in atTop, (∀ d : ℕ, d < L n → ∀ x y : X,
      |(L n : ℝ) * (w n d x).re - (L n : ℝ) * (w n d y).re| ≤ 1 / 8) ∧
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ d : ℕ, d < L n → ∀ x : X, -(1 / 8 : ℝ) ≤ (ε • w n d x).re := by
  intro X Y _ _ _ _ ι hi L hL hlim w hadj hcharts
  let P := fun n d => ∀ x y : X,
    |(L n : ℝ) * (w n d x).re - (L n : ℝ) * (w n d y).re| ≤ 1 / 8
  obtain ⟨d, hd, htest⟩ := one_index hL P
  let a := fun n x => (L n : ℝ) * (w n (d n) x).re
  have hlocal : small_on_neighborhoods ι a := by
    intro p
    obtain ⟨U, ho, hp, K, hK, hdata⟩ := hcharts d hd p
    refine ⟨U, ho, hp, ?_⟩
    intro δ hδ
    filter_upwards [hdata, small_ratio hlim K hδ] with n hn hr
    obtain ⟨c, ρ, O, W, B, T, A, hO, hρ, hsub, hdiff, hrows, hlift⟩ := hn
    have hpos : 0 < (L n : ℝ) := by exact_mod_cast hL n
    intro x y hx hy
    obtain ⟨z, hz, heq⟩ := hlift x hx
    obtain ⟨z', hz', heq'⟩ := hlift y hy
    dsimp only [a]
    rw [heq, heq']
    exact (scaled_readings hpos hK hO hρ hsub hdiff hrows hz hz').trans_lt hr
  have hselected : ∀ᶠ n in atTop, P n (d n) := uniform_readings hi hlocal
  filter_upwards [hselected] with n hn
  have hall := htest n hn
  exact ⟨hall, sign_of_chain (hL n) (w n) (hadj n) hall⟩

private theorem checkedExpected :
  ∀ (X Y : Type) [TopologicalSpace X] [PreconnectedSpace X]
      [TopologicalSpace Y] [CompactSpace Y] (ι : X → Y), Continuous ι →
    ∀ L : ℕ → ℕ, (∀ n, 0 < L n) → Tendsto L atTop atTop →
    ∀ w : ℕ → ℕ → X → Quat,
    (∀ n d : ℕ, d + 1 < L n →
      ∃ x y : X, (w n d x).re = (w n (d + 1) y).re) →
    (∀ d : ℕ → ℕ, (∀ n, d n < L n) → ∀ p : Y,
      ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n in atTop, ∃ (c : E4) (ρ : ℝ) (O : Set E4) (W : E4 → Quat)
        (B T A : Fin 4 → E4 → Quat),
        IsOpen O ∧ ρ ≤ 1 ∧ Metric.closedBall c ρ ⊆ O ∧ ContDiffOn ℝ 1 W O ∧
        (∀ z ∈ Metric.closedBall c ρ, ‖W z‖ ≤ 2 ∧
          ∀ j, ‖((L n : ℝ) ^ 2) • T j z‖ ≤ K ∧ ‖((L n : ℝ) ^ 2) • A j z‖ ≤ K ∧
            fderiv ℝ W z (EuclideanSpace.single j (1 : ℝ)) =
              T j z - B j z * W z + W z * (B j z + A j z)) ∧
        (∀ x : X, ι x ∈ U → ∃ z ∈ Metric.closedBall c ρ,
          (w n (d n) x).re = (W z).re)) →
    ∀ᶠ n in atTop, (∀ d : ℕ, d < L n → ∀ x y : X,
      |(L n : ℝ) * (w n d x).re - (L n : ℝ) * (w n d y).re| ≤ 1 / 8) ∧
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ d : ℕ, d < L n → ∀ x : X, -(1 / 8 : ℝ) ≤ (ε • w n d x).re := one_failing_unit_controls_the_whole_connected_chain_of_readings

end KnotHolonomy.ProofExecution20261113.OriginalOneFailingUnitControlsTheWholeConnectedChainOfReadings
