import KnotHolonomy.Family.PeriodicCircleCurve
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Explicit finite smooth arc concatenation. The only geometric inputs are
actual arcs, their positive clock lengths, regularity, matching seam germs and
closed-piece incidence. No circle embedding is an input. -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped BigOperators Manifold ContDiff

namespace KnotHolonomy.Geometry.FiniteRegularArcCircle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual finite arc data, with ordinary derivatives in the specified ambient model. -/
structure Data (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  two_le : 2 ≤ n
  length : Fin n → ℝ
  length_pos : ∀ i, 0 < length i
  arc : Fin n → ℝ → E
  arc_smooth : ∀ i, ContDiff ℝ ∞ (arc i)
  arc_regular : ∀ i s, s ∈ Icc 0 (length i) → deriv (arc i) s ≠ 0
  seam : ∀ i, (fun s => arc i (length i + s)) =ᶠ[𝓝 0] arc (finRotate n i)
  incidence : ∀ i j s t, s ∈ Icc 0 (length i) → t ∈ Icc 0 (length j) →
    arc i s = arc j t →
    (i = j ∧ s = t) ∨
    (j = finRotate n i ∧ s = length i ∧ t = 0) ∨
    (i = finRotate n j ∧ s = 0 ∧ t = length j)

namespace Data

variable {n : ℕ} (D : Data n E)

/-- The literal first index. -/
def first : Fin n := ⟨0, by have h := D.two_le; omega⟩

/-- The literal last index. -/
def last : Fin n := ⟨n - 1, by have h := D.two_le; omega⟩

/-- Zero-extension of the actual clock lengths for natural prefix sums. -/
def lengthAt (k : ℕ) : ℝ := if h : k < n then D.length ⟨k, h⟩ else 0

/-- Arc extension uses the actual first arc beyond the finite index range. -/
def arcAt (k : ℕ) : ℝ → E := if h : k < n then D.arc ⟨k, h⟩ else D.arc D.first

/-- Actual cumulative source clock before piece k. -/
def clock (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, D.lengthAt j

/-- The actual total period, computed from all finite arc lengths. -/
def period : ℝ := D.clock n

@[simp] theorem clock_zero : D.clock 0 = 0 := by simp [clock]

theorem clock_succ (k : ℕ) : D.clock (k + 1) = D.clock k + D.lengthAt k := by
  exact Finset.sum_range_succ _ _

@[simp] theorem lengthAt_eq (k : ℕ) (hk : k < n) : D.lengthAt k = D.length ⟨k, hk⟩ :=
  dite_eq_left hk

@[simp] theorem arcAt_eq (k : ℕ) (hk : k < n) : D.arcAt k = D.arc ⟨k, hk⟩ :=
  dite_eq_left hk

theorem lengthAt_nonneg (k : ℕ) : 0 ≤ D.lengthAt k := by
  unfold lengthAt
  split_ifs with hk
  · exact (D.length_pos ⟨k, hk⟩).le
  · exact le_rfl

theorem clock_mono : Monotone D.clock := by
  apply monotone_nat_of_le_succ
  intro k
  rw [clock_succ]
  linarith [D.lengthAt_nonneg k]

theorem clock_lt_succ (k : ℕ) (hk : k < n) : D.clock k < D.clock (k + 1) := by
  rw [clock_succ, lengthAt_eq D k hk]
  linarith [D.length_pos ⟨k, hk⟩]

theorem clock_strict {i j : ℕ} (hij : i < j) (hj : j ≤ n) : D.clock i < D.clock j :=
  (D.clock_lt_succ i (by omega)).trans_le (D.clock_mono (by omega))

theorem period_pos : 0 < D.period := by
  have h := D.clock_strict (i := 0) (j := n) (by have h := D.two_le; omega) le_rfl
  simpa only [clock_zero, period] using h

theorem period_eq_sum : D.period = ∑ i : Fin n, D.length i := by
  rw [period, clock, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  exact D.lengthAt_eq i.val i.isLt

theorem next_of_lt (k : ℕ) (hk : k + 1 < n) :
    finRotate n ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
  cases n with
  | zero => omega
  | succ N => exact finRotate_of_lt (by omega)

theorem next_last : finRotate n D.last = D.first := by
  cases n with
  | zero => have h := D.two_le; omega
  | succ N => simpa only [last, first, Nat.succ_sub_one] using (finRotate_last' (n := N))

/-- A piece translated to its actual cumulative clock. -/
def piece (k : ℕ) (t : ℝ) : E := D.arcAt k (t - D.clock k)

/-- The actual jump correction at an internal piece boundary. -/
def jump (k : ℕ) (t : ℝ) : E :=
  if D.clock (k + 1) ≤ t then D.piece (k + 1) t - D.piece k t else 0

/-- Finite telescoping implementation of the ordinary concatenation. -/
def rawCurve (t : ℝ) : E := D.piece 0 t + ∑ k ∈ Finset.range (n - 1), D.jump k t

private theorem smooth_germ_if_zero {g : ℝ → E} {a : ℝ}
    (hg : ContDiff ℝ ∞ g) (hz : g =ᶠ[𝓝 a] (fun _ => 0)) :
    ContDiff ℝ ∞ (fun t => if a ≤ t then g t else 0) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_trichotomy x a with hx | rfl | hx
  · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with t ht
    change t < a at ht
    exact ite_eq_right (not_le.mpr ht)
  · apply hg.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hz] with t ht
    split_ifs <;> simp_all
  · apply hg.contDiffAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with t ht
    change a < t at ht
    exact ite_eq_left ht.le

theorem piece_smooth (k : ℕ) : ContDiff ℝ ∞ (D.piece k) := by
  have ha : ContDiff ℝ ∞ (D.arcAt k) := by
    unfold arcAt
    split_ifs <;> exact D.arc_smooth _
  exact ha.comp (contDiff_id.sub contDiff_const)

theorem piece_seam (k : ℕ) (hk : k + 1 < n) :
    D.piece (k + 1) =ᶠ[𝓝 (D.clock (k + 1))] D.piece k := by
  have h := D.seam ⟨k, by omega⟩
  rw [next_of_lt k hk] at h
  have ht : Tendsto (fun t : ℝ => t - D.clock (k + 1))
      (𝓝 (D.clock (k + 1))) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t - D.clock (k + 1)) := by fun_prop
    simpa only [sub_self] using (hc.continuousAt (x := D.clock (k + 1))).tendsto
  filter_upwards [h.comp_tendsto ht] with t he
  unfold piece
  rw [D.arcAt_eq (k + 1) hk, D.arcAt_eq k (by omega)]
  have harg : D.length ⟨k, by omega⟩ + (t - D.clock (k + 1)) = t - D.clock k := by
    rw [D.clock_succ k, D.lengthAt_eq k (by omega)]
    ring
  dsimp only [Function.comp_def] at he
  rw [harg] at he
  exact he.symm

theorem jump_smooth (k : ℕ) (hk : k + 1 < n) : ContDiff ℝ ∞ (D.jump k) := by
  apply smooth_germ_if_zero ((D.piece_smooth (k + 1)).sub (D.piece_smooth k))
  filter_upwards [D.piece_seam k hk] with t ht
  simp only [ht, sub_self]

theorem rawCurve_smooth : ContDiff ℝ ∞ D.rawCurve := by
  apply (D.piece_smooth 0).add
  apply ContDiff.sum
  intro k hk
  exact D.jump_smooth k (by simp only [Finset.mem_range] at hk; omega)

/-- Above the last boundary of a prefix, its jump sum telescopes literally. -/
theorem prefix_telescope (k : ℕ) (t : ℝ) (ht : D.clock k ≤ t) :
    D.piece 0 t + ∑ j ∈ Finset.range k, D.jump j t = D.piece k t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht' : D.clock k ≤ t := (D.clock_mono (by omega)).trans ht
    rw [Finset.sum_range_succ, ← add_assoc, ih ht']
    simp only [jump, ite_eq_left ht]
    abel

/-- The finite formula chooses exactly the stated actual half-open piece. -/
theorem rawCurve_eq_piece (i : Fin n) (t : ℝ)
    (ht : t ∈ Ico (D.clock i.val) (D.clock (i.val + 1))) :
    D.rawCurve t = D.piece i.val t := by
  have hsub : Finset.range i.val ⊆ Finset.range (n - 1) := Finset.range_mono (by omega)
  have hsum : (∑ k ∈ Finset.range (n - 1), D.jump k t) =
      ∑ k ∈ Finset.range i.val, D.jump k t := by
    apply (Finset.sum_subset hsub ?_).symm
    intro k hk hki
    have hik : i.val ≤ k := by simpa only [Finset.mem_range, not_lt] using hki
    have hclock : t < D.clock (k + 1) := ht.2.trans_le (D.clock_mono (by omega))
    exact ite_eq_right (not_le.mpr hclock)
  rw [rawCurve, hsum]
  exact D.prefix_telescope i.val t ht.1

/-- Before the first internal boundary the raw formula is the actual first arc. -/
theorem rawCurve_eq_first (t : ℝ) (ht : t < D.clock 1) : D.rawCurve t = D.arc D.first t := by
  have hsum : (∑ k ∈ Finset.range (n - 1), D.jump k t) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hb : t < D.clock (k + 1) := ht.trans_le (D.clock_mono (by omega))
    exact ite_eq_right (not_le.mpr hb)
  simp only [rawCurve, hsum, add_zero, piece, clock_zero, sub_zero]
  exact congrFun (D.arcAt_eq 0 (by have h := D.two_le; omega)) t

/-- After the last internal boundary the formula is the actual last arc. -/
theorem rawCurve_eq_last (t : ℝ) (ht : D.clock (n - 1) ≤ t) :
    D.rawCurve t = D.arc D.last (t - D.clock (n - 1)) := by
  rw [rawCurve, D.prefix_telescope (n - 1) t ht]
  exact congrFun (D.arcAt_eq (n - 1) (by have h := D.two_le; omega)) _


/-- The actual positive cumulative clocks cover the complete fundamental domain. -/
theorem clock_cover (t : ℝ) (ht : t ∈ Ico 0 D.period) :
    ∃ i : Fin n, t ∈ Ico (D.clock i.val) (D.clock (i.val + 1)) := by
  have aux : ∀ k : ℕ, k ≤ n → t < D.clock k →
      ∃ i : ℕ, i < k ∧ t ∈ Ico (D.clock i) (D.clock (i + 1)) := by
    intro k
    induction k with
    | zero => intro hk h; simp only [clock_zero] at h; linarith [ht.1]
    | succ k ih =>
      intro hk h
      by_cases hprev : t < D.clock k
      · obtain ⟨i, hi, hit⟩ := ih (by omega) hprev
        exact ⟨i, by omega, hit⟩
      · exact ⟨k, by omega, le_of_not_gt hprev, h⟩
  obtain ⟨i, hi, hit⟩ := aux n le_rfl ht.2
  exact ⟨⟨i, hi⟩, hit⟩

/-- At each actual internal clock, matching germs give a full local arc formula. -/
theorem rawCurve_eventuallyEq_piece_start (i : Fin n) :
    D.rawCurve =ᶠ[𝓝 (D.clock i.val)] D.piece i.val := by
  by_cases hi : i.val = 0
  · have h01 := D.clock_lt_succ 0 (by have h := D.two_le; omega)
    rw [hi, clock_zero]
    filter_upwards [Iio_mem_nhds (by simpa only [clock_zero] using h01)] with t ht
    change t < D.clock 1 at ht
    rw [D.rawCurve_eq_first t ht]
    simp only [piece, clock_zero, sub_zero, arcAt_eq D 0 (by have h := D.two_le; omega)]
    rfl
  · have hp : i.val - 1 < n := by omega
    have hsucc : i.val - 1 + 1 = i.val := by omega
    have hlo : D.clock (i.val - 1) < D.clock i.val := D.clock_strict (by omega) (by omega)
    have hhi := D.clock_lt_succ i.val i.isLt
    have hseam := D.piece_seam (i.val - 1) (by omega)
    rw [hsucc] at hseam
    filter_upwards [Ioo_mem_nhds hlo hhi, hseam] with t ht he
    by_cases hcut : D.clock i.val ≤ t
    · exact D.rawCurve_eq_piece i t ⟨hcut, ht.2⟩
    · rw [D.rawCurve_eq_piece ⟨i.val - 1, hp⟩ t ⟨ht.1.le, by simpa only [hsucc] using lt_of_not_ge hcut⟩]
      exact he.symm

/-- Every half-open piece clock has the actual arc as a full smooth local model. -/
theorem rawCurve_eventuallyEq_piece (i : Fin n) (t : ℝ)
    (ht : t ∈ Ico (D.clock i.val) (D.clock (i.val + 1))) :
    D.rawCurve =ᶠ[𝓝 t] D.piece i.val := by
  by_cases he : t = D.clock i.val
  · subst t
    exact D.rawCurve_eventuallyEq_piece_start i
  · have hlo : D.clock i.val < t := lt_of_le_of_ne ht.1 (Ne.symm he)
    filter_upwards [Ioo_mem_nhds hlo ht.2] with u hu
    exact D.rawCurve_eq_piece i u ⟨hu.1.le, hu.2⟩

/-- The actual derivative on each half-open piece, including its initial seam. -/
theorem rawCurve_hasDerivAt (i : Fin n) (t : ℝ)
    (ht : t ∈ Ico (D.clock i.val) (D.clock (i.val + 1))) :
    HasDerivAt D.rawCurve (deriv (D.arc i) (t - D.clock i.val)) t := by
  have hd := ((D.arc_smooth i).differentiable (by simp) (t - D.clock i.val)).hasDerivAt
  have hh := hd.scomp_of_eq (h := fun u : ℝ => u - D.clock i.val) t
    ((hasDerivAt_id t).sub_const (D.clock i.val)) rfl
  have hpiece : HasDerivAt (D.piece i.val) (deriv (D.arc i) (t - D.clock i.val)) t := by
    unfold piece
    rw [D.arcAt_eq i.val i.isLt]
    simpa only [one_smul, Function.comp_def] using hh
  exact hpiece.congr_of_eventuallyEq (D.rawCurve_eventuallyEq_piece i t ht)

theorem rawCurve_regular (t : ℝ) (ht : t ∈ Ico 0 D.period) : deriv D.rawCurve t ≠ 0 := by
  obtain ⟨i, hi⟩ := D.clock_cover t ht
  rw [(D.rawCurve_hasDerivAt i t hi).deriv]
  apply D.arc_regular
  have hb := hi.2
  rw [D.clock_succ, D.lengthAt_eq i.val i.isLt] at hb
  constructor <;> linarith [hi.1]

/-- Actual closed-piece incidence gives injectivity on the half-open total clock. -/
theorem rawCurve_injOn : Set.InjOn D.rawCurve (Ico 0 D.period) := by
  intro t ht u hu he
  obtain ⟨i, hi⟩ := D.clock_cover t ht
  obtain ⟨j, hj⟩ := D.clock_cover u hu
  rw [D.rawCurve_eq_piece i t hi, D.rawCurve_eq_piece j u hj] at he
  have hb := hi.2
  have hc := hj.2
  rw [D.clock_succ, D.lengthAt_eq i.val i.isLt] at hb
  rw [D.clock_succ, D.lengthAt_eq j.val j.isLt] at hc
  have hsi : t - D.clock i.val ∈ Icc 0 (D.length i) := ⟨by linarith [hi.1], by linarith⟩
  have hsj : u - D.clock j.val ∈ Icc 0 (D.length j) := ⟨by linarith [hj.1], by linarith⟩
  have harc : D.arc i (t - D.clock i.val) = D.arc j (u - D.clock j.val) := by
    simpa only [piece, arcAt_eq D i.val i.isLt, arcAt_eq D j.val j.isLt] using he
  rcases D.incidence i j _ _ hsi hsj harc with ⟨hij, hs⟩ | ⟨_, hs, _⟩ | ⟨_, _, hs⟩
  · subst j
    linarith
  · linarith
  · linarith

/-- Matching actual seam germs also identify the literal endpoint values. -/
theorem arc_end (i : Fin n) : D.arc i (D.length i) = D.arc (finRotate n i) 0 := by
  simpa only [add_zero] using (D.seam i).self_of_nhds

/-- Literal evaluation on every closed source piece, including the final endpoint. -/
theorem rawCurve_arc (i : Fin n) (s : ℝ) (hs : s ∈ Icc 0 (D.length i)) :
    D.rawCurve (D.clock i.val + s) = D.arc i s := by
  by_cases hlt : s < D.length i
  · have ht : D.clock i.val + s ∈ Ico (D.clock i.val) (D.clock (i.val + 1)) := by
      rw [D.clock_succ, D.lengthAt_eq i.val i.isLt]
      constructor <;> linarith [hs.1]
    rw [D.rawCurve_eq_piece i _ ht]
    simp only [piece, arcAt_eq D i.val i.isLt, add_sub_cancel_left]
  · have he : s = D.length i := le_antisymm hs.2 (le_of_not_gt hlt)
    subst s
    by_cases hnext : i.val + 1 < n
    · let j : Fin n := ⟨i.val + 1, hnext⟩
      have ht : D.clock (i.val + 1) ∈ Ico (D.clock j.val) (D.clock (j.val + 1)) :=
        ⟨le_rfl, D.clock_lt_succ j.val j.isLt⟩
      rw [← D.lengthAt_eq i.val i.isLt, ← D.clock_succ, D.rawCurve_eq_piece j _ ht]
      rw [piece, D.arcAt_eq j.val j.isLt]
      simp only [j, sub_self]
      rw [← next_of_lt i.val hnext]
      simpa only [D.lengthAt_eq i.val i.isLt] using (D.arc_end i).symm
    · have hil : i.val = n - 1 := by omega
      rw [D.rawCurve_eq_last _ (by rw [hil]; linarith [D.length_pos i])]
      have hi : i = D.last := Fin.ext hil
      rw [← hi, ← hil]
      simp

theorem period_last : D.period = D.clock (n - 1) + D.length D.last := by
  have hn : n - 1 + 1 = n := by have h := D.two_le; omega
  have hc := D.clock_succ (n - 1)
  rw [hn, D.lengthAt_eq (n - 1) D.last.isLt] at hc
  exact hc

/-- The wrap germ is proved from the actual last-to-first arc germ. -/
theorem rawCurve_seam_eventually :
    (fun t => D.rawCurve (t + D.period)) =ᶠ[𝓝 0] D.rawCurve := by
  have hseam := D.seam D.last
  rw [D.next_last] at hseam
  have hfirst : (0 : ℝ) < D.clock 1 := by
    simpa only [clock_zero] using D.clock_lt_succ 0 D.first.isLt
  have hlast : D.clock (n - 1) - D.period < 0 := by
    rw [D.period_last]
    linarith [D.length_pos D.last]
  filter_upwards [hseam, Iio_mem_nhds hfirst, Ioi_mem_nhds hlast] with t he ht hl
  change t < D.clock 1 at ht
  change D.clock (n - 1) - D.period < t at hl
  rw [D.rawCurve_eq_first t ht, D.rawCurve_eq_last (t + D.period) (by linarith)]
  have harg : t + D.period - D.clock (n - 1) = D.length D.last + t := by
    rw [D.period_last]
    ring
  rw [harg]
  exact he

/-- A positive actual wrap collar extracted from the proved matching germ. -/
theorem rawCurve_seam : ∃ δ : ℝ, 0 < δ ∧
    ∀ t ∈ Ioo (-δ) δ, D.rawCurve (t + D.period) = D.rawCurve t := by
  obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.mp D.rawCurve_seam_eventually
  refine ⟨δ, hδ, fun t ht => hh ?_⟩
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ht

/-- Actual periodization of the explicit concatenation. -/
def periodicCurve : ℝ → E := Family.PeriodicCircleCurve.periodize D.period_pos D.rawCurve

variable [FiniteDimensional ℝ E]

theorem periodicCurve_periodic : Function.Periodic D.periodicCurve D.period :=
  Family.PeriodicCircleCurve.periodize_periodic D.period_pos D.rawCurve

theorem periodicCurve_smooth : ContDiff ℝ ∞ D.periodicCurve := by
  obtain ⟨δ, hδ, hseam⟩ := D.rawCurve_seam
  exact Family.PeriodicCircleCurve.periodize_contDiff D.period_pos D.rawCurve_smooth hδ hseam

theorem periodicCurve_regular (t : ℝ) : deriv D.periodicCurve t ≠ 0 := by
  obtain ⟨δ, hδ, hseam⟩ := D.rawCurve_seam
  unfold periodicCurve
  rw [Family.PeriodicCircleCurve.periodize_deriv D.period_pos D.rawCurve_smooth hδ hseam]
  apply D.rawCurve_regular
  simpa only [zero_add] using toIcoMod_mem_Ico D.period_pos 0 t

theorem periodicCurve_injective_mod (t u : ℝ) (h : D.periodicCurve t = D.periodicCurve u) :
    ∃ k : ℤ, t = u + k • D.period :=
  Family.PeriodicCircleCurve.periodize_injective_mod D.period_pos D.rawCurve_injOn h

/-- The actual quotient descent of the constructed periodic concatenation. -/
def circleCurve : Circle → E := Family.PeriodicCircleCurve.descend D.period_pos D.periodicCurve_periodic

theorem circleCurve_scaled_exp (t : ℝ) :
    D.circleCurve (Circle.exp (2 * Real.pi / D.period * t)) = D.periodicCurve t :=
  Family.PeriodicCircleCurve.descend_scaled_exp D.period_pos D.periodicCurve_periodic t

theorem circleCurve_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ D.circleCurve :=
  Family.PeriodicCircleCurve.descend_contMDiff D.period_pos D.periodicCurve_periodic D.periodicCurve_smooth

theorem circleCurve_injective : Function.Injective D.circleCurve :=
  Family.PeriodicCircleCurve.descend_injective D.period_pos D.periodicCurve_periodic
    D.periodicCurve_injective_mod

/-- Genuine native smooth embedding, derived from the actual finite arc inputs. -/
theorem circleCurve_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ D.circleCurve :=
  Family.PeriodicCircleCurve.descend_isSmoothEmbedding D.period_pos D.periodicCurve_periodic
    D.periodicCurve_smooth D.periodicCurve_regular D.periodicCurve_injective_mod

/-- Actual periodized and raw values agree on the entire closed fundamental clock. -/
theorem periodicCurve_eq_raw (t : ℝ) (ht : t ∈ Icc 0 D.period) :
    D.periodicCurve t = D.rawCurve t := by
  by_cases hlt : t < D.period
  · exact Family.PeriodicCircleCurve.periodize_eq_on_Ico D.period_pos D.rawCurve ⟨ht.1, hlt⟩
  · have he : t = D.period := le_antisymm ht.2 (le_of_not_gt hlt)
    subst t
    have hp := D.periodicCurve_periodic 0
    have hz := Family.PeriodicCircleCurve.periodize_eq_on_Ico D.period_pos D.rawCurve
      (t := 0) ⟨le_rfl, D.period_pos⟩
    have hs := D.rawCurve_seam_eventually.self_of_nhds
    simpa only [zero_add] using hp.trans (hz.trans hs.symm)

omit [FiniteDimensional ℝ E] in
/-- Every closed arc clock lies in the actual total closed clock. -/
theorem arc_clock_mem (i : Fin n) (s : ℝ) (hs : s ∈ Icc 0 (D.length i)) :
    D.clock i.val + s ∈ Icc 0 D.period := by
  have hlo : 0 ≤ D.clock i.val := by simpa only [clock_zero] using D.clock_mono (Nat.zero_le _)
  have hhi : D.clock (i.val + 1) ≤ D.period := D.clock_mono (by omega)
  rw [D.clock_succ, D.lengthAt_eq i.val i.isLt] at hhi
  constructor <;> linarith [hs.1, hs.2]

/-- The actual Circle source evaluates to each original closed arc. -/
theorem circleCurve_scaled_exp_arc (i : Fin n) (s : ℝ) (hs : s ∈ Icc 0 (D.length i)) :
    D.circleCurve (Circle.exp (2 * Real.pi / D.period * (D.clock i.val + s))) = D.arc i s := by
  rw [D.circleCurve_scaled_exp, D.periodicCurve_eq_raw _ (D.arc_clock_mem i s hs)]
  exact D.rawCurve_arc i s hs

/-- Literal image equality with the union of the original closed piece images. -/
theorem circleCurve_range : Set.range D.circleCurve = ⋃ i : Fin n, D.arc i '' Icc 0 (D.length i) := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨t, ht⟩ := Family.PeriodicCircleCurve.scaled_exp_surjective D.period_pos z
    let r := toIcoMod D.period_pos 0 t
    have hr : r ∈ Ico 0 D.period := by
      simpa only [zero_add] using toIcoMod_mem_Ico D.period_pos 0 t
    obtain ⟨i, hi⟩ := D.clock_cover r hr
    have hb := hi.2
    rw [D.clock_succ, D.lengthAt_eq i.val i.isLt] at hb
    have hs : r - D.clock i.val ∈ Icc 0 (D.length i) := ⟨by linarith [hi.1], by linarith⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i, r - D.clock i.val, hs, ?_⟩
    rw [← ht, D.circleCurve_scaled_exp]
    change D.arc i (r - D.clock i.val) = D.rawCurve r
    have hv : D.rawCurve r = D.arc i (r - D.clock i.val) := by
      simpa only [piece, arcAt_eq D i.val i.isLt] using D.rawCurve_eq_piece i r hi
    exact hv.symm
  · intro hp
    obtain ⟨i, s, hs, he⟩ := Set.mem_iUnion.mp hp
    refine ⟨Circle.exp (2 * Real.pi / D.period * (D.clock i.val + s)), ?_⟩
    exact (D.circleCurve_scaled_exp_arc i s hs).trans he
end Data

end KnotHolonomy.Geometry.FiniteRegularArcCircle