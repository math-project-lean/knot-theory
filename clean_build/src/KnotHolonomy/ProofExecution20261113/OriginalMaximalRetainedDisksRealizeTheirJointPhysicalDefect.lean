import KnotHolonomy.ProofExecution20261113.OriginalMaximalRetainedChargesControlAllFurtherSynchronizedClocks
import KnotHolonomy.ProofExecution20261113.OriginalSynchronizedRetainedBubblesAreQuantizedByTheirRelativeCentres
import KnotHolonomy.ProofExecution20261113.OriginalJointPhysicalBubbleChargesControlRelativeScales
import KnotHolonomy.ProofExecution20261113.OriginalRetainedChargeDeterminesItsPhysicalAnnularDefect
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalEnergyHasItsJointFirstHitPrefixDiagonal
import KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 36000000

namespace KnotHolonomy.ProofExecution20261113.OriginalMaximalRetainedDisksRealizeTheirJointPhysicalDefect

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
open OriginalRetainedChargeDeterminesItsPhysicalAnnularDefect
open OriginalPhysicalEnergyHasItsJointFirstHitPrefixDiagonal (a_strict_physical_cutoff_works_for_all_later_times)
open private d231_closed_eventual_upper d231_finite_open_eventual_lower from
  KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect
open OriginalJointPhysicalBubbleChargesControlRelativeScales
open OriginalSynchronizedRetainedBubblesAreQuantizedByTheirRelativeCentres
open OriginalMaximalRetainedChargesControlAllFurtherSynchronizedClocks

def rosterDisks (n : ℕ) (c : ℕ → B2895NativeRetainedChildParameters)
    (i : ℕ → ℕ → ℕ) (m : ℕ) (v : ℕ → ℝ) : Set E4 :=
  ⋃ h ∈ Finset.range n, chartDisk (c h) (i h m) (v h)

def rosterMass (pad : ℕ → FiniteMeasure E4) (p : E4) (clock : ℕ → ℕ) (n : ℕ)
    (c : ℕ → B2895NativeRetainedChildParameters) (i : ℕ → ℕ → ℕ)
    (m : ℕ) (u : ℝ) (v : ℕ → ℝ) : ℝ :=
  ((pad (clock m) : Measure E4) (Metric.closedBall p u \ rosterDisks n c i m v)).toReal

def maximalPhysicalRoster
    (source j : ℕ → ℕ) (e raw : ℕ → E4 → ℝ) (Y : ℕ → E4) (s : ℕ → ℝ)
    (x₀ : E4) (U Kwin : Set E4) (pad : ℕ → FiniteMeasure E4) (Λ : FiniteMeasure E4)
    (p : E4) (clock a : ℕ → ℕ) (n : ℕ) (c : ℕ → B2895NativeRetainedChildParameters)
    (i : ℕ → ℕ → ℕ) (ν : ℕ → Measure E4) (k : ℕ → ℤ) : Prop :=
  StrictMono a ∧ retainedRoster source j e raw Y s x₀ U Kwin pad Λ p (clock ∘ a) n c i ν k ∧
  (∀ N : ℕ, realizableCount source j e raw Y s x₀ U Kwin pad Λ p clock N → N ≤ n) ∧
  (4 * Real.pi ^ 2) * (n : ℝ) ≤ ∑ r ∈ Finset.range n, jointCharge (k r) ∧
  (∑ r ∈ Finset.range n, jointCharge (k r)) ≤ ((Λ : Measure E4) {p}).toReal ∧
  ∀ t : ℕ → ℕ, StrictMono t →
    (∀ r < n, synchronousPhysicalRead source j e raw Y s x₀ U Kwin pad Λ p
      ((clock ∘ a) ∘ t) (c r) (i r ∘ t) (ν r) (k r)) ∧
    ∀ (b : B2895NativeRetainedChildParameters) (l : ℕ → ℕ) («ω» : Measure E4) (h : ℤ),
      synchronousPhysicalRead source j e raw Y s x₀ U Kwin pad Λ p ((clock ∘ a) ∘ t)
        b l «ω» h →
      ∃ (D : ℝ) (C : ℕ → ℝ), 0 < D ∧ (∀ r < n, 1 ≤ C r) ∧
        ∀ᶠ m in atTop,
          (∃! r : ℕ, r < n ∧ centreRate b (c r) l (i r ∘ t) m ≤ D) ∧
          ∀ r < n, centreRate b (c r) l (i r ∘ t) m ≤ D →
            linkedAt b (c r) l (i r ∘ t) h (k r) D (C r) m

def uniformRosterEnergy (j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
    (raw : ℕ → E4 → ℝ) (pad : ℕ → FiniteMeasure E4) (Kwin U : Set E4) (p : E4)
    (clock : ℕ → ℕ) (n : ℕ) (c : ℕ → B2895NativeRetainedChildParameters)
    (i : ℕ → ℕ → ℕ) (Δ : ℝ) : Prop :=
  ∀ ε : ℕ → ℝ, (∀ l, 0 < ε l) → Tendsto ε atTop (𝓝 0) →
    ∃ r R : ℕ → ℝ, ∃ τ : ℕ → ℕ,
      StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧ StrictMono R ∧ Tendsto R atTop atTop ∧
      (∀ l, 0 < r l ∧ r l ≤ ε l ∧ 0 < R l ∧ (l : ℝ) ≤ R l) ∧ StrictMono τ ∧
      ∀ l m, τ l ≤ m → ∀ (u : ℝ) (v : ℕ → ℝ),
        r l / 2 ≤ u → u ≤ r l → (∀ h < n, R l ≤ v h ∧ v h ≤ 2 * R l) →
        let φ := fun x : E4 => Y (clock m) + s (clock m) • x
        let U₁ := rosterDisks n c i m v
        let D := Metric.closedBall p u \ U₁
        (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun h => chartDisk (c h) (i h m) (v h)) ∧
        U₁ ⊆ Metric.closedBall p u ∧ Metric.closedBall p u ⊆ Kwin ∧
        MeasurableSet D ∧ φ '' D ⊆ U ∧
        rosterMass pad p clock n c i m u v = (∫ x in φ '' D, raw (j (clock m)) x) ∧
        |rosterMass pad p clock n c i m u v - Δ| ≤ ε l

def rosterTwoEndBound (pad : ℕ → FiniteMeasure E4) (p : E4) (clock : ℕ → ℕ)
    (n : ℕ) (c : ℕ → B2895NativeRetainedChildParameters) (i : ℕ → ℕ → ℕ)
    (A : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ r R : ℝ, 0 < r ∧ 0 < R ∧
    ∀ᶠ m in atTop, ∀ (u : ℝ) (v : ℕ → ℝ), 0 < u → u ≤ r → (∀ h < n, R ≤ v h) →
      rosterMass pad p clock n c i m u v ≤ A + η

def physicalRosterLaw (j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
    (raw : ℕ → E4 → ℝ) (pad : ℕ → FiniteMeasure E4) (Kwin U : Set E4) (p : E4)
    (clock : ℕ → ℕ) (n : ℕ) (c : ℕ → B2895NativeRetainedChildParameters)
    (i : ℕ → ℕ → ℕ) (Δ : ℝ) : Prop :=
  uniformRosterEnergy j Y s raw pad Kwin U p clock n c i Δ ∧
  rosterTwoEndBound pad p clock n c i Δ ∧
  (∀ (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ),
    (∀ m, 0 < u m) → Tendsto u atTop (𝓝 0) →
    (∀ h < n, Tendsto (fun m => v m h) atTop atTop) →
    ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, rosterMass pad p clock n c i m (u m) (v m) ≤ Δ + η) ∧
  (rosterTwoEndBound pad p clock n c i 0 ↔ Δ = 0)

theorem roster_disks_are_measurable (n : ℕ) (c : ℕ → B2895NativeRetainedChildParameters)
    (i : ℕ → ℕ → ℕ) (m : ℕ) (v : ℕ → ℝ) :
    MeasurableSet (rosterDisks n c i m v) := by
  exact Finset.measurableSet_biUnion (Finset.range n)
    (fun h _ => the_original_chart_disk_is_measurable (c h) (i h m) (v h))

theorem roster_disks_are_monotone (n : ℕ) (c : ℕ → B2895NativeRetainedChildParameters)
    (i : ℕ → ℕ → ℕ) (m : ℕ) (v w : ℕ → ℝ) (h : ∀ a < n, v a ≤ w a) :
    rosterDisks n c i m v ⊆ rosterDisks n c i m w := by
  intro x hx
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
  obtain ⟨ha,hx⟩ := Set.mem_iUnion.mp ha
  exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,
    Set.image_mono (Metric.closedBall_subset_closedBall (h a (Finset.mem_range.mp ha))) hx⟩⟩

theorem actual_finite_measure_sum (ν : ℕ → Measure E4) (I : Finset ℕ) (B : Set E4) :
    (∑ a ∈ I, ν a) B = ∑ a ∈ I, ν a B := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha,Measure.add_apply,ih,Finset.sum_insert ha]

theorem the_common_disk_tests_recover_the_sum
    {source j : ℕ → ℕ} {e raw : ℕ → E4 → ℝ} {Y : ℕ → E4} {s : ℕ → ℝ}
    {x₀ : E4} {U Kwin : Set E4} {pad : ℕ → FiniteMeasure E4} {Λ : FiniteMeasure E4}
    {p : E4} {clock : ℕ → ℕ} {n : ℕ} {c : ℕ → B2895NativeRetainedChildParameters}
    {i : ℕ → ℕ → ℕ} {ν : ℕ → Measure E4} {k : ℕ → ℤ}
    (H : retainedRoster source j e raw Y s x₀ U Kwin pad Λ p clock n c i ν k) :
    let I := Finset.range n
    let Vₛ := ∑ a ∈ I, ν a
    Vₛ Set.univ < ⊤ ∧
    (Vₛ Set.univ).toReal = ∑ a ∈ I, jointCharge (k a) ∧
    ∀ R : ℝ, 0 < R →
      (∀ᶠ m in atTop, (↑I : Set ℕ).PairwiseDisjoint (fun a => chartDisk (c a) (i a m) R)) ∧
      Tendsto (fun m => ((pad (clock m) : Measure E4)
        (rosterDisks n c i m (fun _ => R))).toReal) atTop
        (𝓝 ((Vₛ (Metric.closedBall (0 : E4) R)).toReal)) ∧
      ∀ u : ℝ, 0 < u → ∀ᶠ m in atTop,
        rosterDisks n c i m (fun _ => R) ⊆ Metric.closedBall p u := by
  intro I Vₛ
  have H' := a_finite_joint_retained_family_charges_only_its_own_atom source j e raw Y s
    x₀ U Kwin pad Λ p clock I c i ν k
    (fun a ha => H.1 a (Finset.mem_range.mp ha))
    (fun a ha b hb he => Or.inr (H.2 a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) he))
  have hr (a : ℕ) (ha : a ∈ I) :=
    read_the_exact_common_parent_clock (H.1 a (Finset.mem_range.mp ha))
  have hf (a : ℕ) (ha : a ∈ I) : ν a Set.univ < ⊤ := (hr a ha).2.2.2.2.2.1
  have hval (B : Set E4) : (Vₛ B).toReal = ∑ a ∈ I, (ν a B).toReal := by
    change ((∑ a ∈ I, ν a) B).toReal = _
    rw [actual_finite_measure_sum,ENNReal.toReal_sum]
    exact fun a ha => ((measure_mono (Set.subset_univ B)).trans_lt (hf a ha)).ne
  refine ⟨?_,?_,?_⟩
  · change (∑ a ∈ I, ν a) Set.univ < ⊤
    rw [actual_finite_measure_sum]
    exact ENNReal.sum_lt_top.mpr hf
  · rw [hval]
    exact Finset.sum_congr rfl fun a ha => (hr a ha).2.2.2.1.symm
  intro R hR
  let D := Metric.closedBall (0 : E4) R
  have ht (a : ℕ) (ha : a ∈ I) :=
    (hr a ha).2.2.2.2.2.2.2 D (isCompact_closedBall _ _)
  have hε := H'.1 (fun _ => R) (fun _ _ => hR)
  refine ⟨hε.mono (fun _ h => h.1),?_,?_⟩
  · have hh (a : ℕ) (ha : a ∈ I) :
        Tendsto (fun m => ((pad (clock m) : Measure E4) (chartDisk (c a) (i a m) R)).toReal)
          atTop (𝓝 ((ν a D).toReal)) := (ht a ha).1
    rw [hval]
    exact (tendsto_finsetSum I hh).congr' (hε.mono fun _ h => h.2.symm)
  · intro u hu
    have ht' := (Filter.eventually_all_finset I).2 (fun a ha => (ht a ha).2 u hu)
    filter_upwards [ht'] with m hm
    intro x hx
    obtain ⟨a,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨ha,hx⟩ := Set.mem_iUnion.mp hx
    exact hm a ha hx

theorem enlarge_each_inner_cut_strictly (B : ℕ → ℝ) :
    ∃ R : ℕ → ℝ, StrictMono R ∧ ∀ l, B l ≤ R l := by
  let R : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) (B 0)
    (fun l x => max (B (l+1)) (x+1))
  refine ⟨R,strictMono_nat_of_lt_succ (fun l => ?_),?_⟩
  · exact lt_of_lt_of_le (lt_add_one (R l)) (le_max_right _ _)
  · intro l
    cases l with
    | zero => exact le_rfl
    | succ l => exact le_max_left _ _

theorem open_and_closed_bounds_for_the_outer_mass
    (μ : ℕ → FiniteMeasure E4) (Λ : FiniteMeasure E4) (p : E4) (r ε : ℝ)
    (hμ : Tendsto μ atTop (𝓝 Λ)) (hr : 0 < r) (he : 0 < ε)
    (hhi : (Λ : Measure E4) (Metric.closedBall p r) <
      ENNReal.ofReal (((Λ : Measure E4) {p}).toReal + ε / 2)) :
    let Aₚ := ((Λ : Measure E4) {p}).toReal
    ∀ᶠ m in atTop, ∀ u : ℝ, r / 2 ≤ u → u ≤ r →
      Aₚ - ε / 2 ≤ ((μ m : Measure E4) (Metric.closedBall p u)).toReal ∧
      ((μ m : Measure E4) (Metric.closedBall p u)).toReal < Aₚ + ε / 2 := by
  intro Aₚ
  have hlow : ∀ᶠ m in atTop, Aₚ - ε / 2 ≤
      ((μ m : Measure E4) (Metric.ball p (r/2))).toReal := by
    by_cases hz : 0 < Aₚ - ε/2
    · have ha : 0 < Aₚ := by linarith only [hz,he]
      have h₁ := (ENNReal.ofReal_lt_ofReal_iff ha).2 (sub_lt_self Aₚ (half_pos he))
      have heq : ENNReal.ofReal Aₚ = (Λ : Measure E4) {p} := ENNReal.ofReal_toReal (measure_ne_top _ _)
      rw [heq] at h₁
      have h₂ := h₁.trans_le (measure_mono
        (Set.singleton_subset_iff.mpr (Metric.mem_ball_self (half_pos hr))))
      filter_upwards [d231_finite_open_eventual_lower hμ Metric.isOpen_ball h₂] with m hm
      simpa only [ENNReal.toReal_ofReal hz.le] using ENNReal.toReal_mono (measure_ne_top _ _) hm.le
    · exact Filter.Eventually.of_forall (fun _ => (not_lt.mp hz).trans ENNReal.toReal_nonneg)
  filter_upwards [hlow,d231_closed_eventual_upper hμ Metric.isClosed_closedBall hhi] with m h₁ h₂
  intro u hu hu'
  exact ⟨h₁.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hu)))),
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1
      ((measure_mono (Metric.closedBall_subset_closedBall hu')).trans_lt h₂)⟩

theorem joint_dyadic_bands_read_the_true_affine_remainder
    {source j : ℕ → ℕ} {e raw : ℕ → E4 → ℝ} {Y : ℕ → E4} {s : ℕ → ℝ}
    {x₀ : E4} {U Kwin : Set E4} {pad : ℕ → FiniteMeasure E4} {Λ : FiniteMeasure E4}
    {p : E4} {clock : ℕ → ℕ} {n : ℕ} {c : ℕ → B2895NativeRetainedChildParameters}
    {i : ℕ → ℕ → ℕ} {ν : ℕ → Measure E4} {k : ℕ → ℤ} {d : ℝ}
    (H : retainedRoster source j e raw Y s x₀ U Kwin pad Λ p clock n c i ν k)
    (hl : Tendsto (pad ∘ clock) atTop (𝓝 Λ)) (hd : 0 < d) (hK : Metric.closedBall p d ⊆ Kwin)
    (hU : IsOpen U) (hNN : ∀ m x, x ∈ U → 0 ≤ raw m x)
    (hRead : ∀ᶠ m in atTop,
      let γ := clock m
      let φ := fun x : E4 => Y γ + s γ • x
      φ '' Kwin ⊆ U ∧ ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
        (pad γ : Measure E4) B = ENNReal.ofReal (∫ x in φ '' B, raw (j γ) x)) :
    uniformRosterEnergy j Y s raw pad Kwin U p clock n c i
      (((Λ : Measure E4) {p}).toReal - ∑ a ∈ Finset.range n, jointCharge (k a)) := by
  intro ε hε _hεlim
  let W := ∑ a ∈ Finset.range n, ν a
  let M := fun m => (pad (clock m) : Measure E4)
  let Aₚ := ((Λ : Measure E4) {p}).toReal
  let Q := ∑ a ∈ Finset.range n, jointCharge (k a)
  let V₀ := fun m (R : ℝ) => rosterDisks n c i m (fun _ => R)
  obtain ⟨hFin,hW,ht⟩ := the_common_disk_tests_recover_the_sum H
  obtain ⟨r,B,hr,hrlim,hBlim,hAll⟩ :=
    outer_and_inner_radii_exhaust_the_original_masses Λ p d W hd hFin ε hε
  obtain ⟨R,hR,hBR⟩ := enlarge_each_inner_cut_strictly B
  have hRlim : Tendsto R atTop atTop := tendsto_atTop_mono hBR hBlim
  have hPos (l : ℕ) : 0 < R l := (hAll l).2.2.1.trans_le (hBR l)
  let P := fun (l m : ℕ) => ∀ (u : ℝ) (v : ℕ → ℝ),
    r l / 2 ≤ u → u ≤ r l → (∀ h < n, R l ≤ v h ∧ v h ≤ 2 * R l) →
    let φ := fun x : E4 => Y (clock m) + s (clock m) • x
    let U₁ := rosterDisks n c i m v
    let D := Metric.closedBall p u \ U₁
    (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun h => chartDisk (c h) (i h m) (v h)) ∧
    U₁ ⊆ Metric.closedBall p u ∧ Metric.closedBall p u ⊆ Kwin ∧
    MeasurableSet D ∧ φ '' D ⊆ U ∧
    rosterMass pad p clock n c i m u v = (∫ x in φ '' D, raw (j (clock m)) x) ∧
    |rosterMass pad p clock n c i m u v - (Aₚ - Q)| ≤ ε l
  have hP (l : ℕ) : ∀ᶠ m in atTop, P l m := by
    obtain ⟨hr₀,_,hB,_,hrd,hhi,hlo⟩ := hAll l
    have htop : (W (Metric.closedBall (0 : E4) (2 * R l))).toReal < (W Set.univ).toReal + ε l/2 :=
      (ENNReal.toReal_mono hFin.ne (measure_mono (Set.subset_univ _))).trans_lt
        (lt_add_of_pos_right _ (half_pos (hε l)))
    obtain ⟨hdis,hti,hsub⟩ := ht (2 * R l) (mul_pos (by norm_num) (hPos l))
    have hout := open_and_closed_bounds_for_the_outer_mass (pad ∘ clock) Λ p (r l) (ε l) hl hr₀ (hε l) hhi
    filter_upwards [hdis,hsub _ (half_pos hr₀),hout,hRead,
      (ht (B l) hB).2.1.eventually (Ioi_mem_nhds hlo),hti.eventually (Iio_mem_nhds htop)]
      with m hdis' hsub' ho hread h₁ h₂
    intro u v hu hu' hv φ U₁ D
    have hV (a : ℕ) (ha : a < n) : chartDisk (c a) (i a m) (v a) ⊆ chartDisk (c a) (i a m) (2 * R l) :=
      Set.image_mono (Metric.closedBall_subset_closedBall (hv a ha).2)
    have hL : V₀ m (B l) ⊆ U₁ :=
      roster_disks_are_monotone n c i m _ _ (fun a ha => (hBR l).trans (hv a ha).1)
    have hT : U₁ ⊆ V₀ m (2 * R l) :=
      roster_disks_are_monotone n c i m _ _ (fun a ha => (hv a ha).2)
    have hsmall := (hT.trans hsub').trans (Metric.closedBall_subset_closedBall hu)
    have hin := (Metric.closedBall_subset_closedBall (hu'.trans hrd)).trans hK
    have hm : MeasurableSet U₁ := roster_disks_are_measurable n c i m v
    have hD : MeasurableSet D := Metric.isClosed_closedBall.measurableSet.diff hm
    have hDK : D ⊆ Kwin := fun _ h => hin h.1
    have hφ : φ '' D ⊆ U := (Set.image_mono hDK).trans hread.1
    refine ⟨?_,hsmall,hin,hD,hφ,?_,?_⟩
    · intro a ha b hb hne
      exact (hdis' ha hb hne).mono (hV a (Finset.mem_range.mp ha)) (hV b (Finset.mem_range.mp hb))
    · change ((pad (clock m) : Measure E4) D).toReal = _
      rw [hread.2 D hD hDK]
      apply ENNReal.toReal_ofReal
      apply integral_nonneg_of_ae
      apply ae_restrict_of_ae_restrict_of_subset hφ
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      exact hNN _ _ hx
    · let O := Metric.closedBall p u
      have hEq : rosterMass pad p clock n c i m u v + (M m U₁).toReal = (M m O).toReal := by
        have hh := measure_sdiff_add_inter (μ := M m) O hm
        rw [Set.inter_eq_self_of_subset_right hsmall] at hh
        change (M m (O \ U₁)).toReal + (M m U₁).toReal = (M m O).toReal
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),hh]
      have hO : Aₚ - ε l/2 ≤ (M m O).toReal := (ho u hu hu').1
      have hO' : (M m O).toReal < Aₚ + ε l/2 := (ho u hu hu').2
      have hI : (W Set.univ).toReal - ε l/2 < (M m U₁).toReal :=
        lt_of_lt_of_le (show (W Set.univ).toReal - ε l/2 < (M m (V₀ m (B l))).toReal from h₁)
          (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hL))
      have hI' : (M m U₁).toReal < (W Set.univ).toReal + ε l/2 :=
        lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hT))
          (show (M m (V₀ m (2 * R l))).toReal < (W Set.univ).toReal + ε l/2 from h₂)
      change (W Set.univ).toReal = Q at hW
      exact abs_le.mpr ⟨by linarith only [hO,hI',hEq,hW],by linarith only [hO',hI,hEq,hW]⟩
  obtain ⟨τ,hτ,hLate⟩ := a_strict_physical_cutoff_works_for_all_later_times P hP
  refine ⟨r,R,τ,hr,hrlim,hR,hRlim,?_,hτ,hLate⟩
  intro l
  obtain ⟨h₁,h₂,_,h₃,_⟩ := hAll l
  exact ⟨h₁,h₂,hPos l,h₃.trans (hBR l)⟩

theorem the_two_end_criterion_needs_no_rate_comparability
    (j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ) (raw : ℕ → E4 → ℝ)
    (pad : ℕ → FiniteMeasure E4) (Kwin U : Set E4) (p : E4)
    (clock : ℕ → ℕ) (n : ℕ) (c : ℕ → B2895NativeRetainedChildParameters)
    (i : ℕ → ℕ → ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (h : uniformRosterEnergy j Y s raw pad Kwin U p clock n c i Δ) :
    physicalRosterLaw j Y s raw pad Kwin U p clock n c i Δ := by
  let N := rosterMass pad p clock n c i
  let ε := fun l : ℕ => 1 / ((l : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨r,R,τ,_,hr,_,hR,hgood,_,hall⟩ := h ε (fun _ => by dsimp [ε]; positivity) hε
  have hctrl (l m : ℕ) (hm : τ l ≤ m) :
      |N m (r l) (fun _ => R l) - Δ| ≤ ε l := by
    obtain ⟨hr₀,_,hR₀,_⟩ := hgood l
    exact (hall l m hm _ (fun _ => R l) (half_le_self hr₀.le) le_rfl
      (fun _ _ => ⟨le_rfl,by linarith only [hR₀]⟩)).2.2.2.2.2.2
  have hbound : rosterTwoEndBound pad p clock n c i Δ := by
    intro η he
    obtain ⟨l,hl⟩ := (hε.eventually_lt_const he).exists
    obtain ⟨hr₀,_,hR₀,_⟩ := hgood l
    refine ⟨r l,R l,hr₀,hR₀,?_⟩
    filter_upwards [eventually_ge_atTop (τ l)] with m hm
    intro u v _ hu hv
    have hsub : Metric.closedBall p u \ rosterDisks n c i m v ⊆
        Metric.closedBall p (r l) \ rosterDisks n c i m (fun _ => R l) := by
      intro x hx
      exact ⟨Metric.closedBall_subset_closedBall hu hx.1,
        fun ht => hx.2 (roster_disks_are_monotone n c i m (fun _ => R l) v hv ht)⟩
    have hle : N m u v ≤ N m (r l) (fun _ => R l) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    change N m u v ≤ Δ + η
    linarith only [hle,(abs_le.mp (hctrl l m hm)).2,hl]
  refine ⟨h,hbound,?_,?_⟩
  · intro u v hu hU hv η he
    obtain ⟨a,B,ha,_,h₁⟩ := hbound η he
    have hv' := (Filter.eventually_all_finset (Finset.range n)).2 fun h hh =>
      (hv h (Finset.mem_range.mp hh)).eventually (eventually_ge_atTop B)
    filter_upwards [h₁,hU.eventually_lt_const ha,hv'] with m hm h₂ h₃
    exact hm (u m) (v m) (hu m) h₂.le (fun h hh => h₃ h (Finset.mem_range.mpr hh))
  · constructor
    · intro hz
      by_contra hne
      have hp : 0 < Δ := lt_of_le_of_ne hΔ (Ne.symm hne)
      obtain ⟨a,B,ha,_,h₁⟩ := hz (Δ/2) (half_pos hp)
      obtain ⟨l,hl,ha',hB⟩ := ((hε.eventually_lt_const (half_pos hp)).and
        ((hr.eventually_lt_const ha).and (hR.eventually (eventually_ge_atTop B)))).exists
      obtain ⟨m,hm,ht⟩ := (h₁.and (eventually_ge_atTop (τ l))).exists
      have he' : N m (r l) (fun _ => R l) ≤ 0 + Δ/2 :=
        hm _ _ (hgood l).1 ha'.le (fun _ _ => hB)
      linarith only [he',(abs_le.mp (hctrl l m ht)).1,hl]
    · intro hz
      rwa [hz] at hbound

def ExactPhysicalMaximalResidualMass : Prop :=
  ∀ (source j : ℕ → ℕ) (e raw : ℕ → E4 → ℝ) (Y : ℕ → E4) (s : ℕ → ℝ)
    (x₀ : E4) (U Kwin : Set E4) (pad : ℕ → FiniteMeasure E4) (Λ : FiniteMeasure E4)
    (p : E4) (clock : ℕ → ℕ) (d : ℝ),
    StrictMono clock → Tendsto (pad ∘ clock) atTop (𝓝 Λ) →
    0 < d → Metric.closedBall p d ⊆ Kwin →
    IsOpen U → (∀ m x, x ∈ U → 0 ≤ raw m x) →
    (∀ᶠ m in atTop,
      let γ := clock m
      let φ := fun x : E4 => Y γ + s γ • x
      φ '' Kwin ⊆ U ∧ ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
        (pad γ : Measure E4) B = ENNReal.ofReal (∫ x in φ '' B, raw (j γ) x)) →
    ∃ (a : ℕ → ℕ) (n : ℕ) (c : ℕ → B2895NativeRetainedChildParameters)
      (i : ℕ → ℕ → ℕ) (ν : ℕ → Measure E4) (k : ℕ → ℤ),
      let Δ := ((Λ : Measure E4) {p}).toReal - ∑ h ∈ Finset.range n, jointCharge (k h)
      maximalPhysicalRoster source j e raw Y s x₀ U Kwin pad Λ p clock a n c i ν k ∧
      0 ≤ Δ ∧ physicalRosterLaw j Y s raw pad Kwin U p (clock ∘ a) n c i Δ

theorem a_maximal_retained_family_realizes_the_actual_joint_residual :
    ExactPhysicalMaximalResidualMass := by
  intro source j e raw Y s x₀ U Kwin pad Λ p clock d hγ hlim hd hK hU hNN hRead
  obtain ⟨a,n,c,i,ν,k,ha,H,hmax,hfloor,hcost,hcover⟩ :=
    the_original_parent_clock_admits_a_maximal_retained_family source j e raw Y s x₀ U Kwin pad Λ p clock
  refine ⟨a,n,c,i,ν,k,?_⟩
  intro Δ
  have hl : Tendsto (pad ∘ (clock ∘ a)) atTop (𝓝 Λ) := hlim.comp ha.tendsto_atTop
  have hRead' := ha.tendsto_atTop.eventually hRead
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr hcost
  exact ⟨⟨ha,H,hmax,hfloor,hcost,hcover⟩,hΔ,
    the_two_end_criterion_needs_no_rate_comparability j Y s raw pad Kwin U p (clock ∘ a) n c i Δ hΔ
      (joint_dyadic_bands_read_the_true_affine_remainder H hl hd hK hU hNN hRead')⟩

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``roster_disks_are_measurable
  let some (.thmInfo info) := env.find? decl | throwError "B2991 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalJointPhysicalBubbleChargesControlRelativeScales.the_original_chart_disk_is_measurable, 3)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2991 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2991_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2991 unexpected axioms {decl} {axs}"
  logInfo m!"B2991_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_common_disk_tests_recover_the_sum
  let some (.thmInfo info) := env.find? decl | throwError "B2991 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalMaximalRetainedChargesControlAllFurtherSynchronizedClocks.a_finite_joint_retained_family_charges_only_its_own_atom, 20),
    (``KnotHolonomy.ProofExecution20261113.OriginalSynchronizedRetainedBubblesAreQuantizedByTheirRelativeCentres.read_the_exact_common_parent_clock, 18),
    (``actual_finite_measure_sum, 3)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2991 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2991_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2991 unexpected axioms {decl} {axs}"
  logInfo m!"B2991_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``open_and_closed_bounds_for_the_outer_mass
  let some (.thmInfo info) := env.find? decl | throwError "B2991 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``d231_finite_open_eventual_lower, 7),
    (``d231_closed_eventual_upper, 7)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2991 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2991_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2991 unexpected axioms {decl} {axs}"
  logInfo m!"B2991_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``joint_dyadic_bands_read_the_true_affine_remainder
  let some (.thmInfo info) := env.find? decl | throwError "B2991 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``the_common_disk_tests_recover_the_sum, 19),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedChargeDeterminesItsPhysicalAnnularDefect.outer_and_inner_radii_exhaust_the_original_masses, 8),
    (``enlarge_each_inner_cut_strictly, 1),
    (``open_and_closed_bounds_for_the_outer_mass, 9),
    (``roster_disks_are_monotone, 7),
    (``roster_disks_are_measurable, 5),
    (``KnotHolonomy.ProofExecution20261113.OriginalPhysicalEnergyHasItsJointFirstHitPrefixDiagonal.a_strict_physical_cutoff_works_for_all_later_times, 2)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2991 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2991_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2991 unexpected axioms {decl} {axs}"
  logInfo m!"B2991_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_two_end_criterion_needs_no_rate_comparability
  let some (.thmInfo info) := env.find? decl | throwError "B2991 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``roster_disks_are_monotone, 7)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2991 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2991_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2991 unexpected axioms {decl} {axs}"
  logInfo m!"B2991_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``a_maximal_retained_family_realizes_the_actual_joint_residual
  let some (.thmInfo info) := env.find? decl | throwError "B2991 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalMaximalRetainedChargesControlAllFurtherSynchronizedClocks.the_original_parent_clock_admits_a_maximal_retained_family, 13),
    (``joint_dyadic_bands_read_the_true_affine_remainder, 26),
    (``the_two_end_criterion_needs_no_rate_comparability, 15)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2991 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2991_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2991 unexpected axioms {decl} {axs}"
  logInfo m!"B2991_STD3 {decl} {axs}"

#print axioms a_maximal_retained_family_realizes_the_actual_joint_residual
end KnotHolonomy.ProofExecution20261113.OriginalMaximalRetainedDisksRealizeTheirJointPhysicalDefect
