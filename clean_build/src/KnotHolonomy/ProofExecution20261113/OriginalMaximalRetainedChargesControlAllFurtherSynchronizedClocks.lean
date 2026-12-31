import KnotHolonomy.ProofExecution20261113.OriginalSynchronizedRetainedBubblesAreQuantizedByTheirRelativeCentres
import KnotHolonomy.ProofExecution20261113.OriginalJointPhysicalBubbleChargesControlRelativeScales
import KnotHolonomy.ProofExecution20261113.OriginalRetainedChargeDeterminesItsPhysicalAnnularDefect
import KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 36000000

namespace KnotHolonomy.ProofExecution20261113.OriginalMaximalRetainedChargesControlAllFurtherSynchronizedClocks

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
open OriginalRetainedChargeDeterminesItsPhysicalAnnularDefect
open OriginalJointPhysicalBubbleChargesControlRelativeScales
open OriginalSynchronizedRetainedBubblesAreQuantizedByTheirRelativeCentres
open private d231_closed_eventual_upper from
  KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect

def retainedRoster
    (source j : ℕ → ℕ) (e raw : ℕ → E4 → ℝ) (Y : ℕ → E4) (s : ℕ → ℝ)
    (x₀ : E4) (U Kwin : Set E4) (pad : ℕ → FiniteMeasure E4) (Λ : FiniteMeasure E4)
    (p : E4) (clock : ℕ → ℕ)
    (n : ℕ) (c : ℕ → B2895NativeRetainedChildParameters)
    (i : ℕ → ℕ → ℕ) (ν : ℕ → Measure E4) (k : ℕ → ℤ) : Prop :=
  (∀ r < n, synchronousPhysicalRead source j e raw Y s x₀ U Kwin pad Λ p clock
    (c r) (i r) (ν r) (k r)) ∧
  ∀ r < n, ∀ q < n, r ≠ q →
    Tendsto (centreRate (c r) (c q) (i r) (i q)) atTop atTop

def realizableCount
    (source j : ℕ → ℕ) (e raw : ℕ → E4 → ℝ) (Y : ℕ → E4) (s : ℕ → ℝ)
    (x₀ : E4) (U Kwin : Set E4) (pad : ℕ → FiniteMeasure E4) (Λ : FiniteMeasure E4)
    (p : E4) (clock : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ (a : ℕ → ℕ) (c : ℕ → B2895NativeRetainedChildParameters)
    (i : ℕ → ℕ → ℕ) (ν : ℕ → Measure E4) (k : ℕ → ℤ),
    StrictMono a ∧ retainedRoster source j e raw Y s x₀ U Kwin pad Λ p (clock ∘ a) n c i ν k

def linkedAt (b c : B2895NativeRetainedChildParameters)
    (l i : ℕ → ℕ) (h k : ℤ) (D C : ℝ) (m : ℕ) : Prop :=
  h = k ∧ b.inheritedScales (l m) ≤ C * c.inheritedScales (i m) ∧
    c.inheritedScales (i m) ≤ C * b.inheritedScales (l m) ∧
    ∀ R : ℝ, 0 < R →
      chartDisk b (l m) R ⊆ chartDisk c (i m) (C * R + D * (C + 1)) ∧
      chartDisk c (i m) R ⊆ chartDisk b (l m) (C * R + D * (C + 1))

def ExactFiniteJointRetainedCharges : Prop :=
  ∀ (source j : ℕ → ℕ) (e raw : ℕ → E4 → ℝ) (Y : ℕ → E4) (s : ℕ → ℝ)
    (x₀ : E4) (U Kwin : Set E4) (pad : ℕ → FiniteMeasure E4) (Λ : FiniteMeasure E4)
    (p : E4) (clock : ℕ → ℕ)
    (I : Finset ℕ) (c : ℕ → B2895NativeRetainedChildParameters)
    (i : ℕ → ℕ → ℕ) (ν : ℕ → Measure E4) (k : ℕ → ℤ),
    (∀ a ∈ I, synchronousPhysicalRead source j e raw Y s x₀ U Kwin pad Λ p clock
      (c a) (i a) (ν a) (k a)) →
    (∀ a ∈ I, ∀ b ∈ I, a ≠ b →
      k a ≠ k b ∨ Tendsto (centreRate (c a) (c b) (i a) (i b)) atTop atTop) →
    let cost := ∑ a ∈ I, jointCharge (k a)
    let atom := ((Λ : Measure E4) {p}).toReal
    (∀ R : ℕ → ℝ, (∀ a ∈ I, 0 < R a) →
      ∀ᶠ n in atTop,
        (↑I : Set ℕ).PairwiseDisjoint (fun a => chartDisk (c a) (i a n) (R a)) ∧
        ((pad (clock n) : Measure E4) (⋃ a ∈ I, chartDisk (c a) (i a n) (R a))).toReal =
          ∑ a ∈ I, ((pad (clock n) : Measure E4) (chartDisk (c a) (i a n) (R a))).toReal) ∧
    (4 * Real.pi ^ 2) * (I.card : ℝ) ≤ cost ∧ cost ≤ atom ∧
    (I.card : ℝ) ≤ atom / (4 * Real.pi ^ 2) ∧ 0 ≤ atom - cost

theorem a_finite_joint_retained_family_charges_only_its_own_atom :
    ExactFiniteJointRetainedCharges := by
  classical
  intro source j e raw Y s x₀ U Kwin pad Λ p clock I c i ν k hphys hsep cost atom
  let μ := pad ∘ clock
  have hsc (a : ℕ) (ha : a ∈ I) (n : ℕ) : 0 < (c a).inheritedScales (i a n) :=
    (read_the_exact_common_parent_clock (hphys a ha)).2.2.1 n
  have he (a : ℕ) (ha : a ∈ I) (b : ℕ) (hb : b ∈ I) (hab : a ≠ b) :
      Tendsto (centreRate (c a) (c b) (i a) (i b)) atTop atTop := by
    rcases hsep a ha b hb hab with h | h
    · exact (the_actual_synchronized_centre_dichotomy_controls_scale_and_signed_charge
        source j e raw Y s x₀ U Kwin pad Λ p clock (c a) (c b) (i a) (i b)
        (ν a) (ν b) (k a) (k b) (hphys a ha) (hphys b hb)).2.2 h
    · exact h
  have hdis (R : ℕ → ℝ) (hR : ∀ a ∈ I, 0 < R a) :
      ∀ᶠ n in atTop,
        (↑I : Set ℕ).PairwiseDisjoint (fun a => chartDisk (c a) (i a n) (R a)) ∧
        ((μ n : Measure E4) (⋃ a ∈ I, chartDisk (c a) (i a n) (R a))).toReal =
          ∑ a ∈ I, ((μ n : Measure E4) (chartDisk (c a) (i a n) (R a))).toReal := by
    have hpair : ∀ᶠ n in atTop, ∀ a ∈ I, ∀ b ∈ I, a ≠ b →
        Disjoint (chartDisk (c a) (i a n) (R a)) (chartDisk (c b) (i b n) (R b)) := by
      refine (Filter.eventually_all_finset I).2 fun a ha =>
        (Filter.eventually_all_finset I).2 fun b hb => ?_
      by_cases hab : a = b
      · exact Filter.Eventually.of_forall (fun _ h => False.elim (h hab))
      filter_upwards [(he a ha b hb hab).eventually
        (eventually_gt_atTop (8 * (R a + R b)))] with n h
      intro _
      refine Set.disjoint_left.mpr ?_
      intro x hx hy
      have h₁ := every_point_of_a_chart_disk_reads_its_parent_radius (c a) (i a n)
        (hsc a ha n) (R a) x hx
      have h₂ := every_point_of_a_chart_disk_reads_its_parent_radius (c b) (i b n)
        (hsc b hb n) (R b) x hy
      have h₃ := (lt_div_iff₀ (add_pos (hsc a ha n) (hsc b hb n))).1
        (show 8 * (R a + R b) < centreRate (c a) (c b) (i a) (i b) n from h)
      have htri := dist_triangle ((c a).inheritedCenters (i a n)) x ((c b).inheritedCenters (i b n))
      rw [dist_comm _ x] at htri
      linarith only [h₁,h₂,h₃,htri,mul_pos (hsc a ha n) (hR b hb),mul_pos (hsc b hb n) (hR a ha)]
    filter_upwards [hpair] with n hn
    have hd : (↑I : Set ℕ).PairwiseDisjoint (fun a => chartDisk (c a) (i a n) (R a)) := by
      intro a ha b hb hab
      exact hn a ha b hb hab
    refine ⟨hd,?_⟩
    have hval := measure_biUnion_finset (μ := (μ n : Measure E4)) hd
      (fun a _ => the_original_chart_disk_is_measurable (c a) (i a n) (R a))
    rw [hval,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  have hfloor : (4 * Real.pi ^ 2) * (I.card : ℝ) ≤ cost := by
    calc
      _ = ∑ _a ∈ I, (4 : ℝ) * Real.pi ^ 2 := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ cost := by
        refine Finset.sum_le_sum ?_
        intro a ha
        obtain ⟨_,_,_,hQ,hF,_⟩ := read_the_exact_common_parent_clock (hphys a ha)
        exact hF.trans_eq hQ.symm
  have hcost : cost ≤ atom := by
    rcases I.eq_empty_or_nonempty with hI | ⟨b,hb⟩
    · simp only [cost,hI,Finset.sum_empty]
      exact ENNReal.toReal_nonneg
    by_contra! hgap
    let ε := (cost - atom) / ((I.card : ℝ) + 1)
    have hε : 0 < ε := div_pos (sub_pos.mpr hgap) (by positivity)
    have hεeq : ε * ((I.card : ℝ) + 1) = cost - atom :=
      div_mul_cancel₀ _ (by positivity)
    obtain ⟨_,hw,_,_,_,hf,_⟩ := read_the_exact_common_parent_clock (hphys b hb)
    obtain ⟨r,_,_,_,_,hr⟩ := outer_and_inner_radii_exhaust_the_original_masses Λ p 1 (ν b)
      one_pos hf (fun _ => ε) (fun _ => hε)
    obtain ⟨hr₀,_,_,_,_,hup,_⟩ := hr 0
    have hget (a : ℕ) : ∃ R : ℝ, 0 < R ∧ (a ∈ I → ∀ᶠ n in atTop,
        jointCharge (k a) - ε < ((μ n : Measure E4) (chartDisk (c a) (i a n) R)).toReal ∧
        chartDisk (c a) (i a n) R ⊆ Metric.closedBall p (r 0)) := by
      by_cases ha : a ∈ I
      · obtain ⟨_,_,_,hQ,_,hg,_,ht⟩ := read_the_exact_common_parent_clock (hphys a ha)
        obtain ⟨R,hR,hlo⟩ := a_fixed_disk_carries_the_original_charge_to_any_accuracy Λ p μ
          (c a) (i a) (ν a) hg (fun K hK => (ht K hK).1) ε hε
        refine ⟨R,hR,fun _ => ?_⟩
        rw [hQ]
        exact hlo.and ((ht _ (isCompact_closedBall (0 : E4) R)).2 (r 0) hr₀)
      · exact ⟨1,one_pos,fun h => False.elim (ha h)⟩
    choose R hR htest using hget
    have htail := (Filter.eventually_all_finset I).2 (fun a ha => htest a ha)
    obtain ⟨n,⟨hl,_,hm⟩,htop⟩ :=
      ((htail.and (hdis R (fun a _ => hR a))).and
        (d231_closed_eventual_upper hw Metric.isClosed_closedBall hup)).exists
    let X := fun a => chartDisk (c a) (i a n) (R a)
    have hsub : (⋃ a ∈ I, X a) ⊆ Metric.closedBall p (r 0) :=
      Set.iUnion_subset fun a => Set.iUnion_subset fun ha => (hl a ha).2
    have hU : ((μ n : Measure E4) (⋃ a ∈ I, X a)).toReal < atom + ε / 2 := by
      apply (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1
      exact lt_of_le_of_lt (measure_mono hsub) htop
    have hL : cost - (I.card : ℝ) * ε ≤ ((μ n : Measure E4) (⋃ a ∈ I, X a)).toReal := by
      change cost - (I.card : ℝ) * ε ≤
        ((μ n : Measure E4) (⋃ a ∈ I, chartDisk (c a) (i a n) (R a))).toReal
      rw [hm]
      have h := Finset.sum_le_sum (s := I) (fun a ha => (hl a ha).1.le)
      rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at h
      exact h
    linarith only [hεeq,hL,hU,hε]
  have hcard : (I.card : ℝ) ≤ atom / (4 * Real.pi ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2),mul_comm]
    exact hfloor.trans hcost
  exact ⟨hdis,hfloor,hcost,hcard,sub_nonneg.mpr hcost⟩

theorem retained_reads_survive_an_actual_further_clock
    {source j : ℕ → ℕ} {e raw : ℕ → E4 → ℝ} {Y : ℕ → E4} {s : ℕ → ℝ}
    {x₀ : E4} {U Kwin : Set E4} {pad : ℕ → FiniteMeasure E4} {Λ : FiniteMeasure E4}
    {p : E4} {clock : ℕ → ℕ}
    {c : B2895NativeRetainedChildParameters} {i : ℕ → ℕ} {ν : Measure E4} {k : ℤ}
    (h : synchronousPhysicalRead source j e raw Y s x₀ U Kwin pad Λ p clock c i ν k)
    {t : ℕ → ℕ} (ht : StrictMono t) :
    synchronousPhysicalRead source j e raw Y s x₀ U Kwin pad Λ p (clock ∘ t) c (i ∘ t) ν k := by
  obtain ⟨seq,a,hh,ha,rfl,rfl⟩ := h
  exact ⟨seq,a ∘ t,hh,ha.comp ht,rfl,rfl⟩

theorem reverse_the_normalized_distance
    (c b : B2895NativeRetainedChildParameters) (i l : ℕ → ℕ) :
    centreRate c b i l = centreRate b c l i := by
  funext m
  unfold centreRate
  rw [dist_comm,add_comm]

theorem bridge_two_bounded_normalized_distances
    (x y z : B2895NativeRetainedChildParameters)
    (i j l : ℕ → ℕ) (m : ℕ) (D E C : ℝ)
    (hD : 0 < D) (hE : 0 < E) (hC : 1 ≤ C)
    (hx : 0 < x.inheritedScales (i m)) (hy : 0 < y.inheritedScales (j m))
    (hz : 0 < z.inheritedScales (l m))
    (h : y.inheritedScales (j m) ≤ C * x.inheritedScales (i m))
    (h₁ : centreRate x y i j m ≤ D) (h₂ : centreRate y z j l m ≤ E) :
    centreRate x z i l m ≤ (D + E) * (C + 1) := by
  have hxy := (div_le_iff₀ (add_pos hx hy)).mp h₁
  have hyz := (div_le_iff₀ (add_pos hy hz)).mp h₂
  have htri := dist_triangle (x.inheritedCenters (i m)) (y.inheritedCenters (j m))
    (z.inheritedCenters (l m))
  apply (div_le_iff₀ (add_pos hx hz)).mpr
  have hc : 0 < C := lt_of_lt_of_le one_pos hC
  linarith only [hxy,hyz,htri,mul_le_mul_of_nonneg_left h (add_pos hD hE).le,
    mul_pos hE hx,mul_pos hD hz,mul_pos (mul_pos (add_pos hD hE) hc) hz]

theorem extract_strict_clock_of_late_tests (P : ℕ → ℕ → Prop)
    (h : ∀ q k : ℕ, ∃ m ≥ k, P q m) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ q, P q (u q) := by
  choose f hle hp using h
  let u := Nat.rec (motive := fun _ => ℕ) (f 0 0) (fun q v => f (q + 1) (v + 1))
  refine ⟨u,strictMono_nat_of_lt_succ (fun q => hle (q + 1) (u q + 1)),?_⟩
  rintro (_ | q)
  · exact hp 0 0
  · exact hp (q + 1) (u q + 1)

theorem a_finite_family_of_late_tests_has_a_common_color
    {α : Type} [Fintype α] (P : ℕ → α → Prop)
    (h : ∀ᶠ m in atTop, ∃ z, P m z) :
    ∃ (u : ℕ → ℕ) (z : α), StrictMono u ∧ ∀ q, P (u q) z := by
  classical
  have hsome : ∃ z : α, ∀ k : ℕ, ∃ m ≥ k, P m z := by
    by_contra! bad
    have hnil : ∀ᶠ m in atTop, ∀ z ∈ (Finset.univ : Finset α), ¬ P m z := by
      refine (Filter.eventually_all_finset Finset.univ).2 ?_
      intro z _
      obtain ⟨k,hk⟩ := bad z
      exact eventually_atTop.2 ⟨k,hk⟩
    obtain ⟨m,⟨z,hz⟩,hm⟩ := (h.and hnil).exists
    exact hm z (Finset.mem_univ _) hz
  obtain ⟨z,hz⟩ := hsome
  obtain ⟨u,hu,hu'⟩ := extract_strict_clock_of_late_tests (fun _ m => P m z) (fun _ => hz)
  exact ⟨u,z,hu,hu'⟩

theorem the_retained_roster_respects_the_actual_atom
    {source j : ℕ → ℕ} {e raw : ℕ → E4 → ℝ} {Y : ℕ → E4} {s : ℕ → ℝ}
    {x₀ : E4} {U Kwin : Set E4} {pad : ℕ → FiniteMeasure E4} {Λ : FiniteMeasure E4}
    {p : E4} {clock : ℕ → ℕ}
    {n : ℕ} {c : ℕ → B2895NativeRetainedChildParameters}
    {i : ℕ → ℕ → ℕ} {ν : ℕ → Measure E4} {k : ℕ → ℤ}
    (H : retainedRoster source j e raw Y s x₀ U Kwin pad Λ p clock n c i ν k) :
    (4 * Real.pi ^ 2) * (n : ℝ) ≤ ∑ r ∈ Finset.range n, jointCharge (k r) ∧
    (∑ r ∈ Finset.range n, jointCharge (k r)) ≤ ((Λ : Measure E4) {p}).toReal ∧
    (n : ℝ) ≤ ((Λ : Measure E4) {p}).toReal / (4 * Real.pi ^ 2) := by
  have cost := a_finite_joint_retained_family_charges_only_its_own_atom
    source j e raw Y s x₀ U Kwin pad Λ p clock (Finset.range n) c i ν k
    (fun r hr => H.1 r (Finset.mem_range.mp hr))
    (fun r hr q hq hne => Or.inr (H.2 r (Finset.mem_range.mp hr) q (Finset.mem_range.mp hq) hne))
  simpa only [Finset.card_range] using And.intro cost.2.1 (And.intro cost.2.2.1 cost.2.2.2.1)

theorem a_maximal_roster_cannot_miss_an_actual_later_profile
    {source j : ℕ → ℕ} {e raw : ℕ → E4 → ℝ} {Y : ℕ → E4} {s : ℕ → ℝ}
    {x₀ : E4} {U Kwin : Set E4} {pad : ℕ → FiniteMeasure E4} {Λ : FiniteMeasure E4}
    {p : E4} {clock : ℕ → ℕ}
    {a : ℕ → ℕ} {n : ℕ} {c : ℕ → B2895NativeRetainedChildParameters}
    {i : ℕ → ℕ → ℕ} {ν : ℕ → Measure E4} {k : ℕ → ℤ}
    (ha : StrictMono a) (H : retainedRoster source j e raw Y s x₀ U Kwin pad Λ p (clock ∘ a) n c i ν k)
    (hmax : ∀ N, realizableCount source j e raw Y s x₀ U Kwin pad Λ p clock N → N ≤ n)
    {t : ℕ → ℕ} (ht : StrictMono t) {b : B2895NativeRetainedChildParameters}
    {l : ℕ → ℕ} {«ω» : Measure E4} {h : ℤ}
    (hb : synchronousPhysicalRead source j e raw Y s x₀ U Kwin pad Λ p ((clock ∘ a) ∘ t) b l «ω» h) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ m in atTop, ∃ r < n, centreRate b (c r) l (i r ∘ t) m ≤ D := by
  classical
  by_contra hno
  have hlate (q K : ℕ) : ∃ m ≥ K, ∀ r < n, (q : ℝ) + 1 < centreRate b (c r) l (i r ∘ t) m := by
    by_contra! hbad
    exact hno ⟨(q : ℝ) + 1,by positivity,eventually_atTop.2 ⟨K,hbad⟩⟩
  obtain ⟨u,hu,hu'⟩ := extract_strict_clock_of_late_tests
    (fun q m => ∀ r < n, (q : ℝ) + 1 < centreRate b (c r) l (i r ∘ t) m) hlate
  have escapes (r : ℕ) (hr : r < n) :
      Tendsto (centreRate b (c r) (l ∘ u) (i r ∘ t ∘ u)) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro B
    obtain ⟨q,hq⟩ := exists_nat_gt B
    filter_upwards [eventually_ge_atTop q] with m hm
    have hqm : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hdist := hu' m r hr
    change B ≤ centreRate b (c r) l (i r ∘ t) (u m)
    linarith only [hq,hqm,hdist]
  have himp : realizableCount source j e raw Y s x₀ U Kwin pad Λ p clock (n + 1) := by
    refine ⟨a ∘ t ∘ u,(fun r => if r < n then c r else b),
      (fun r => if r < n then i r ∘ t ∘ u else l ∘ u),
      (fun r => if r < n then ν r else «ω»),(fun r => if r < n then k r else h),
      ha.comp (ht.comp hu), ?_, ?_⟩
    · intro r _
      by_cases hr : r < n
      · simp only [if_pos hr]
        exact retained_reads_survive_an_actual_further_clock (H.1 r hr) (ht.comp hu)
      · simp only [if_neg hr]
        exact retained_reads_survive_an_actual_further_clock hb hu
    · intro r hr q hq hne
      by_cases h₁ : r < n
      · by_cases h₂ : q < n
        · simp only [if_pos h₁,if_pos h₂]
          exact (H.2 r h₁ q h₂ hne).comp (ht.comp hu).tendsto_atTop
        · simp only [if_pos h₁,if_neg h₂]
          rw [reverse_the_normalized_distance]
          exact escapes r h₁
      · by_cases h₂ : q < n
        · simp only [if_neg h₁,if_pos h₂]
          exact escapes q h₂
        · exact False.elim (hne (by omega))
  exact Nat.not_succ_le_self n (hmax (n + 1) himp)

theorem close_centres_read_the_same_signed_integer_and_both_disks
    {source j : ℕ → ℕ} {e raw : ℕ → E4 → ℝ} {Y : ℕ → E4} {s : ℕ → ℝ}
    {x₀ : E4} {U Kwin : Set E4} {pad : ℕ → FiniteMeasure E4} {Λ : FiniteMeasure E4}
    {p : E4} {clock : ℕ → ℕ}
    {b c : B2895NativeRetainedChildParameters} {l i : ℕ → ℕ}
    {«ω» ν : Measure E4} {h k : ℤ}
    (hb : synchronousPhysicalRead source j e raw Y s x₀ U Kwin pad Λ p clock b l «ω» h)
    (hc : synchronousPhysicalRead source j e raw Y s x₀ U Kwin pad Λ p clock c i ν k)
    (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ m in atTop,
      centreRate b c l i m ≤ D → linkedAt b c l i h k D C m := by
  have hpair := the_actual_synchronized_centre_dichotomy_controls_scale_and_signed_charge
    source j e raw Y s x₀ U Kwin pad Λ p clock b c l i «ω» ν h k hb hc
  obtain ⟨C,hC,hboth⟩ := hpair.1 D hD
  have hs : ∀ᶠ m in atTop, centreRate b c l i m ≤ D → h = k := by
    by_cases hEq : h = k
    · exact Filter.Eventually.of_forall fun _ _ => hEq
    filter_upwards [(hpair.2.2 hEq).eventually (eventually_gt_atTop D)] with m hm
    exact fun hh => False.elim (not_lt.mpr hh hm)
  refine ⟨C,hC,?_⟩
  filter_upwards [hboth,hs] with m hm hsign
  intro hclose
  have h₁ := (read_the_exact_common_parent_clock hb).2.2.1 m
  have h₂ := (read_the_exact_common_parent_clock hc).2.2.1 m
  exact ⟨hsign hclose,hm ((div_le_iff₀ (add_pos h₁ h₂)).mp hclose)⟩

def ExactMaximalJointRetainedCharge : Prop :=
  ∀ (source j : ℕ → ℕ) (e raw : ℕ → E4 → ℝ) (Y : ℕ → E4) (s : ℕ → ℝ)
    (x₀ : E4) (U Kwin : Set E4) (pad : ℕ → FiniteMeasure E4) (Λ : FiniteMeasure E4)
    (p : E4) (clock : ℕ → ℕ),
    ∃ (a : ℕ → ℕ) (n : ℕ) (c : ℕ → B2895NativeRetainedChildParameters)
      (i : ℕ → ℕ → ℕ) (ν : ℕ → Measure E4) (k : ℕ → ℤ),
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

theorem the_original_parent_clock_admits_a_maximal_retained_family :
    ExactMaximalJointRetainedCharge := by
  classical
  intro source j e raw Y s x₀ U Kwin pad Λ p clock
  let T := realizableCount source j e raw Y s x₀ U Kwin pad Λ p clock
  have hz : T 0 := by
    refine ⟨id,(fun _ => ⟨id,fun _ => 0,id,fun _ => 0,fun _ => 0,0⟩),
      (fun _ => id),(fun _ => 0),(fun _ => 0),strictMono_id,?_,?_⟩
    · exact fun r hr => False.elim (Nat.not_lt_zero r hr)
    · exact fun r hr => False.elim (Nat.not_lt_zero r hr)
  obtain ⟨L,hL⟩ := exists_nat_gt (((Λ : Measure E4) {p}).toReal / (4 * Real.pi ^ 2))
  let I := (Finset.range L).filter T
  have hmem (N : ℕ) (hN : T N) : N ∈ I := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,hN⟩
    obtain ⟨a,c,i,ν,k,_,hh⟩ := hN
    have hh' := lt_of_le_of_lt (the_retained_roster_respects_the_actual_atom hh).2.2 hL
    exact_mod_cast hh'
  have hI : I.Nonempty := ⟨0,hmem 0 hz⟩
  let n := I.max' hI
  have hmax (N : ℕ) (hN : T N) : N ≤ n := Finset.le_max' I N (hmem N hN)
  have hn : T n := (Finset.mem_filter.mp (I.max'_mem hI)).2
  obtain ⟨a,c,i,ν,k,ha,H⟩ := hn
  have hcost := the_retained_roster_respects_the_actual_atom H
  refine ⟨a,n,c,i,ν,k,ha,H,hmax,hcost.1,hcost.2.1,?_⟩
  intro t ht
  have hrep (r : ℕ) (hr : r < n) := retained_reads_survive_an_actual_further_clock (H.1 r hr) ht
  refine ⟨hrep,?_⟩
  intro b l «ω» h hb
  obtain ⟨D,hD,hcover⟩ := a_maximal_roster_cannot_miss_an_actual_later_profile ha H hmax ht hb
  have hlocal (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ (r < n →
      ∀ᶠ m in atTop, centreRate b (c r) l (i r ∘ t) m ≤ D →
        linkedAt b (c r) l (i r ∘ t) h (k r) D C m) := by
    by_cases hr : r < n
    · obtain ⟨C,hC,hread⟩ :=
        close_centres_read_the_same_signed_integer_and_both_disks hb (hrep r hr) D hD
      exact ⟨C,hC,fun _ => hread⟩
    · exact ⟨1,le_rfl,fun hh => False.elim (hr hh)⟩
  choose C hC hlink using hlocal
  have hlinks := (Filter.eventually_all_finset (Finset.range n)).2
    (fun r hr => hlink r (Finset.mem_range.mp hr))
  have hfar : ∀ᶠ m in atTop, ∀ r ∈ Finset.range n, ∀ q ∈ Finset.range n, r ≠ q →
      (D + D) * (C r + 1) < centreRate (c r) (c q) (i r ∘ t) (i q ∘ t) m := by
    refine (Filter.eventually_all_finset _).2 fun r hr =>
      (Filter.eventually_all_finset _).2 fun q hq => ?_
    by_cases hne : r ≠ q
    · have hh := (H.2 r (Finset.mem_range.mp hr) q (Finset.mem_range.mp hq) hne).comp ht.tendsto_atTop
      filter_upwards [hh.eventually (eventually_gt_atTop ((D + D) * (C r + 1)))] with m hm
      exact fun _ => hm
    · exact Filter.Eventually.of_forall fun _ h' => False.elim (hne h')
  refine ⟨D,C,hD,fun r _ => hC r,?_⟩
  filter_upwards [hcover,hlinks,hfar] with m hm hh hsep
  obtain ⟨r,hr,hrd⟩ := hm
  refine ⟨⟨r,⟨hr,hrd⟩,?_⟩,fun q hq => hh q (Finset.mem_range.mpr hq)⟩
  rintro q ⟨hq,hqd⟩
  by_contra hne
  have hx := (read_the_exact_common_parent_clock (hrep r hr)).2.2.1 m
  have hy := (read_the_exact_common_parent_clock hb).2.2.1 m
  have hz' := (read_the_exact_common_parent_clock (hrep q hq)).2.2.1 m
  have hscale := (hh r (Finset.mem_range.mpr hr) hrd).2.1
  rw [reverse_the_normalized_distance] at hrd
  have hclose := bridge_two_bounded_normalized_distances (c r) b (c q) (i r ∘ t) l
    (i q ∘ t) m D D (C r) hD hD (hC r) hx hy hz' hscale hrd hqd
  exact not_lt.mpr hclose
    (hsep r (Finset.mem_range.mpr hr) q (Finset.mem_range.mpr hq) (Ne.symm hne))

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``a_finite_joint_retained_family_charges_only_its_own_atom
  let some (.thmInfo info) := env.find? decl | throwError "B2988 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalSynchronizedRetainedBubblesAreQuantizedByTheirRelativeCentres.read_the_exact_common_parent_clock, 18),
    (``KnotHolonomy.ProofExecution20261113.OriginalSynchronizedRetainedBubblesAreQuantizedByTheirRelativeCentres.the_actual_synchronized_centre_dichotomy_controls_scale_and_signed_charge, 23),
    (``KnotHolonomy.ProofExecution20261113.OriginalJointPhysicalBubbleChargesControlRelativeScales.every_point_of_a_chart_disk_reads_its_parent_radius, 6),
    (``KnotHolonomy.ProofExecution20261113.OriginalJointPhysicalBubbleChargesControlRelativeScales.the_original_chart_disk_is_measurable, 3),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedChargeDeterminesItsPhysicalAnnularDefect.outer_and_inner_radii_exhaust_the_original_masses, 8),
    (``KnotHolonomy.ProofExecution20261113.OriginalSynchronizedRetainedBubblesAreQuantizedByTheirRelativeCentres.a_fixed_disk_carries_the_original_charge_to_any_accuracy, 10),
    (``d231_closed_eventual_upper, 7)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2988 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2988_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2988 unexpected axioms {decl} {axs}"
  logInfo m!"B2988_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``a_finite_family_of_late_tests_has_a_common_color
  let some (.thmInfo info) := env.find? decl | throwError "B2988 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``extract_strict_clock_of_late_tests, 2)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2988 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2988_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2988 unexpected axioms {decl} {axs}"
  logInfo m!"B2988_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_retained_roster_respects_the_actual_atom
  let some (.thmInfo info) := env.find? decl | throwError "B2988 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``a_finite_joint_retained_family_charges_only_its_own_atom, 20)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2988 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2988_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2988 unexpected axioms {decl} {axs}"
  logInfo m!"B2988_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``a_maximal_roster_cannot_miss_an_actual_later_profile
  let some (.thmInfo info) := env.find? decl | throwError "B2988 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``extract_strict_clock_of_late_tests, 2),
    (``retained_reads_survive_an_actual_further_clock, 20),
    (``reverse_the_normalized_distance, 4)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2988 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2988_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2988 unexpected axioms {decl} {axs}"
  logInfo m!"B2988_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``close_centres_read_the_same_signed_integer_and_both_disks
  let some (.thmInfo info) := env.find? decl | throwError "B2988 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalSynchronizedRetainedBubblesAreQuantizedByTheirRelativeCentres.the_actual_synchronized_centre_dichotomy_controls_scale_and_signed_charge, 23),
    (``KnotHolonomy.ProofExecution20261113.OriginalSynchronizedRetainedBubblesAreQuantizedByTheirRelativeCentres.read_the_exact_common_parent_clock, 18)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2988 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2988_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2988 unexpected axioms {decl} {axs}"
  logInfo m!"B2988_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_original_parent_clock_admits_a_maximal_retained_family
  let some (.thmInfo info) := env.find? decl | throwError "B2988 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``the_retained_roster_respects_the_actual_atom, 19),
    (``retained_reads_survive_an_actual_further_clock, 20),
    (``a_maximal_roster_cannot_miss_an_actual_later_profile, 29),
    (``close_centres_read_the_same_signed_integer_and_both_disks, 25),
    (``KnotHolonomy.ProofExecution20261113.OriginalSynchronizedRetainedBubblesAreQuantizedByTheirRelativeCentres.read_the_exact_common_parent_clock, 18),
    (``reverse_the_normalized_distance, 4),
    (``bridge_two_bounded_normalized_distances, 19)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2988 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2988_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2988 unexpected axioms {decl} {axs}"
  logInfo m!"B2988_STD3 {decl} {axs}"

#print axioms the_original_parent_clock_admits_a_maximal_retained_family
end KnotHolonomy.ProofExecution20261113.OriginalMaximalRetainedChargesControlAllFurtherSynchronizedClocks
