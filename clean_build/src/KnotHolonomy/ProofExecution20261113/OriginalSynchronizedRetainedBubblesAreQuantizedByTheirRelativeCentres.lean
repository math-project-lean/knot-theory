import KnotHolonomy.ProofExecution20261113.OriginalJointPhysicalBubbleChargesControlRelativeScales
import KnotHolonomy.ProofExecution20261113.OriginalRetainedChargeDeterminesItsPhysicalAnnularDefect

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 36000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSynchronizedRetainedBubblesAreQuantizedByTheirRelativeCentres

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
open OriginalRetainedChargeDeterminesItsPhysicalAnnularDefect
open OriginalJointPhysicalBubbleChargesControlRelativeScales

def synchronousPhysicalRead
    (source j : ℕ → ℕ) (e raw : ℕ → E4 → ℝ) (Y : ℕ → E4) (s : ℕ → ℝ)
    (x₀ : E4) (U Kwin : Set E4) (pad : ℕ → FiniteMeasure E4) (Λ : FiniteMeasure E4)
    (p : E4) (clock : ℕ → ℕ)
    (c : B2895NativeRetainedChildParameters) (i : ℕ → ℕ) (ν : Measure E4) (k : ℤ) : Prop :=
  ∃ seq a : ℕ → ℕ, jointClockRead source j e raw Y s x₀ U Kwin pad Λ p c seq ν k ∧
    StrictMono a ∧ seq ∘ a = i ∧ c.parentAt ∘ i = clock

def centreRate (c b : B2895NativeRetainedChildParameters) (i l : ℕ → ℕ) (n : ℕ) : ℝ :=
  dist (c.inheritedCenters (i n)) (b.inheritedCenters (l n)) /
    (c.inheritedScales (i n) + b.inheritedScales (l n))

theorem read_the_exact_common_parent_clock
    {source j : ℕ → ℕ} {e raw : ℕ → E4 → ℝ} {Y : ℕ → E4} {s : ℕ → ℝ}
    {x₀ : E4} {U Kwin : Set E4} {pad : ℕ → FiniteMeasure E4} {Λ : FiniteMeasure E4}
    {p : E4} {clock : ℕ → ℕ} {c : B2895NativeRetainedChildParameters}
    {i : ℕ → ℕ} {ν : Measure E4} {k : ℤ}
    (h : synchronousPhysicalRead source j e raw Y s x₀ U Kwin pad Λ p clock c i ν k) :
    StrictMono clock ∧ Tendsto (pad ∘ clock) atTop (𝓝 Λ) ∧
    (∀ n, 0 < c.inheritedScales (i n)) ∧
    jointCharge k = (ν Set.univ).toReal ∧ 4 * Real.pi ^ 2 ≤ (ν Set.univ).toReal ∧
    ν Set.univ < ⊤ ∧ (∀ z : E4, ν {z} = 0) ∧
    ∀ D : Set E4, IsCompact D →
      Tendsto (fun n => ((pad (clock n) : Measure E4) (c.parentChart (i n) '' D)).toReal)
        atTop (𝓝 ((ν D).toReal)) ∧
      ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, c.parentChart (i n) '' D ⊆ Metric.closedBall p a := by
  obtain ⟨seq,a,hh,ha,rfl,rfl⟩ := h
  obtain ⟨_,hst,hw,_,_,hQ,hF,_,hf,hn,ht,hactual⟩ := hh
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,_,hwc,_⟩ := hactual
  have hσ (n : ℕ) : 0 < c.inheritedScales ((seq ∘ a) n) := by
    rw [← hwc]
    exact (w.exact_scale_chart _).1
  exact ⟨hst.comp ha,hw.comp ha.tendsto_atTop,hσ,hQ,hF,hf,hn,fun D hD =>
    ⟨(ht D hD).1.comp ha.tendsto_atTop,
      fun r hr => ha.tendsto_atTop.eventually ((ht D hD).2 r hr)⟩⟩

theorem the_inverse_parent_coordinate_reads_its_exact_radius
    (c : B2895NativeRetainedChildParameters) (i : ℕ) (hσ : 0 < c.inheritedScales i)
    (x : E4) :
    ∃ y : E4, c.parentChart i y = x ∧
      dist x (c.inheritedCenters i) = 8 * c.inheritedScales i * dist y 0 := by
  let y := (8 * c.inheritedScales i)⁻¹ • (x - c.inheritedCenters i)
  have hy : c.parentChart i y = x := by
    change c.inheritedCenters i + (8 * c.inheritedScales i) •
      ((8 * c.inheritedScales i)⁻¹ • (x - c.inheritedCenters i)) = x
    rw [smul_smul,mul_inv_cancel₀ (by positivity : (8 * c.inheritedScales i) ≠ 0),one_smul]
    abel
  have hz : c.parentChart i 0 = c.inheritedCenters i := by
    simp [B2895NativeRetainedChildParameters.parentChart]
  have h := the_parent_chart_has_its_actual_linear_dilation c i hσ y 0
  rw [hy,hz] at h
  exact ⟨y,hy,h⟩

theorem a_bounded_centre_and_scale_send_the_whole_disk
    (c b : B2895NativeRetainedChildParameters) (i l : ℕ)
    (D C R : ℝ) (hD : 0 < D) (hC : 0 < C) (hR : 0 < R)
    (hσ : 0 < c.inheritedScales i) (hτ : 0 < b.inheritedScales l)
    (hs : c.inheritedScales i ≤ C * b.inheritedScales l)
    (hd : dist (c.inheritedCenters i) (b.inheritedCenters l) ≤
      D * (c.inheritedScales i + b.inheritedScales l)) :
    chartDisk c i R ⊆ chartDisk b l (C * R + D * (C + 1)) := by
  intro x hx
  obtain ⟨y,hy,he⟩ := the_inverse_parent_coordinate_reads_its_exact_radius b l hτ x
  refine ⟨y,Metric.mem_closedBall.mpr ?_,hy⟩
  have hb := every_point_of_a_chart_disk_reads_its_parent_radius c i hσ R x hx
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0 : ℝ) < 8) hτ)
  have h₁ := mul_le_mul_of_nonneg_right hs hR.le
  have h₂ := mul_le_mul_of_nonneg_left hs hD.le
  have h₃ : 0 ≤ D * (C + 1) * b.inheritedScales l := by positivity
  linarith only [dist_triangle x (c.inheritedCenters i) (b.inheritedCenters l),
    hb,hd,he,h₁,h₂,h₃]

theorem a_fixed_disk_carries_the_original_charge_to_any_accuracy
    (Λ : FiniteMeasure E4) (p : E4)
    (μ : ℕ → FiniteMeasure E4) (c : B2895NativeRetainedChildParameters) (i : ℕ → ℕ)
    (ν : Measure E4) (hf : ν Set.univ < ⊤)
    (ht : ∀ D : Set E4, IsCompact D →
      Tendsto (fun n => ((μ n : Measure E4) (c.parentChart (i n) '' D)).toReal)
        atTop (𝓝 ((ν D).toReal))) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, (ν Set.univ).toReal - ε <
      ((μ n : Measure E4) (chartDisk c (i n) R)).toReal := by
  obtain ⟨_,R,_,_,_,hr⟩ := outer_and_inner_radii_exhaust_the_original_masses Λ p 1 ν
    one_pos hf (fun _ => ε) (fun _ => hε)
  obtain ⟨_,_,hR,_,_,_,hlo⟩ := hr 0
  have h : (ν Set.univ).toReal - ε < (ν (Metric.closedBall (0 : E4) (R 0))).toReal := by
    linarith only [hlo,hε]
  exact ⟨R 0,hR,(ht _ (isCompact_closedBall (0 : E4) (R 0))).eventually (Ioi_mem_nhds h)⟩

theorem bounded_relative_centres_exclude_a_collapsing_disk
    (Λ : FiniteMeasure E4) (p : E4) (μ : ℕ → FiniteMeasure E4)
    (c b : B2895NativeRetainedChildParameters) (i l : ℕ → ℕ)
    (ν ν₂ : Measure E4) (D : ℝ) (hD : 0 < D)
    (hσ : ∀ n, 0 < c.inheritedScales (i n)) (hτ : ∀ n, 0 < b.inheritedScales (l n))
    (hf : ν Set.univ < ⊤) (hat : ∀ z : E4, ν {z} = 0)
    (hg : ν₂ Set.univ < ⊤) (hpos : 0 < (ν₂ Set.univ).toReal)
    (ht : ∀ K : Set E4, IsCompact K →
      Tendsto (fun n => ((μ n : Measure E4) (c.parentChart (i n) '' K)).toReal)
        atTop (𝓝 ((ν K).toReal)))
    (hu : ∀ K : Set E4, IsCompact K →
      Tendsto (fun n => ((μ n : Measure E4) (b.parentChart (l n) '' K)).toReal)
        atTop (𝓝 ((ν₂ K).toReal))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop,
      dist (c.inheritedCenters (i n)) (b.inheritedCenters (l n)) ≤
        D * (c.inheritedScales (i n) + b.inheritedScales (l n)) →
      c.inheritedScales (i n) ≤ C * b.inheritedScales (l n) := by
  let η := (ν₂ Set.univ).toReal / 2
  have hη : 0 < η := half_pos hpos
  obtain ⟨R,hR,hm⟩ := a_fixed_disk_carries_the_original_charge_to_any_accuracy
    Λ p μ b l ν₂ hg hu η hη
  obtain ⟨ρ,hρ,hs⟩ := compact_atomless_reads_have_a_uniform_small_ball_cover
    μ c i ν D η hη hf hat ht
  refine ⟨max 1 (R / ρ),le_max_left _ _,?_⟩
  filter_upwards [hm,hs] with n hn hk
  intro hd
  by_cases hle : c.inheritedScales (i n) ≤ b.inheritedScales (l n)
  · exact hle.trans (le_mul_of_one_le_left (hτ n).le (le_max_left _ _))
  have hle' := le_of_not_ge hle
  obtain ⟨x,hx,he⟩ := the_inverse_parent_coordinate_reads_its_exact_radius c (i n)
    (hσ n) (b.inheritedCenters (l n))
  rw [dist_comm] at he
  have hσ₀ := mul_pos (by norm_num : (0 : ℝ) < 8) (hσ n)
  have hx' : x ∈ Metric.closedBall (0 : E4) D := by
    apply Metric.mem_closedBall.mpr
    apply le_of_mul_le_mul_left _ hσ₀
    linarith only [he,hd,mul_le_mul_of_nonneg_left hle' hD.le,mul_pos hD (hσ n)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (R / ρ)) (hτ n).le)
  rw [div_mul_eq_mul_div,le_div_iff₀ hρ]
  by_contra! hbad
  have hsub : chartDisk b (l n) R ⊆ c.parentChart (i n) '' Metric.closedBall x ρ := by
    intro z hz
    obtain ⟨y,hy,_⟩ := the_inverse_parent_coordinate_reads_its_exact_radius c (i n) (hσ n) z
    refine ⟨y,Metric.mem_closedBall.mpr ?_,hy⟩
    have hz' := every_point_of_a_chart_disk_reads_its_parent_radius b (l n) (hτ n) R z hz
    have hdil := the_parent_chart_has_its_actual_linear_dilation c (i n) (hσ n) y x
    rw [hy,hx] at hdil
    apply le_of_mul_le_mul_left _ hσ₀
    linarith only [hdil,hz',hbad]
  have hl := lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
    (hk x hx')
  have hηeq : (ν₂ Set.univ).toReal - η = η := by dsimp only [η]; ring
  rw [hηeq] at hn
  exact (not_lt_of_ge hn.le) hl

theorem a_larger_charge_cannot_fit_into_any_fixed_smaller_charge_disk
    (Λ : FiniteMeasure E4) (p : E4) (μ : ℕ → FiniteMeasure E4)
    (c b : B2895NativeRetainedChildParameters) (i l : ℕ → ℕ)
    (ν ν₂ : Measure E4) (hf : ν Set.univ < ⊤) (hg : ν₂ Set.univ < ⊤)
    (hgap : (ν₂ Set.univ).toReal < (ν Set.univ).toReal)
    (ht : ∀ K : Set E4, IsCompact K →
      Tendsto (fun n => ((μ n : Measure E4) (c.parentChart (i n) '' K)).toReal)
        atTop (𝓝 ((ν K).toReal)))
    (hu : ∀ K : Set E4, IsCompact K →
      Tendsto (fun n => ((μ n : Measure E4) (b.parentChart (l n) '' K)).toReal)
        atTop (𝓝 ((ν₂ K).toReal))) :
    ∃ R : ℝ, 0 < R ∧ ∀ S : ℝ, ∀ᶠ n in atTop,
      ¬ chartDisk c (i n) R ⊆ chartDisk b (l n) S := by
  let ε := ((ν Set.univ).toReal - (ν₂ Set.univ).toReal) / 2
  obtain ⟨R,hR,hlo⟩ := a_fixed_disk_carries_the_original_charge_to_any_accuracy
    Λ p μ c i ν hf ht ε (half_pos (sub_pos.mpr hgap))
  refine ⟨R,hR,fun S => ?_⟩
  have hm := ENNReal.toReal_mono hg.ne
    (measure_mono (Set.subset_univ (Metric.closedBall (0 : E4) S)))
  have hm' : (ν₂ (Metric.closedBall (0 : E4) S)).toReal < (ν Set.univ).toReal - ε := by
    dsimp only [ε]; linarith only [hm,hgap]
  filter_upwards [hlo,(hu _ (isCompact_closedBall (0 : E4) S)).eventually_lt_const hm'] with n h₁ h₂
  intro hsub
  exact (not_lt_of_ge h₁.le)
    (lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)) h₂)

def ExactCentreAndChargeDichotomy : Prop :=
  ∀ (source j : ℕ → ℕ) (e raw : ℕ → E4 → ℝ) (Y : ℕ → E4) (s : ℕ → ℝ)
    (x₀ : E4) (U Kwin : Set E4) (pad : ℕ → FiniteMeasure E4) (Λ : FiniteMeasure E4)
    (p : E4) (clock : ℕ → ℕ)
    (c b : B2895NativeRetainedChildParameters) (i l : ℕ → ℕ)
    (ν ν₂ : Measure E4) (k k₂ : ℤ),
    synchronousPhysicalRead source j e raw Y s x₀ U Kwin pad Λ p clock c i ν k →
    synchronousPhysicalRead source j e raw Y s x₀ U Kwin pad Λ p clock b l ν₂ k₂ →
    (∀ D : ℝ, 0 < D → ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ n in atTop,
        let σ := c.inheritedScales (i n)
        let τ := b.inheritedScales (l n)
        dist (c.inheritedCenters (i n)) (b.inheritedCenters (l n)) ≤ D * (σ + τ) →
        σ ≤ C * τ ∧ τ ≤ C * σ ∧
        ∀ R : ℝ, 0 < R →
          chartDisk c (i n) R ⊆ chartDisk b (l n) (C * R + D * (C + 1)) ∧
          chartDisk b (l n) R ⊆ chartDisk c (i n) (C * R + D * (C + 1))) ∧
    (∀ a : ℕ → ℕ, StrictMono a →
      ¬ Tendsto (centreRate c b i l ∘ a) atTop atTop →
      k = k₂ ∧ (ν Set.univ).toReal = (ν₂ Set.univ).toReal) ∧
    (k ≠ k₂ → Tendsto (centreRate c b i l) atTop atTop)

theorem the_actual_synchronized_centre_dichotomy_controls_scale_and_signed_charge :
    ExactCentreAndChargeDichotomy := by
  intro source j e raw Y s x₀ U Kwin pad Λ p clock c b i l ν ν₂ k k₂ hc hb
  obtain ⟨_,_,hσ,hQ,hF,hf,hat,ht⟩ := read_the_exact_common_parent_clock hc
  obtain ⟨_,_,hτ,hQ',hF',hg,hat',hu⟩ := read_the_exact_common_parent_clock hb
  let μ := pad ∘ clock
  have hν : 0 < (ν Set.univ).toReal := lt_of_lt_of_le (by positivity) hF
  have hν₂ : 0 < (ν₂ Set.univ).toReal := lt_of_lt_of_le (by positivity) hF'
  have hclose : ∀ D : ℝ, 0 < D → ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ n in atTop,
        let σ := c.inheritedScales (i n)
        let τ := b.inheritedScales (l n)
        dist (c.inheritedCenters (i n)) (b.inheritedCenters (l n)) ≤ D * (σ + τ) →
        σ ≤ C * τ ∧ τ ≤ C * σ ∧
        ∀ R : ℝ, 0 < R →
          chartDisk c (i n) R ⊆ chartDisk b (l n) (C * R + D * (C + 1)) ∧
          chartDisk b (l n) R ⊆ chartDisk c (i n) (C * R + D * (C + 1)) := by
    intro D hD
    obtain ⟨A,hA,h₁⟩ := bounded_relative_centres_exclude_a_collapsing_disk Λ p μ c b i l ν ν₂
      D hD hσ hτ hf hat hg hν₂ (fun K h => (ht K h).1) (fun K h => (hu K h).1)
    obtain ⟨B,hB,h₂⟩ := bounded_relative_centres_exclude_a_collapsing_disk Λ p μ b c l i ν₂ ν
      D hD hτ hσ hg hat' hf hν (fun K h => (hu K h).1) (fun K h => (ht K h).1)
    let C := max A B
    have hC : 1 ≤ C := hA.trans (le_max_left _ _)
    have hc' : 0 < C := one_pos.trans_le hC
    refine ⟨C,hC,?_⟩
    filter_upwards [h₁,h₂] with n h h'
    intro σ τ hd
    have hd' : dist (b.inheritedCenters (l n)) (c.inheritedCenters (i n)) ≤ D * (τ + σ) := by
      rw [dist_comm,add_comm τ σ]
      exact hd
    have hst : σ ≤ C * τ := (h hd).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hτ n).le)
    have hts : τ ≤ C * σ := (h' hd').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hσ n).le)
    exact ⟨hst,hts,fun R hR =>
      ⟨a_bounded_centre_and_scale_send_the_whole_disk c b _ _ D C R hD hc' hR (hσ n) (hτ n) hst hd,
       a_bounded_centre_and_scale_send_the_whole_disk b c _ _ D C R hD hc' hR (hτ n) (hσ n) hts hd'⟩⟩
  have hescape (hne : k ≠ k₂) : Tendsto (centreRate c b i l) atTop atTop := by
    have hne' : (ν Set.univ).toReal ≠ (ν₂ Set.univ).toReal := by
      rw [← hQ,← hQ']
      intro h
      have he : -(k : ℝ) = -(k₂ : ℝ) := mul_left_cancel₀
        (by positivity : (4 : ℝ) * Real.pi ^ 2 ≠ 0) h
      have hcast : (k : ℝ) = (k₂ : ℝ) := neg_injective he
      exact hne (by exact_mod_cast hcast)
    refine tendsto_atTop.2 ?_
    intro t
    let D := max t 1
    obtain ⟨C,hC,hcomp⟩ := hclose D (one_pos.trans_le (le_max_right _ _))
    have hdist (n : ℕ) (h : centreRate c b i l n < t) :
        dist (c.inheritedCenters (i n)) (b.inheritedCenters (l n)) ≤
          D * (c.inheritedScales (i n) + b.inheritedScales (l n)) :=
      (div_le_iff₀ (add_pos (hσ n) (hτ n))).1 (h.le.trans (le_max_left _ _))
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · obtain ⟨R,hR,hn⟩ := a_larger_charge_cannot_fit_into_any_fixed_smaller_charge_disk
        Λ p μ b c l i ν₂ ν hg hf hlt (fun K h => (hu K h).1) (fun K h => (ht K h).1)
      filter_upwards [hcomp,hn (C * R + D * (C + 1))] with n h hn'
      exact le_of_not_gt (fun hbad => hn' (((h (hdist n hbad)).2.2 R hR).2))
    · obtain ⟨R,hR,hn⟩ := a_larger_charge_cannot_fit_into_any_fixed_smaller_charge_disk
        Λ p μ c b i l ν ν₂ hf hg hgt (fun K h => (ht K h).1) (fun K h => (hu K h).1)
      filter_upwards [hcomp,hn (C * R + D * (C + 1))] with n h hn'
      exact le_of_not_gt (fun hbad => hn' (((h (hdist n hbad)).2.2 R hR).1))
  refine ⟨hclose,?_,hescape⟩
  intro a ha hne
  have he : k = k₂ := by
    by_contra h
    exact hne ((hescape h).comp ha.tendsto_atTop)
  exact ⟨he,hQ.symm.trans ((congrArg jointCharge he).trans hQ')⟩

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_inverse_parent_coordinate_reads_its_exact_radius
  let some (.thmInfo info) := env.find? decl | throwError "B2985 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalJointPhysicalBubbleChargesControlRelativeScales.the_parent_chart_has_its_actual_linear_dilation, 5)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2985 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2985_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2985 unexpected axioms {decl} {axs}"
  logInfo m!"B2985_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``a_bounded_centre_and_scale_send_the_whole_disk
  let some (.thmInfo info) := env.find? decl | throwError "B2985 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``the_inverse_parent_coordinate_reads_its_exact_radius, 4),
    (``KnotHolonomy.ProofExecution20261113.OriginalJointPhysicalBubbleChargesControlRelativeScales.every_point_of_a_chart_disk_reads_its_parent_radius, 6)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2985 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2985_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2985 unexpected axioms {decl} {axs}"
  logInfo m!"B2985_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``a_fixed_disk_carries_the_original_charge_to_any_accuracy
  let some (.thmInfo info) := env.find? decl | throwError "B2985 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalRetainedChargeDeterminesItsPhysicalAnnularDefect.outer_and_inner_radii_exhaust_the_original_masses, 8)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2985 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2985_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2985 unexpected axioms {decl} {axs}"
  logInfo m!"B2985_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``bounded_relative_centres_exclude_a_collapsing_disk
  let some (.thmInfo info) := env.find? decl | throwError "B2985 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``a_fixed_disk_carries_the_original_charge_to_any_accuracy, 10),
    (``KnotHolonomy.ProofExecution20261113.OriginalJointPhysicalBubbleChargesControlRelativeScales.compact_atomless_reads_have_a_uniform_small_ball_cover, 10),
    (``the_inverse_parent_coordinate_reads_its_exact_radius, 4),
    (``KnotHolonomy.ProofExecution20261113.OriginalJointPhysicalBubbleChargesControlRelativeScales.every_point_of_a_chart_disk_reads_its_parent_radius, 6),
    (``KnotHolonomy.ProofExecution20261113.OriginalJointPhysicalBubbleChargesControlRelativeScales.the_parent_chart_has_its_actual_linear_dilation, 5)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2985 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2985_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2985 unexpected axioms {decl} {axs}"
  logInfo m!"B2985_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``a_larger_charge_cannot_fit_into_any_fixed_smaller_charge_disk
  let some (.thmInfo info) := env.find? decl | throwError "B2985 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``a_fixed_disk_carries_the_original_charge_to_any_accuracy, 10)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2985 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2985_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2985 unexpected axioms {decl} {axs}"
  logInfo m!"B2985_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_actual_synchronized_centre_dichotomy_controls_scale_and_signed_charge
  let some (.thmInfo info) := env.find? decl | throwError "B2985 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``read_the_exact_common_parent_clock, 18),
    (``bounded_relative_centres_exclude_a_collapsing_disk, 19),
    (``a_bounded_centre_and_scale_send_the_whole_disk, 14),
    (``a_larger_charge_cannot_fit_into_any_fixed_smaller_charge_disk, 14)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2985 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2985_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2985 unexpected axioms {decl} {axs}"
  logInfo m!"B2985_STD3 {decl} {axs}"

#print axioms the_actual_synchronized_centre_dichotomy_controls_scale_and_signed_charge
end KnotHolonomy.ProofExecution20261113.OriginalSynchronizedRetainedBubblesAreQuantizedByTheirRelativeCentres
