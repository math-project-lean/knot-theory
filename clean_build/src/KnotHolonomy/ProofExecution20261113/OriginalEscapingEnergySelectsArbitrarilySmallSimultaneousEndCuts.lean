import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Topology

namespace KnotHolonomy.ProofExecution20261113.OriginalEscapingEnergySelectsArbitrarilySmallSimultaneousEndCuts

private theorem small_drop (f : ℕ → ℝ) (N : ℕ) (θ : ℝ)
    (hlarge : f 0 < (N : ℝ) * θ) (hN : 0 ≤ f N) :
    ∃ i : ℕ, i < N ∧ f i - f (i + 1) ≤ θ := by
  by_contra hnone
  have hsum : ∀ n : ℕ, n ≤ N → (n : ℝ) * θ + f n ≤ f 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hstep : θ < f n - f (n + 1) :=
        lt_of_not_ge (fun h => hnone ⟨n, hn, h⟩)
      rw [Nat.cast_succ]
      linarith only [hstep, ih (Nat.le_of_succ_le hn)]
  linarith only [hlarge, hsum N le_rfl, hN]

theorem failure_of_uniform_tightness_selects_increasing_good_cuts_with_both_slice_energies_tending_to_zero :
  ∀ (A : ℝ) (T : ℕ → ℝ → ℝ) (B : ℕ → Bool → ℝ → ℝ) (G : ℕ → ℝ → Prop),
    (∀ j, Antitone (T j)) →
    (∀ j t, 2 ≤ t → 0 ≤ T j t ∧ T j t ≤ A) →
    (∀ j a θ, 2 ≤ a → 0 < θ → T j a - T j (a+1) ≤ θ →
      ∃ t ∈ Ioo a (a+1), G j t ∧ (∀ e, 0 ≤ B j e t ∧ B j e t ≤ 2 * θ)) →
    (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) ∨
    ∃ (η : ℝ) (j : ℕ → ℕ) (t : ℕ → ℝ), 0 < η ∧
      StrictMono t ∧ Tendsto t atTop atTop ∧
      (∀ n : ℕ, (n : ℝ) + 2 < t n ∧ G (j n) (t n) ∧ η ≤ T (j n) (t n) ∧
        ∀ e, 0 ≤ B (j n) e (t n) ∧ B (j n) e (t n) ≤ 1 / ((n : ℝ) + 1)) ∧
      ∀ e, Tendsto (fun n => B (j n) e (t n)) atTop (𝓝 0) := by
  classical
  intro A T B G hanti hbound hcut
  by_cases ht : ∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η
  · exact Or.inl ht
  right
  obtain ⟨η, hbad⟩ := not_forall.mp ht
  have hη : 0 < η := by
    by_contra h
    exact hbad fun hp => (h hp).elim
  have escape (R : ℝ) (hR : 2 ≤ R) : ∃ j, η ≤ T j R := by
    by_contra h
    apply hbad
    intro _
    refine ⟨R, hR, ?_⟩
    intro j t hRt
    exact (hanti j hRt).trans_lt (lt_of_not_ge fun he => h ⟨j, he⟩)
  have pick (n : ℕ) (s : ℝ) :
      ∃ j : ℕ, ∃ t : ℝ, s < t ∧ (n : ℝ) + 2 < t ∧ G j t ∧ η ≤ T j t ∧
        ∀ e, 0 ≤ B j e t ∧ B j e t ≤ 1 / ((n : ℝ) + 1) := by
    let a := max s ((n : ℝ) + 2)
    have ha : 2 ≤ a := le_trans (le_add_of_nonneg_left (Nat.cast_nonneg n)) (le_max_right _ _)
    let θ := (1 / ((n : ℝ) + 1)) / 2
    have hθ : 0 < θ := by unfold θ; positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (A / θ)
    have hlarge := (div_lt_iff₀ hθ).mp hN
    obtain ⟨j, hj⟩ := escape (a + N) (ha.trans (le_add_of_nonneg_right (Nat.cast_nonneg N)))
    let f (i : ℕ) := T j (a + i)
    have hf0 : f 0 ≤ A := by simpa only [f, Nat.cast_zero, add_zero] using (hbound j a ha).2
    obtain ⟨i, hi, hd⟩ := small_drop f N θ (hf0.trans_lt hlarge) (hη.le.trans hj)
    have hai : a ≤ a + i := le_add_of_nonneg_right (Nat.cast_nonneg i)
    have hd' : T j (a + i) - T j (a + i + 1) ≤ θ := by
      simpa only [f, Nat.cast_succ, add_assoc] using hd
    obtain ⟨t, ht, hg, hb⟩ := hcut j (a + i) θ (ha.trans hai) hθ hd'
    have hat := hai.trans_lt ht.1
    have hit : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hi)
    have htN : t ≤ a + N := by linarith only [ht.2, hit]
    refine ⟨j, t, (le_max_left _ _).trans_lt hat, (le_max_right _ _).trans_lt hat,
      hg, hj.trans (hanti j htN), ?_⟩
    intro e
    exact ⟨(hb e).1, (hb e).2.trans_eq (by unfold θ; ring)⟩
  let index (n : ℕ) (s : ℝ) := (pick n s).choose
  let cut (n : ℕ) (s : ℝ) := (pick n s).choose_spec.choose
  let start : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) 2 cut
  let j (n : ℕ) := index n (start n)
  let t (n : ℕ) := cut n (start n)
  have spec (n : ℕ) : start n < t n ∧ (n : ℝ) + 2 < t n ∧ G (j n) (t n) ∧
      η ≤ T (j n) (t n) ∧
      ∀ e, 0 ≤ B (j n) e (t n) ∧ B (j n) e (t n) ≤ 1 / ((n : ℝ) + 1) :=
    (pick n (start n)).choose_spec.choose_spec
  refine ⟨η, j, t, hη, strictMono_nat_of_lt_succ (fun n => (spec (n + 1)).1),
    ?_, fun n => (spec n).2, ?_⟩
  · refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    exact (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)).trans (spec n).2.1.le
  · intro e
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => ((spec n).2.2.2.2 e).1)
      (fun n => ((spec n).2.2.2.2 e).2)

end KnotHolonomy.ProofExecution20261113.OriginalEscapingEnergySelectsArbitrarilySmallSimultaneousEndCuts
