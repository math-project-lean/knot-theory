import EndTilt036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace Knot036.Tail

open MeasureTheory Set

/-- A uniform mass bound on the unit strips gives a linear bound on the
mass of the sublevel sets. -/
theorem strip_sum {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (r m : X → ℝ) (hr : Measurable r) (hm : ∀ x, 0 ≤ m x)
    (hi : ∀ t : ℝ, IntegrableOn m {x | r x ≤ t} μ) (R L : ℝ)
    (h : ∀ n : ℕ, (∫ x in {x | |r x - (R + n)| ≤ 1}, m x ∂μ) ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      (∫ x in {x | r x ≤ t}, m x ∂μ) ≤ C * t := by
  let U (t : ℝ) : Set X := {x | r x ≤ t}
  let F (t : ℝ) : ℝ := ∫ x in U t, m x ∂μ
  let B := max L 0
  have hB : 0 ≤ B := le_max_right L 0
  have hmono : Monotone F := by
    intro s t hst
    have hsub : U s ⊆ U t := fun _ hx => le_trans hx hst
    exact setIntegral_mono_set (hi t) (Filter.Eventually.of_forall hm)
      (Filter.Eventually.of_forall hsub)
  have hstep (n : ℕ) : F ((R + (n : ℝ)) + 1) ≤ F (R + n) + B := by
    let a := R + (n : ℝ)
    let V : Set X := {x | a < r x ∧ r x ≤ a + 1}
    let W : Set X := {x | |r x - a| ≤ 1}
    have hV : MeasurableSet V :=
      (measurableSet_lt measurable_const hr).inter (measurableSet_le hr measurable_const)
    have hdisj : Disjoint (U a) V := Set.disjoint_left.mpr fun _ hx hy =>
      (not_lt_of_ge hx) hy.1
    have hsplit : U a ∪ V = U (a + 1) := by
      ext x
      change (r x ≤ a ∨ (a < r x ∧ r x ≤ a + 1)) ↔ r x ≤ a + 1
      constructor
      · rintro (hx | hx)
        · linarith
        · exact hx.2
      · intro hx
        by_cases hxa : r x ≤ a
        · exact Or.inl hxa
        · exact Or.inr ⟨lt_of_not_ge hxa, hx⟩
    have hWsub : W ⊆ U (a + 1) := by
      intro x hx
      have hupper := (abs_le.mp (show |r x - a| ≤ 1 from hx)).2
      change r x ≤ a + 1
      linarith
    have hVsub : V ⊆ W := by
      intro x hx
      have hleft : a < r x := hx.1
      have hright : r x ≤ a + 1 := hx.2
      change |r x - a| ≤ 1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hWV : (∫ x in V, m x ∂μ) ≤ ∫ x in W, m x ∂μ :=
      setIntegral_mono_set ((hi (a + 1)).mono_set hWsub) (Filter.Eventually.of_forall hm)
        (Filter.Eventually.of_forall hVsub)
    have hVbound : (∫ x in V, m x ∂μ) ≤ B :=
      hWV.trans ((h n).trans (le_max_left L 0))
    have hFsplit : F (a + 1) = F a + (∫ x in V, m x ∂μ) := by
      change (∫ x in U (a + 1), m x ∂μ) =
        (∫ x in U a, m x ∂μ) + (∫ x in V, m x ∂μ)
      rw [← hsplit]
      exact setIntegral_union hdisj hV (hi a) ((hi (a + 1)).mono_set (hVsub.trans hWsub))
    change F (a + 1) ≤ F a + B
    rw [hFsplit]
    exact add_le_add le_rfl hVbound
  have hnat (n : ℕ) : F (R + (n : ℝ)) ≤ F R + (n : ℝ) * B := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      calc
        _ ≤ F (R + n) + B := hstep n
        _ ≤ F R + (n : ℝ) * B + B := add_le_add ih le_rfl
        _ = _ := by ring
  let Q := max (-R) 0
  have hQ : 0 ≤ Q := le_max_right (-R) 0
  have hR : -R ≤ Q := le_max_left (-R) 0
  let D := F R + (Q + 1) * B
  have hF : 0 ≤ F R := integral_nonneg hm
  have hD : 0 ≤ D := add_nonneg hF (mul_nonneg (by linarith) hB)
  refine ⟨D + B + 1, by linarith, ?_⟩
  intro t ht
  let s := max (t - R) 0
  let n := Nat.ceil s
  have hs : 0 ≤ s := le_max_right (t - R) 0
  have hts : t - R ≤ s := le_max_left (t - R) 0
  have hsq : s ≤ t + Q := max_le (by linarith) (by linarith)
  have hsn : s ≤ (n : ℝ) := Nat.le_ceil s
  have hn : (n : ℝ) < s + 1 := Nat.ceil_lt_add_one hs
  have hcut : t ≤ R + (n : ℝ) := by linarith
  have hupper : (n : ℝ) ≤ t + Q + 1 := by linarith
  change F t ≤ (D + B + 1) * t
  calc
    F t ≤ F (R + n) := hmono hcut
    _ ≤ F R + (n : ℝ) * B := hnat n
    _ ≤ F R + (t + Q + 1) * B := add_le_add le_rfl (mul_le_mul_of_nonneg_right hupper hB)
    _ = D + B * t := by dsimp [D]; ring
    _ ≤ D * t + B * t := add_le_add (le_mul_of_one_le_right hD ht) le_rfl
    _ = (D + B) * t := by ring
    _ ≤ (D + B + 1) * t := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

#print axioms strip_sum

end Knot036.Tail
