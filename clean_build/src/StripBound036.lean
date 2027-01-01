import StripSum036
import Slider036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Knot036.Tail

open MeasureTheory Set

/-- Uniform bounds for the weighted integer strips control the compact
sublevels linearly and give a uniform bound for all unit slabs. -/
theorem strip_bounds {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (r H a m : X → ℝ) (hr : Continuous r) (hk : ∀ t : ℝ, IsCompact {x | r x ≤ t})
    (he : ∀ x, 0 < r x → H x = r x) (ha : Continuous a) (ha0 : ∀ x, 0 ≤ a x)
    (ham : ∀ x, a x ≤ m x) (R L : ℝ)
    (hi : ∀ j : ℕ, Integrable (fun x => curtain (H x - (R + j)) ^ 2 * m x) μ)
    (hb : ∀ j : ℕ, (∫ x, curtain (H x - (R + j)) ^ 2 * m x ∂μ) ≤ L) :
    (∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 1 ≤ t → (∫ x in {x | r x ≤ t}, a x ∂μ) ≤ A * t) ∧
    (∃ A : ℝ, ∀ t : ℝ, 1 ≤ t → (∫ x in {x | t ≤ r x ∧ r x ≤ t + 1}, a x ∂μ) ≤ A) := by
  let n₀ := Nat.ceil (3 - R)
  let S := R + (n₀ : ℝ)
  have hS : 3 ≤ S := by
    have hceil : 3 - R ≤ (n₀ : ℝ) := Nat.le_ceil (3 - R)
    dsimp only [S]
    linarith
  have hcenter (j : ℕ) : R + ((n₀ + j : ℕ) : ℝ) = S + (j : ℝ) := by
    simp only [S, Nat.cast_add, add_assoc]
  let g (j : ℕ) (x : X) : ℝ := curtain (H x - (S + j)) ^ 2 * m x
  have hg (j : ℕ) : Integrable (g j) μ := by
    simpa only [g, hcenter j] using hi (n₀ + j)
  have hgBound (j : ℕ) : (∫ x, g j x ∂μ) ≤ L := by
    simpa only [g, hcenter j] using hb (n₀ + j)
  have hg0 (j : ℕ) (x : X) : 0 ≤ g j x :=
    mul_nonneg (sq_nonneg _) ((ha0 x).trans (ham x))
  have haI (t : ℝ) : IntegrableOn a {x | r x ≤ t} μ :=
    ha.continuousOn.integrableOn_compact' (hk t) (measurableSet_le hr.measurable measurable_const)
  have hmass (j : ℕ) (V : Set X) (hV : MeasurableSet V)
      (hstrip : ∀ x ∈ V, |r x - (S + j)| ≤ 1) : (∫ x in V, a x ∂μ) ≤ L := by
    have hVsub : V ⊆ {x | r x ≤ S + (j : ℝ) + 1} := by
      intro x hx
      have hs := (abs_le.mp (hstrip x hx)).2
      change r x ≤ S + (j : ℝ) + 1
      linarith
    have hpoint (x : X) (hx : x ∈ V) : a x ≤ g j x := by
      have hs := (abs_le.mp (hstrip x hx)).1
      have hrpos : 0 < r x := by linarith [Nat.cast_nonneg (α := ℝ) j]
      change a x ≤ curtain (H x - (S + j)) ^ 2 * m x
      rw [he x hrpos, curtain_one (hstrip x hx), one_pow, one_mul]
      exact ham x
    calc
      (∫ x in V, a x ∂μ) ≤ ∫ x in V, g j x ∂μ :=
        setIntegral_mono_on ((haI _).mono_set hVsub) (hg j).integrableOn hV hpoint
      _ ≤ ∫ x, g j x ∂μ := setIntegral_le_integral (hg j) (Filter.Eventually.of_forall (hg0 j))
      _ ≤ L := hgBound j
  have hstrip (j : ℕ) : (∫ x in {x | |r x - (S + j)| ≤ 1}, a x ∂μ) ≤ L :=
    hmass j _ (measurableSet_le (hr.sub continuous_const).abs.measurable measurable_const)
      (fun _ hx => hx)
  obtain ⟨A, hA, hlinear⟩ := strip_sum μ r a hr.measurable ha0 haI S L hstrip
  refine ⟨⟨A, hA.le, hlinear⟩, ?_⟩
  let E := ∫ x in {x | r x ≤ S + 1}, a x ∂μ
  refine ⟨max L E, ?_⟩
  intro t _
  let V : Set X := {x | t ≤ r x ∧ r x ≤ t + 1}
  have hV : MeasurableSet V :=
    (measurableSet_le measurable_const hr.measurable).inter
      (measurableSet_le hr.measurable measurable_const)
  by_cases hSt : S ≤ t
  · let j := Nat.ceil (t - S)
    have hlo : t - S ≤ (j : ℝ) := Nat.le_ceil (t - S)
    have hhi : (j : ℝ) < t - S + 1 := Nat.ceil_lt_add_one (sub_nonneg.mpr hSt)
    have hfit (x : X) (hx : x ∈ V) : |r x - (S + j)| ≤ 1 := by
      have hleft : t ≤ r x := hx.1
      have hright : r x ≤ t + 1 := hx.2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact (hmass j V hV hfit).trans (le_max_left L E)
  · have htS : t ≤ S := le_of_lt (lt_of_not_ge hSt)
    have hsub : V ⊆ {x | r x ≤ S + 1} := fun _ hx =>
      le_trans hx.2 (add_le_add htS le_rfl)
    have hle : (∫ x in V, a x ∂μ) ≤ E :=
      setIntegral_mono_set (haI (S + 1)) (Filter.Eventually.of_forall ha0)
        (Filter.Eventually.of_forall hsub)
    exact hle.trans (le_max_right L E)

#print axioms strip_bounds

end Knot036.Tail
