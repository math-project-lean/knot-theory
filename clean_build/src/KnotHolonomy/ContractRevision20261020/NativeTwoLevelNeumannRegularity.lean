import KnotHolonomy.ContractRevision20261020.NativeBesselInclusions
import Mathlib.Analysis.SpecificLimits.Normed

/-! A genuine two-level inverse construction. The regular solution is
an absolutely convergent series in the original higher Banach space.
Uniqueness in the lower space then identifies its image with the given
weak solution. No second distribution or regularity assumption on that
weak solution is introduced. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function MeasureTheory TemperedDistribution
open scoped Topology BesselPotentialSpace BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

section Banach

variable {E₀ E₁ : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]

/-- A strict lower-space contraction has a unique solution with each
fixed forcing term. -/
theorem nativeContraction_fixedPoint_unique (T : E₀ →L[ℂ] E₀)
    (c : ℝ) (hc : c < 1) (hT : ∀ x, ‖T x‖ ≤ c * ‖x‖)
    (f u v : E₀) (hu : u = T u + f) (hv : v = T v + f) : u = v := by
  have hd : u-v = T (u-v) := by
    calc
      u-v = (T u+f)-(T v+f) := congrArg₂ (fun x y : E₀ => x-y) hu hv
      _ = T u-T v := by abel
      _ = T (u-v) := (map_sub T u v).symm
  have hn : ‖u-v‖ ≤ c * ‖u-v‖ := by
    calc
      ‖u-v‖ = ‖T (u-v)‖ := congrArg norm hd
      _ ≤ c * ‖u-v‖ := hT (u-v)
  have hz : ‖u-v‖ = 0 := le_antisymm
    (by nlinarith [norm_nonneg (u-v)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- A higher norm with a weighted lower norm controls every iterate.
The expression is used only as an estimate on the original spaces. -/
theorem nativeTwoLevel_iterate_bound
    (inc : E₁ →L[ℂ] E₀) (T : E₁ →L[ℂ] E₁)
    (q Λ : ℝ) (hq : 0 ≤ q) (hΛ : 0 ≤ Λ)
    (hT : ∀ x, ‖T x‖ + Λ * ‖inc (T x)‖ ≤ q * (‖x‖ + Λ * ‖inc x‖))
    (f : E₁) (n : ℕ) :
    ‖(T : E₁ → E₁)^[n] f‖ + Λ * ‖inc ((T : E₁ → E₁)^[n] f)‖ ≤
      q^n * (‖f‖ + Λ * ‖inc f‖) := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply,pow_zero,one_mul,le_refl]
  | succ n hn =>
      rw [Function.iterate_succ_apply']
      apply (hT _).trans
      calc
        _ ≤ q * (q^n * (‖f‖ + Λ * ‖inc f‖)) :=
          mul_le_mul_of_nonneg_left hn hq
        _ = _ := by rw [pow_succ]; ring

/-- Absolute convergence in the original higher Banach space follows
from the two-level estimate. -/
theorem nativeTwoLevel_iterates_summable
    (inc : E₁ →L[ℂ] E₀) (T : E₁ →L[ℂ] E₁)
    (q Λ : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (hΛ : 0 ≤ Λ)
    (hT : ∀ x, ‖T x‖ + Λ * ‖inc (T x)‖ ≤ q * (‖x‖ + Λ * ‖inc x‖))
    (f : E₁) : Summable (fun n : ℕ => (T : E₁ → E₁)^[n] f) := by
  apply ((summable_geometric_of_lt_one hq hq1).mul_right
    (‖f‖ + Λ * ‖inc f‖)).of_norm_bounded
  intro n
  exact (le_add_of_nonneg_right (mul_nonneg hΛ (norm_nonneg _))).trans
    (nativeTwoLevel_iterate_bound inc T q Λ hq hΛ hT f n)

/-- The convergent series solves the actual higher-space equation. -/
theorem nativeNeumannSeries_fixedPoint (T : E₁ →L[ℂ] E₁) (f : E₁)
    (hs : Summable (fun n : ℕ => (T : E₁ → E₁)^[n] f)) :
    (∑' n : ℕ, (T : E₁ → E₁)^[n] f) =
      T (∑' n : ℕ, (T : E₁ → E₁)^[n] f) + f := by
  calc
    _ = f + ∑' n : ℕ, (T : E₁ → E₁)^[n+1] f := by
      simpa only [Function.iterate_zero_apply] using hs.tsum_eq_zero_add
    _ = f + ∑' n : ℕ, T ((T : E₁ → E₁)^[n] f) := by
      simp only [Function.iterate_succ_apply']
    _ = f + T (∑' n : ℕ, (T : E₁ → E₁)^[n] f) := by rw [T.map_tsum hs]
    _ = _ := add_comm _ _

/-- Smallness is required for the higher-order coefficient amplitude
and the lower contraction, while the lower-order cost B is arbitrary.
The resulting regular solution maps to the given weak solution. -/
theorem nativeTwoLevelNeumann_regularizes
    (inc : E₁ →L[ℂ] E₀) (T₀ : E₀ →L[ℂ] E₀) (T₁ : E₁ →L[ℂ] E₁)
    (hcomm : ∀ x, inc (T₁ x) = T₀ (inc x))
    (a c B : ℝ) (ha0 : 0 ≤ a) (hc0 : 0 ≤ c) (hB : 0 ≤ B)
    (ha : a < 1) (hc : c < 1)
    (hT₀ : ∀ x, ‖T₀ x‖ ≤ c * ‖x‖)
    (hT₁ : ∀ x, ‖T₁ x‖ ≤ a * ‖x‖ + B * ‖inc x‖)
    (f : E₁) (u : E₀) (hu : u = T₀ u + inc f) :
    ∃ v : E₁, inc v = u ∧ v = T₁ v + f := by
  let q : ℝ := (max a c + 1)/2
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    have hm : max a c < 1 := max_lt ha hc
    dsimp [q]
    linarith
  have haq : a ≤ q := by
    have ham := le_max_left a c
    have hm : max a c < 1 := max_lt ha hc
    dsimp [q]
    linarith
  have hcq : c < q := by
    have hcm := le_max_right a c
    have hm : max a c < 1 := max_lt ha hc
    dsimp [q]
    linarith
  let Λ : ℝ := B/(q-c)
  have hΛ : 0 ≤ Λ := div_nonneg hB (sub_nonneg.mpr hcq.le)
  have hΛeq : Λ * (q-c) = B := div_mul_cancel₀ B (sub_ne_zero.mpr hcq.ne')
  have hweighted (x : E₁) :
      ‖T₁ x‖ + Λ * ‖inc (T₁ x)‖ ≤ q * (‖x‖ + Λ * ‖inc x‖) := by
    rw [hcomm]
    calc
      _ ≤ (a * ‖x‖ + B * ‖inc x‖) + Λ * (c * ‖inc x‖) :=
        add_le_add (hT₁ x) (mul_le_mul_of_nonneg_left (hT₀ (inc x)) hΛ)
      _ ≤ q * (‖x‖ + Λ * ‖inc x‖) := by
        have hax := mul_le_mul_of_nonneg_right haq (norm_nonneg x)
        have hbalance : B + Λ*c = Λ*q := by nlinarith [hΛeq]
        calc
          _ = a * ‖x‖ + (B + Λ*c) * ‖inc x‖ := by ring
          _ = a * ‖x‖ + (Λ*q) * ‖inc x‖ := by rw [hbalance]
          _ ≤ q * ‖x‖ + (Λ*q) * ‖inc x‖ := add_le_add hax le_rfl
          _ = _ := by ring
  have hs := nativeTwoLevel_iterates_summable inc T₁ q Λ hq0 hq1 hΛ hweighted f
  let v : E₁ := ∑' n : ℕ, (T₁ : E₁ → E₁)^[n] f
  have hv : v = T₁ v + f := nativeNeumannSeries_fixedPoint T₁ f hs
  have hinc : inc v = T₀ (inc v) + inc f := by
    calc
      inc v = inc (T₁ v+f) := congrArg inc hv
      _ = _ := by rw [map_add,hcomm]
  exact ⟨v,nativeContraction_fixedPoint_unique T₀ c hc hT₀ (inc f) (inc v) u hinc hu,hv⟩

end Banach

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The actual H⁰ solution gains H¹ as the same tempered distribution,
under compatible estimates for the actual operators on those spaces. -/
theorem nativeBessel_twoLevel_regularizes
    (T₀ : H^{0}(V,W) →L[ℂ] H^{0}(V,W))
    (T₁ : H^{1}(V,W) →L[ℂ] H^{1}(V,W))
    (hcomm : ∀ x, nativeBesselInclusion 1 0 zero_le_one (T₁ x) =
      T₀ (nativeBesselInclusion 1 0 zero_le_one x))
    (a c B : ℝ) (ha0 : 0 ≤ a) (hc0 : 0 ≤ c) (hB : 0 ≤ B)
    (ha : a < 1) (hc : c < 1)
    (hT₀ : ∀ x, ‖T₀ x‖ ≤ c * ‖x‖)
    (hT₁ : ∀ x, ‖T₁ x‖ ≤ a * ‖x‖ +
      B * ‖nativeBesselInclusion 1 0 zero_le_one x‖)
    (f : H^{1}(V,W)) (u : H^{0}(V,W))
    (hu : u = T₀ u + nativeBesselInclusion 1 0 zero_le_one f) :
    ∃ v : H^{1}(V,W), v.toDistr = u.toDistr ∧ v = T₁ v + f := by
  obtain ⟨v,hv,hfix⟩ := nativeTwoLevelNeumann_regularizes
    (nativeBesselInclusion 1 0 zero_le_one) T₀ T₁ hcomm
    a c B ha0 hc0 hB ha hc hT₀ hT₁ f u hu
  refine ⟨v,?_,hfix⟩
  simpa only [nativeBesselInclusion_toDistr] using congrArg BesselPotentialSpace.toDistr hv

end KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
