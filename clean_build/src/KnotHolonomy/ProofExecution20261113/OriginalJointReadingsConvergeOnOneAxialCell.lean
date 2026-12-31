import KnotHolonomy.ProofExecution20261113.OriginalAxialProfilesHaveTheirMeasurableJointCellTests
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal Topology InnerProductSpace
open KnotHolonomy.ProofExecution20261113.OriginalAxialProfilesHaveTheirMeasurableJointCellTests

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalJointReadingsConvergeOnOneAxialCell

-- Only the difference is extended by zero. No global measurability or decay
-- of the original approximants is needed outside the prescribed cell.
private theorem cell_change {X : Type} [NormedAddCommGroup X]
    {τ : Measure ℝ} {l r : ℝ} (β : ℝ → X) (F : ℕ → ℝ → X)
    (hβ : MemLp β 2 τ)
    (hF : ∀ j, MemLp (F j) 2 (τ.restrict (Icc l r)))
    (hlim : Tendsto (fun j => eLpNorm (F j - β) 2 (τ.restrict (Icc l r))) atTop (𝓝 0)) :
    let G := fun j t => if t ∈ Icc l r then F j t else β t
    (∀ j, MemLp (G j) 2 τ) ∧
    Tendsto (fun j => eLpNorm (G j - β) 2 τ) atTop (𝓝 0) := by
  intro G
  have heq (j : ℕ) : G j - β = (Icc l r).indicator (F j - β) := by
    funext t
    by_cases ht : t ∈ Icc l r
    · simp only [G, Pi.sub_apply, ite_eq_left ht, indicator_of_mem ht]
    · simp only [G, Pi.sub_apply, ite_eq_right ht, sub_self, indicator_of_notMem ht]
  constructor
  · intro j
    have hd : MemLp (G j - β) 2 τ := by
      rw [heq, memLp_indicator_iff_restrict measurableSet_Icc]
      exact (hF j).sub (hβ.restrict _)
    simpa only [sub_add_cancel] using hd.add hβ
  · simp_rw [heq, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc]
    exact hlim

private theorem cell_limit_in_Lp {X : Type} [NormedAddCommGroup X]
    {τ : Measure ℝ} (D : ℕ → ℝ → X)
    (hD : ∀ j, MemLp (D j) 2 τ)
    (hlim : Tendsto (fun j => eLpNorm (D j) 2 τ) atTop (𝓝 0)) :
    Tendsto (fun j => (hD j).toLp (D j)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [Lp.norm_toLp]
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  simpa only [Function.comp_def, ENNReal.toReal_zero] using h

private theorem mapped_cell_limit {X H : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {τ : Measure ℝ} (A : X →L[ℝ] H) (D : ℕ → ℝ → X)
    (hD : ∀ j, MemLp (D j) 2 τ)
    (hlim : Tendsto (fun j => eLpNorm (D j) 2 τ) atTop (𝓝 0)) :
    Tendsto (fun j => ‖A.compLpL 2 τ ((hD j).toLp (D j))‖ ^ 2) atTop (𝓝 0) := by
  have h := cell_limit_in_Lp D hD hlim
  have hm := ((A.compLpL 2 τ).continuous.tendsto 0).comp h
  simpa only [Function.comp_def, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    using hm.norm.pow 2

private theorem mapped_cell_ae {X H : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {τ : Measure ℝ} (A : X →L[ℝ] H) (G β : ℝ → X)
    (hD : MemLp (G - β) 2 τ) :
    ∀ᵐ t ∂τ, A.compLpL 2 τ (hD.toLp (G - β)) t = A (G t) - A (β t) := by
  filter_upwards [A.coeFn_compLpL (hD.toLp (G - β)), hD.coeFn_toLp] with t ht hd
  exact ht.trans (by rw [hd, Pi.sub_apply, map_sub])

private theorem space_square {Y E : Type} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Y} (u v : Lp E 2 μ) (f g : Y → E)
    (hf : ∀ᵐ q ∂μ, f q = u q) (hg : ∀ᵐ q ∂μ, g q = v q) :
    (∫ q, ‖f q - g q‖ ^ 2 ∂μ) = ‖u - v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, hg, Lp.coeFn_sub u v] with q hq hq' hs
  rw [hq, hq', hs, Pi.sub_apply, real_inner_self_eq_norm_sq]

-- Fubini is used only after product integrability has been proved. The
-- iterated almost-everywhere statements suffice for both section integrals.
private theorem joint_square {Y E : Type} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Y} {τ : Measure ℝ} [SFinite μ] [SFinite τ]
    (U V : ℝ → Lp E 2 μ) (f g : ℝ × Y → E)
    (hf : MemLp f 2 (τ.prod μ)) (hg : MemLp g 2 (τ.prod μ))
    (hU : ∀ᵐ t ∂τ, ∀ᵐ q ∂μ, f (t,q) = U t q)
    (hV : ∀ᵐ t ∂τ, ∀ᵐ q ∂μ, g (t,q) = V t q) :
    (∫ z, ‖f z - g z‖ ^ 2 ∂(τ.prod μ)) = ∫ t, ‖U t - V t‖ ^ 2 ∂τ := by
  have hd := hf.sub hg
  have hi : Integrable (fun z => ‖f z - g z‖ ^ 2) (τ.prod μ) :=
    (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hU, hV] with t ht ht'
  exact space_square (U t) (V t) (fun q => f (t,q)) (fun q => g (t,q)) ht ht'

private theorem mapped_square {X H : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {τ : Measure ℝ} (A : X →L[ℝ] H) (G β : ℝ → X)
    (hD : MemLp (G - β) 2 τ) :
    (∫ t, ‖A (G t) - A (β t)‖ ^ 2 ∂τ) =
      ‖A.compLpL 2 τ (hD.toLp (G - β))‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mapped_cell_ae A G β hD] with t ht
  rw [ht, real_inner_self_eq_norm_sq]

-- Identify the precise restricted energy before applying the operator norm
-- bound. In particular the estimate also works on a degenerate cell.
private theorem cell_energy {X H : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {τ : Measure ℝ} (A : X →L[ℝ] H) (F β : ℝ → X) (l r : ℝ)
    (hF : MemLp F 2 (τ.restrict (Icc l r)))
    (hβ : MemLp β 2 τ) :
    let G := fun t => if t ∈ Icc l r then F t else β t
    (∫ t, ‖A (G t) - A (β t)‖ ^ 2 ∂τ) =
      (∫ t in Icc l r, ‖A (F t) - A (β t)‖ ^ 2 ∂τ) ∧
    (∫ t, ‖A (G t) - A (β t)‖ ^ 2 ∂τ) ≤
      ‖A‖ ^ 2 * (eLpNorm (F - β) 2 (τ.restrict (Icc l r))).toReal ^ 2 := by
  intro G
  let D := fun t => ‖A (F t) - A (β t)‖ ^ 2
  have heq : (fun t => ‖A (G t) - A (β t)‖ ^ 2) = (Icc l r).indicator D := by
    funext t
    by_cases ht : t ∈ Icc l r
    · rw [indicator_of_mem ht]
      simp only [G, D, ite_eq_left ht]
    · rw [indicator_of_notMem ht]
      simp only [G, ite_eq_right ht, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [heq, integral_indicator measurableSet_Icc]
  refine ⟨rfl, ?_⟩
  let ρ := τ.restrict (Icc l r)
  have hd : MemLp (F - β) 2 ρ := hF.sub (hβ.restrict _)
  let d := hd.toLp (F - β)
  have hle : ‖A.compLpL 2 ρ d‖ ≤ ‖A‖ * ‖d‖ := A.norm_compLp_le d
  calc
    (∫ t in Icc l r, D t ∂τ) = ‖A.compLpL 2 ρ d‖ ^ 2 :=
      mapped_square A F β hd
    _ ≤ (‖A‖ * ‖d‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle _
    _ = _ := by rw [mul_pow, show ‖d‖ = (eLpNorm (F - β) 2 ρ).toReal from Lp.norm_toLp _ _]

private theorem joint_sequence {Y E X : Type} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure Y} {τ : Measure ℝ} [SFinite μ] [SFinite τ] [IsSeparable μ]
    (A : X →L[ℝ] Lp E 2 μ) (G : ℕ → ℝ → X)
    (hG : ∀ j, MemLp (G j) 2 τ) :
    ∃ Bj : ℕ → ℝ × Y → E,
      (∀ j, StronglyMeasurable (Bj j) ∧ MemLp (Bj j) 2 (τ.prod μ)) ∧
      (∀ j, ∀ᵐ t ∂τ, ∀ᵐ q ∂μ, Bj j (t,q) = A (G j t) q) := by
  have hex (j : ℕ) : ∃ f : ℝ × Y → E,
      (StronglyMeasurable f ∧ MemLp f 2 (τ.prod μ)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ q ∂μ, f (t,q) = A (G j t) q) := by
    obtain ⟨f, hf, hm, hr, _⟩ :=
      the_same_axial_profiles_have_their_measurable_joint_cell_tests
        (A ∘ G j) (A.comp_memLp' (hG j))
    exact ⟨f, ⟨hf, hm⟩, hr⟩
  choose Bj hm hr using hex
  exact ⟨Bj, hm, hr⟩

private theorem joint_pieces {Y E X : Type} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure Y} {τ : Measure ℝ}
    (A : X →L[ℝ] Lp E 2 μ) (β F : ℝ → X)
    (l r : ℝ) (B Bj : ℝ × Y → E)
    (hB : ∀ᵐ t ∂τ, ∀ᵐ q ∂μ, B (t,q) = A (β t) q)
    (hj : ∀ᵐ t ∂τ, ∀ᵐ q ∂μ, Bj (t,q) =
      A (if t ∈ Icc l r then F t else β t) q) :
    ∀ᵐ t ∂τ, ∀ᵐ q ∂μ,
      (t ∈ Icc l r → Bj (t,q) = A (F t) q) ∧
      (t ∉ Icc l r → Bj (t,q) = B (t,q)) := by
  filter_upwards [hB, hj] with t ht ht'
  filter_upwards [ht, ht'] with q hq hq'
  constructor
  · intro h
    rw [hq', ite_eq_left h]
  · intro h
    rw [hq', ite_eq_right h, hq]

private theorem joint_limit {Y E X : Type} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure Y} {τ : Measure ℝ}
    (A : X →L[ℝ] Lp E 2 μ) (β : ℝ → X) (G : ℕ → ℝ → X)
    (B : ℝ × Y → E) (Bj : ℕ → ℝ × Y → E)
    (hβ : MemLp β 2 τ) (hG : ∀ j, MemLp (G j) 2 τ)
    (hlim : Tendsto (fun j => eLpNorm (G j - β) 2 τ) atTop (𝓝 0))
    (heq : ∀ j, (∫ z, ‖Bj j z - B z‖ ^ 2 ∂(τ.prod μ)) =
      ∫ t, ‖A (G j t) - A (β t)‖ ^ 2 ∂τ) :
    Tendsto (fun j => ∫ z, ‖Bj j z - B z‖ ^ 2 ∂(τ.prod μ)) atTop (𝓝 0) := by
  have hD := fun j => (hG j).sub hβ
  have h := mapped_cell_limit A (fun j => G j - β) hD hlim
  apply h.congr'
  exact Eventually.of_forall fun j =>
    (mapped_square A (G j) β (hD j)).symm.trans (heq j).symm

/-- Read all the patched curves jointly, retaining both the old values outside
the cell and the quantitative estimate on their product-measure errors. -/
theorem joint_readings_converge_on_one_axial_cell :
  ∀ {Y E X : Type} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure Y} {τ : Measure ℝ} [SFinite μ] [SFinite τ] [IsSeparable μ]
    (A : X →L[ℝ] Lp E 2 μ) (β : ℝ → X) (F : ℕ → ℝ → X)
    (l r : ℝ) (B : ℝ × Y → E),
    MemLp β 2 τ →
    (∀ j, MemLp (F j) 2 (τ.restrict (Icc l r))) →
    Tendsto (fun j => eLpNorm (F j - β) 2 (τ.restrict (Icc l r))) atTop (𝓝 0) →
    MemLp B 2 (τ.prod μ) →
    (∀ᵐ t ∂τ, ∀ᵐ q ∂μ, B (t,q) = A (β t) q) →
    let G := fun j t => if t ∈ Icc l r then F j t else β t
    ∃ Bj : ℕ → ℝ × Y → E,
      (∀ j, StronglyMeasurable (Bj j) ∧ MemLp (Bj j) 2 (τ.prod μ)) ∧
      (∀ j, ∀ᵐ t ∂τ, ∀ᵐ q ∂μ, Bj j (t,q) = A (G j t) q) ∧
      (∀ j, ∀ᵐ t ∂τ, ∀ᵐ q ∂μ,
        (t ∈ Icc l r → Bj j (t,q) = A (F j t) q) ∧
        (t ∉ Icc l r → Bj j (t,q) = B (t,q))) ∧
      (∀ j, (∫ z, ‖Bj j z - B z‖ ^ 2 ∂(τ.prod μ)) =
        ∫ t, ‖A (G j t) - A (β t)‖ ^ 2 ∂τ) ∧
      (∀ j, (∫ z, ‖Bj j z - B z‖ ^ 2 ∂(τ.prod μ)) =
        (∫ t in Icc l r, ‖A (F j t) - A (β t)‖ ^ 2 ∂τ) ∧
        (∫ z, ‖Bj j z - B z‖ ^ 2 ∂(τ.prod μ)) ≤
          ‖A‖ ^ 2 * (eLpNorm (F j - β) 2 (τ.restrict (Icc l r))).toReal ^ 2) ∧
      Tendsto (fun j => ∫ z, ‖Bj j z - B z‖ ^ 2 ∂(τ.prod μ)) atTop (𝓝 0) := by
  intro Y E X _ _ _ _ _ _ _ μ τ _ _ _ A β F l r B hβ hF hlim hB hr G
  obtain ⟨hG, hGlim⟩ := cell_change β F hβ hF hlim
  obtain ⟨Bj, hm, hj⟩ := joint_sequence A G hG
  have heq (j : ℕ) : (∫ z, ‖Bj j z - B z‖ ^ 2 ∂(τ.prod μ)) =
      ∫ t, ‖A (G j t) - A (β t)‖ ^ 2 ∂τ :=
    joint_square (A ∘ G j) (A ∘ β) (Bj j) B (hm j).2 hB (hj j) hr
  refine ⟨Bj, hm, hj, fun j => joint_pieces A β (F j) l r B (Bj j) hr (hj j),
    heq, ?_, joint_limit A β G B Bj hβ hG hGlim heq⟩
  intro j
  rw [heq j]
  exact cell_energy A (F j) β l r (hF j) hβ

private theorem checkedExpected :
  ∀ {Y E X : Type} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure Y} {τ : Measure ℝ} [SFinite μ] [SFinite τ] [IsSeparable μ]
    (A : X →L[ℝ] Lp E 2 μ) (β : ℝ → X) (F : ℕ → ℝ → X)
    (l r : ℝ) (B : ℝ × Y → E),
    MemLp β 2 τ →
    (∀ j, MemLp (F j) 2 (τ.restrict (Icc l r))) →
    Tendsto (fun j => eLpNorm (F j - β) 2 (τ.restrict (Icc l r))) atTop (𝓝 0) →
    MemLp B 2 (τ.prod μ) →
    (∀ᵐ t ∂τ, ∀ᵐ q ∂μ, B (t,q) = A (β t) q) →
    let G := fun j t => if t ∈ Icc l r then F j t else β t
    ∃ Bj : ℕ → ℝ × Y → E,
      (∀ j, StronglyMeasurable (Bj j) ∧ MemLp (Bj j) 2 (τ.prod μ)) ∧
      (∀ j, ∀ᵐ t ∂τ, ∀ᵐ q ∂μ, Bj j (t,q) = A (G j t) q) ∧
      (∀ j, ∀ᵐ t ∂τ, ∀ᵐ q ∂μ,
        (t ∈ Icc l r → Bj j (t,q) = A (F j t) q) ∧
        (t ∉ Icc l r → Bj j (t,q) = B (t,q))) ∧
      (∀ j, (∫ z, ‖Bj j z - B z‖ ^ 2 ∂(τ.prod μ)) =
        ∫ t, ‖A (G j t) - A (β t)‖ ^ 2 ∂τ) ∧
      (∀ j, (∫ z, ‖Bj j z - B z‖ ^ 2 ∂(τ.prod μ)) =
        (∫ t in Icc l r, ‖A (F j t) - A (β t)‖ ^ 2 ∂τ) ∧
        (∫ z, ‖Bj j z - B z‖ ^ 2 ∂(τ.prod μ)) ≤
          ‖A‖ ^ 2 * (eLpNorm (F j - β) 2 (τ.restrict (Icc l r))).toReal ^ 2) ∧
      Tendsto (fun j => ∫ z, ‖Bj j z - B z‖ ^ 2 ∂(τ.prod μ)) atTop (𝓝 0) := joint_readings_converge_on_one_axial_cell

end KnotHolonomy.ProofExecution20261113.OriginalJointReadingsConvergeOnOneAxialCell
