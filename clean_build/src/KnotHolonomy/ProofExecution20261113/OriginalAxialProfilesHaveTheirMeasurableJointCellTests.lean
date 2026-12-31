import KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal Topology InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells

namespace KnotHolonomy.ProofExecution20261113.OriginalAxialProfilesHaveTheirMeasurableJointCellTests

open private cell_finite axialRestricted_timeCell_le from
  KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells

private theorem dense_sections {B E : Type} [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    {η : Measure B} [IsSeparable η] (u : ℝ → Lp E 2 η) (hu : StronglyMeasurable u) :
    ∃ F : ℝ × B → E, StronglyMeasurable F ∧ ∀ t, ∀ᵐ w ∂η, F (t,w) = u t w := by
  classical
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let x := TopologicalSpace.denseSeq (Lp E 2 η)
  let ε := fun n : ℕ => (1/2 : ℝ)^n
  have hd : DenseRange x := TopologicalSpace.denseRange_denseSeq (Lp E 2 η)
  have hx (n : ℕ) (t : ℝ) : ∃ i, dist (u t) (x i) < ε n :=
    hd.exists_dist_lt (u t) (by dsimp [ε]; positivity)
  let k := fun n t => Nat.find (hx n t)
  have hk (n : ℕ) : Measurable (k n) := by
    apply measurable_find (hx n)
    intro i
    exact measurableSet_lt (hu.dist stronglyMeasurable_const).measurable measurable_const
  let X := fun (n : ℕ) (p : ℝ × B) => x (k n p.1) p.2
  have hX (n : ℕ) : StronglyMeasurable (X n) := by
    have h : Measurable (fun p : ℕ × B => x p.1 p.2) :=
      measurable_from_prod_countable_right fun i => (Lp.stronglyMeasurable (x i)).measurable
    exact (h.comp (((hk n).comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  refine ⟨fun p => limUnder atTop (fun n => X n p), StronglyMeasurable.limUnder hX, ?_⟩
  intro t
  let f := fun (n : ℕ) => ⇑(x (k n t)) - ⇑(u t)
  have hsum : Summable ε :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsmall : ∑' n, eLpNorm (f n) 2 η ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) hsum.tsum_ofReal_lt_top
    intro n
    change eLpNorm (⇑(x (k n t)) - ⇑(u t)) 2 η ≤ ENNReal.ofReal (ε n)
    rw [← Lp.edist_def, edist_dist, dist_comm]
    exact ENNReal.ofReal_le_ofReal (Nat.find_spec (hx n t)).le
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hsmall] with w hw
  have ht : Tendsto (fun n => X n (t,w)) atTop (𝓝 (u t w)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_eq_norm]
    exact hw.tendsto_atTop_zero
  exact ht.limUnder_eq

private theorem section_memLp {B E : Type} [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {η : Measure B} {τ : Measure ℝ} [SFinite η] [SFinite τ]
    (U : ℝ → Lp E 2 η) (hU : MemLp U 2 τ) (F : ℝ × B → E)
    (hF : StronglyMeasurable F) (hr : ∀ᵐ t ∂τ, ∀ᵐ w ∂η, F (t,w) = U t w) :
    MemLp F 2 (τ.prod η) := by
  rw [memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable]
  apply (integrable_prod_iff (hF.norm.pow 2).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hr] with t ht
    have hu := (memLp_two_iff_integrable_sq_norm (Lp.stronglyMeasurable (U t)).aestronglyMeasurable).mp
      (Lp.memLp (U t))
    apply hu.congr
    filter_upwards [ht] with w hw
    simp only [Pi.pow_apply, hw]
  · apply ((memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU).congr
    filter_upwards [hr] with t ht
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht] with w hw
    simp only [Pi.pow_apply, hw, real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖U t w‖)]

private theorem same_product_test {B E : Type} [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    {η : Measure B} {τ : Measure ℝ} [SFinite η] [SFinite τ] [IsSeparable η]
    (U : ℝ → Lp E 2 η)
    (F : ℝ × B → E) (hF : MemLp F 2 (τ.prod η))
    (hr : ∀ᵐ t ∂τ, ∀ᵐ w ∂η, F (t,w) = U t w) :
    ∀ (ρ : Measure ℝ) [SFinite ρ], ρ ≤ τ → ∀ (π : E →L[ℝ] ℝ) (φ : ℝ × B → ℝ),
        MemLp φ 2 (ρ.prod η) →
        Integrable (fun z => π (F z) * φ z) (ρ.prod η) ∧
        (∫ z, π (F z) * φ z ∂(ρ.prod η)) =
          ∫ t, (∫ w, π (U t w) * φ (t,w) ∂η) ∂ρ := by
  intro ρ _ hρ π φ hφ
  have hm : MemLp (fun z => π (F z)) 2 (ρ.prod η) :=
    (π.comp_memLp' hF).mono_measure (Measure.prod_mono hρ le_rfl)
  have hi : Integrable (fun z => π (F z) * φ z) (ρ.prod η) := hm.integrable_mul hφ
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [ae_mono hρ hr] with t ht
  apply integral_congr_ae
  filter_upwards [ht] with w hw
  rw [hw]

theorem the_same_axial_profiles_have_their_measurable_joint_cell_tests :
  ∀ {B E : Type} [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    {η : Measure B} {τ : Measure ℝ} [SFinite η] [SFinite τ] [IsSeparable η]
    (U : ℝ → Lp E 2 η), MemLp U 2 τ →
    ∃ F : ℝ × B → E, StronglyMeasurable F ∧ MemLp F 2 (τ.prod η) ∧
      (∀ᵐ t ∂τ, ∀ᵐ w ∂η, F (t,w) = U t w) ∧
      (∀ (ρ : Measure ℝ) [SFinite ρ], ρ ≤ τ → ∀ (π : E →L[ℝ] ℝ) (φ : ℝ × B → ℝ),
        MemLp φ 2 (ρ.prod η) →
        Integrable (fun z => π (F z) * φ z) (ρ.prod η) ∧
        (∫ z, π (F z) * φ z ∂(ρ.prod η)) =
          ∫ t, (∫ w, π (U t w) * φ (t,w) ∂η) ∂ρ) ∧
      (Axial ≤ τ → ∀ (l r : ℝ), 1 < l →
        ∀ (π : E →L[ℝ] ℝ) (φ : ℝ × B → ℝ),
          MemLp φ 2 ((timeCell l r).prod η) →
          Integrable (fun z => π (F z) * φ z) ((timeCell l r).prod η) ∧
          (∫ z, π (F z) * φ z ∂((timeCell l r).prod η)) =
            ∫ t, (∫ w, π (U t w) * φ (t,w) ∂η) ∂(timeCell l r)) := by
  intro B E _ _ _ _ _ η τ _ _ _ U hU
  let u := hU.toLp U
  obtain ⟨F,hF,hsect⟩ := dense_sections u (Lp.stronglyMeasurable u)
  have hr : ∀ᵐ t ∂τ, ∀ᵐ w ∂η, F (t,w) = U t w := by
    filter_upwards [hU.coeFn_toLp] with t ht
    change u t = U t at ht
    rw [← ht]
    exact hsect t
  have hmem := section_memLp U hU F hF hr
  have htest := same_product_test U F hmem hr
  refine ⟨F,hF,hmem,hr,htest,?_⟩
  intro hτ l r hl
  let : IsFiniteMeasure (timeCell l r) := cell_finite l r
  exact htest (timeCell l r) ((axialRestricted_timeCell_le hl).trans hτ)

private theorem checkedExpected :
  ∀ {B E : Type} [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    {η : Measure B} {τ : Measure ℝ} [SFinite η] [SFinite τ] [IsSeparable η]
    (U : ℝ → Lp E 2 η), MemLp U 2 τ →
    ∃ F : ℝ × B → E, StronglyMeasurable F ∧ MemLp F 2 (τ.prod η) ∧
      (∀ᵐ t ∂τ, ∀ᵐ w ∂η, F (t,w) = U t w) ∧
      (∀ (ρ : Measure ℝ) [SFinite ρ], ρ ≤ τ → ∀ (π : E →L[ℝ] ℝ) (φ : ℝ × B → ℝ),
        MemLp φ 2 (ρ.prod η) →
        Integrable (fun z => π (F z) * φ z) (ρ.prod η) ∧
        (∫ z, π (F z) * φ z ∂(ρ.prod η)) =
          ∫ t, (∫ w, π (U t w) * φ (t,w) ∂η) ∂ρ) ∧
      (Axial ≤ τ → ∀ (l r : ℝ), 1 < l →
        ∀ (π : E →L[ℝ] ℝ) (φ : ℝ × B → ℝ),
          MemLp φ 2 ((timeCell l r).prod η) →
          Integrable (fun z => π (F z) * φ z) ((timeCell l r).prod η) ∧
          (∫ z, π (F z) * φ z ∂((timeCell l r).prod η)) =
            ∫ t, (∫ w, π (U t w) * φ (t,w) ∂η) ∂(timeCell l r)) := the_same_axial_profiles_have_their_measurable_joint_cell_tests

end KnotHolonomy.ProofExecution20261113.OriginalAxialProfilesHaveTheirMeasurableJointCellTests
