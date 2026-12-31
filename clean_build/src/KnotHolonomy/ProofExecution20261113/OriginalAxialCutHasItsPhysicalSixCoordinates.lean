import KnotHolonomy.ProofExecution20261113.OriginalAxialProfilesHaveTheirMeasurableJointCellTests
import KnotHolonomy.FullContracts20261013.ASDGeometry
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal Topology ContDiff InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells
  (Axial)
open KnotHolonomy.ProofExecution20261113.OriginalAxialProfilesHaveTheirMeasurableJointCellTests
  (the_same_axial_profiles_have_their_measurable_joint_cell_tests)

namespace KnotHolonomy.ProofExecution20261113.OriginalAxialCutHasItsPhysicalSixCoordinates

private abbrev Three := EuclideanSpace ℝ (Fin 3)
private abbrev Six := EuclideanSpace ℝ (Fin 6)

/-- The order is 01, 02, 03, 23, 31, 12. In particular the second
spatial slot is 31, so the complementary permutation has no minus signs. -/
private def pack (u v : Three) : Six :=
  WithLp.toLp 2 ![u 0, u 1, u 2, v 0, v 1, v 2]

private def swapPairs : Six ≃ₗᵢ[ℝ] Six :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Function.Involutive.toPerm ASDGeometry.complementaryPair
      (by intro i; fin_cases i <;> rfl))

private theorem swap_pack (u v : Three) : swapPairs (pack u v) = pack v u := by
  ext i
  fin_cases i <;> rfl

private theorem pack_zero : pack 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

private theorem pack_inner (u v x y : Three) :
    inner ℝ (pack u v) (pack x y) = inner ℝ u x + inner ℝ v y := by
  simp only [PiLp.inner_apply, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, add_assoc]
  rfl

private theorem pack_cross (u v : Three) :
    inner ℝ (pack u v) (swapPairs (pack u v)) = 2 * inner ℝ u v := by
  rw [swap_pack, pack_inner, real_inner_comm v u, two_mul]

private theorem pack_norm_sq (u v : Three) :
    ‖pack u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, pack_inner, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

private theorem pack_continuous : Continuous (fun z : Three × Three => pack z.1 z.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 6 => ℝ)).comp
    (f := fun z : Three × Three => ![z.1 0, z.1 1, z.1 2, z.2 0, z.2 1, z.2 2])
  apply continuous_pi
  have l (i : Fin 3) : Continuous (fun z : Three × Three => z.1 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_fst
  have r (i : Fin 3) : Continuous (fun z : Three × Three => z.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_snd
  intro i
  fin_cases i
  · exact l 0
  · exact l 1
  · exact l 2
  · exact r 0
  · exact r 1
  · exact r 2

private theorem pack_memLp {P : Type} [MeasurableSpace P] {ν : Measure P}
    {a b : P → Three} (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    MemLp (fun p => pack (a p) (b p)) 2 ν := by
  have hm := pack_continuous.comp_aestronglyMeasurable
    (ha.aestronglyMeasurable.prodMk hb.aestronglyMeasurable)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  exact (ha.norm.integrable_sq.add hb.norm.integrable_sq).congr
    (Eventually.of_forall fun p => (pack_norm_sq (a p) (b p)).symm)

private theorem cross_integrable {P : Type} [MeasurableSpace P] {ν : Measure P}
    {η : P → Six} (hη : MemLp η 2 ν) :
    Integrable (fun p => inner ℝ (η p) (swapPairs (η p))) ν := by
  have hJ : MemLp (fun p => swapPairs (η p)) 2 ν :=
    swapPairs.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hη
  apply (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hη.toLp η) (hJ.toLp _)).congr
  filter_upwards [hη.coeFn_toLp, hJ.coeFn_toLp] with p hp hp'
  exact congrArg₂ (inner ℝ) hp hp'

private theorem bounded_multiplier {B : Type} [MeasurableSpace B]
    {ν : Measure (ℝ × B)} {a : ℝ × B → Three}
    (ha : MemLp a 2 ν) {c : ℝ → ℝ} (hc : Continuous c)
    {D : ℝ} (hD : ∀ t, ‖c t‖ ≤ D) :
    MemLp (fun z => c z.1 • a z) 2 ν := by
  have hm : AEStronglyMeasurable (fun z : ℝ × B => c z.1) ν :=
    (hc.measurable.comp measurable_fst).aestronglyMeasurable
  apply (ha.norm.const_smul D).mono' (hm.smul ha.aestronglyMeasurable)
  apply Eventually.of_forall
  intro z
  change ‖c z.1 • a z‖ ≤ D * ‖a z‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hD z.1) (norm_nonneg _)

private theorem derivative_bound (σ lo hi : ℝ) {χ' : ℝ → ℝ}
    (hd : Continuous χ') (hl : ∀ t ≤ lo, χ' t = 0) (hr : ∀ t ≥ hi, χ' t = 0) :
    ∃ D : ℝ, ∀ t, ‖σ * χ' t‖ ≤ D := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := lo) (b := hi)).exists_bound_of_continuousOn
    (continuous_const.mul hd : Continuous (fun t => σ * χ' t)).continuousOn
  refine ⟨max C 0, fun t => ?_⟩
  by_cases h : t ∈ Icc lo hi
  · exact (hC t h).trans (le_max_left _ _)
  have ht : χ' t = 0 := by
    by_cases h₁ : t ≤ lo
    · exact hl t h₁
    exact hr t (le_of_not_ge fun h₂ => h ⟨le_of_not_ge h₁, h₂⟩)
  rw [ht, mul_zero, norm_zero]
  exact le_max_right _ _

private theorem cut_memLp {B : Type} [MeasurableSpace B] {μ : Measure B}
    {A B₀ : ℝ × B → Three} (hA : MemLp A 2 (Axial.prod μ))
    (hB : MemLp B₀ 2 (Axial.prod μ))
    (σ lo hi : ℝ) {χ χ' : ℝ → ℝ} (hχ : Continuous χ) (hd : Continuous χ')
    (hrange : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hl : ∀ t ≤ lo, χ t = 0 ∧ χ' t = 0)
    (hr : ∀ t ≥ hi, χ t = 1 ∧ χ' t = 0) :
    let c := fun t => 1 - χ t
    MemLp (fun z : ℝ × B =>
      pack (c z.1 • A z - (σ * χ' z.1) • B₀ z) (c z.1 • A z)) 2 (Axial.prod μ) := by
  intro c
  have hc : ∀ t, ‖c t‖ ≤ 1 := by
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ c t from sub_nonneg.mpr (hrange t).2)]
    exact sub_le_self _ (hrange t).1
  obtain ⟨D, hD⟩ := derivative_bound σ lo hi hd
    (fun t ht => (hl t ht).2) (fun t ht => (hr t ht).2)
  have h₁ := bounded_multiplier hA (continuous_const.sub hχ) hc
  have h₂ := bounded_multiplier hB (continuous_const.mul hd) hD
  exact pack_memLp (h₁.sub h₂) h₁

/-- The same pair of representatives works for every time restriction.
The negligible sets used to evaluate scalar multiples can depend on the time. -/
private theorem slice_cross {B : Type} [MeasurableSpace B] {μ : Measure B}
    (u w : Lp Three 2 μ) (a b : B → Three)
    (heq : ∀ᵐ p ∂μ, a p = u p ∧ b p = w p) (c d : ℝ) :
    let f := fun p => pack (c • a p - d • b p) (c • a p)
    (∫ p, inner ℝ (f p) (swapPairs (f p)) ∂μ) =
      2 * inner ℝ (c • u - d • w) (c • u) := by
  intro f
  rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [heq, Lp.coeFn_smul c u, Lp.coeFn_smul d w,
    Lp.coeFn_sub (c • u) (d • w)] with p hp hc hd hsub
  change (c • u) p = c • u p at hc
  change (d • w) p = d • w p at hd
  change (c • u - d • w) p = (c • u) p - (d • w) p at hsub
  dsimp only [f]
  rw [pack_cross, hsub, hc, hd, hp.1, hp.2]

private theorem slice_norm {B : Type} [MeasurableSpace B] {μ : Measure B}
    (u : Lp Three 2 μ) (a : B → Three)
    (heq : ∀ᵐ p ∂μ, a p = u p) :
    (∫ p, ‖pack (a p) (a p)‖ ^ 2 ∂μ) = 2 * ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq u, MeasureTheory.L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [heq] with p hp
  rw [pack_norm_sq, hp, real_inner_self_eq_norm_sq, two_mul]

private theorem cross_fubini {B : Type} [MeasurableSpace B] {μ : Measure B}
    [SFinite μ] (U W : ℝ → Lp Three 2 μ) (A B₀ : ℝ × B → Three)
    (hUW : ∀ᵐ t ∂Axial, ∀ᵐ p ∂μ, A (t,p) = U t p ∧ B₀ (t,p) = W t p)
    (c d : ℝ → ℝ) :
    let η := fun z : ℝ × B => pack (c z.1 • A z - d z.1 • B₀ z) (c z.1 • A z)
    let Q := fun z => inner ℝ (η z) (swapPairs (η z))
    Integrable Q (Axial.prod μ) → ∀ (ρ : Measure ℝ) [SFinite ρ], ρ ≤ Axial →
    (∫ z, Q z ∂(ρ.prod μ)) =
      ∫ t, 2 * inner ℝ (c t • U t - d t • W t) (c t • U t) ∂ρ := by
  intro η Q hQ ρ _ hρ
  have hi : Integrable Q (ρ.prod μ) :=
    hQ.mono_measure (Measure.prod_mono hρ le_rfl)
  rw [integral_prod Q hi]
  apply integral_congr_ae
  filter_upwards [ae_mono hρ hUW] with t ht
  exact slice_cross (U t) (W t) (fun p => A (t,p)) (fun p => B₀ (t,p)) ht (c t) (d t)

private theorem norm_fubini {B : Type} [MeasurableSpace B] {μ : Measure B}
    [SFinite μ] (U : ℝ → Lp Three 2 μ) (A : ℝ × B → Three)
    (hU : ∀ᵐ t ∂Axial, ∀ᵐ p ∂μ, A (t,p) = U t p)
    (hi : Integrable (fun z => ‖pack (A z) (A z)‖ ^ 2) (Axial.prod μ)) :
    (∫ z, ‖pack (A z) (A z)‖ ^ 2 ∂(Axial.prod μ)) =
      ∫ t, 2 * ‖U t‖ ^ 2 ∂Axial := by
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hU] with t ht
  exact slice_norm (U t) (fun p => A (t,p)) ht

/-- Use the same measurable physical rows for both halves of the cut
and the entire uncut field. -/
theorem axial_cut_has_its_physical_six_coordinates :
  ∀ {B : Type} [MeasurableSpace B] {μ : Measure B} [SFinite μ] [IsSeparable μ],
    let V := EuclideanSpace ℝ (Fin 3)
    let H := Lp V 2 μ
    ∀ (U W : ℝ → H), MemLp U 2 Axial → MemLp W 2 Axial →
    ∀ (σ lo hi : ℝ), 1 < lo → lo < hi → ∀ χ χ' : ℝ → ℝ,
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ lo, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ hi, χ t = 1 ∧ χ' t = 0) →
    ∃ A B₀ : ℝ × B → V,
      StronglyMeasurable A ∧ MemLp A 2 (Axial.prod μ) ∧
      StronglyMeasurable B₀ ∧ MemLp B₀ 2 (Axial.prod μ) ∧
      (∀ᵐ t ∂Axial, ∀ᵐ p ∂μ, A (t,p) = U t p ∧ B₀ (t,p) = W t p) ∧
      let V₂ := EuclideanSpace ℝ (Fin 6)
      let six : V → V → V₂ := fun u v =>
        WithLp.toLp 2 ![u 0, u 1, u 2, v 0, v 1, v 2]
      let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair
        (by intro i; fin_cases i <;> rfl)
      let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm
      let c := fun t => 1 - χ t
      let old := fun z => six (A z) (A z)
      let η := fun z : ℝ × B =>
        six (c z.1 • A z - (σ * χ' z.1) • B₀ z) (c z.1 • A z)
      let Q := fun z => inner ℝ (η z) (J (η z))
      MemLp old 2 (Axial.prod μ) ∧ MemLp η 2 (Axial.prod μ) ∧
      (∀ z, z.1 ≤ lo → η z = old z) ∧ (∀ z, hi ≤ z.1 → η z = 0) ∧
      Integrable Q (Axial.prod μ) ∧ Integrable (fun z => ‖old z‖ ^ 2) (Axial.prod μ) ∧
      let fresh := fun t => 2 * inner ℝ
        (c t • U t - (σ * χ' t) • W t) (c t • U t)
      (∫ z, Q z ∂(Axial.prod μ)) = (∫ t, fresh t ∂Axial) ∧
      (∫ z, ‖old z‖ ^ 2 ∂(Axial.prod μ)) = (∫ t, 2 * ‖U t‖ ^ 2 ∂Axial) ∧
      (∀ T : ℝ, (∫ z, Q z ∂((Axial.restrict (Ioc 1 T)).prod μ)) =
        ∫ t in Ioc 1 T, fresh t ∂Axial) := by
  intro B _ μ _ _ V H U W hU hW σ lo hi _ _ χ χ' hχ _ hd hrange hl hr
  obtain ⟨A, hAm, hA, hAU, _⟩ :=
    the_same_axial_profiles_have_their_measurable_joint_cell_tests U hU
  obtain ⟨B₀, hBm, hB, hBW, _⟩ :=
    the_same_axial_profiles_have_their_measurable_joint_cell_tests W hW
  have hUW : ∀ᵐ t ∂Axial, ∀ᵐ p ∂μ, A (t,p) = U t p ∧ B₀ (t,p) = W t p := by
    filter_upwards [hAU, hBW] with t ht ht'
    exact ht.and ht'
  refine ⟨A, B₀, hAm, hA, hBm, hB, hUW, ?_⟩
  intro V₂ six perm J c old η Q
  have ho : MemLp old 2 (Axial.prod μ) := pack_memLp hA hA
  have hη : MemLp η 2 (Axial.prod μ) :=
    cut_memLp hA hB σ lo hi hχ.continuous hd hrange hl hr
  have hlo (z : ℝ × B) (hz : z.1 ≤ lo) : η z = old z := by
    obtain ⟨h₁, h₂⟩ := hl z.1 hz
    dsimp only [η, c, old]
    rw [h₁, h₂, sub_zero, one_smul, mul_zero, zero_smul, sub_zero]
  have hhi (z : ℝ × B) (hz : hi ≤ z.1) : η z = 0 := by
    obtain ⟨h₁, h₂⟩ := hr z.1 hz
    dsimp only [η, c]
    rw [h₁, h₂, sub_self, zero_smul, mul_zero, zero_smul, sub_zero]
    exact pack_zero
  have hQ : Integrable Q (Axial.prod μ) := cross_integrable hη
  have hnorm : Integrable (fun z => ‖old z‖ ^ 2) (Axial.prod μ) :=
    ho.norm.integrable_sq
  refine ⟨ho, hη, hlo, hhi, hQ, hnorm, ?_⟩
  intro fresh
  have hall := cross_fubini U W A B₀ hUW c (fun t => σ * χ' t) hQ
  exact ⟨hall Axial le_rfl, norm_fubini U A hAU hnorm,
    fun T => hall (Axial.restrict (Ioc 1 T)) Measure.restrict_le_self⟩

private theorem checkedExpected :
  ∀ {B : Type} [MeasurableSpace B] {μ : Measure B} [SFinite μ] [IsSeparable μ],
    let V := EuclideanSpace ℝ (Fin 3)
    let H := Lp V 2 μ
    ∀ (U W : ℝ → H), MemLp U 2 Axial → MemLp W 2 Axial →
    ∀ (σ lo hi : ℝ), 1 < lo → lo < hi → ∀ χ χ' : ℝ → ℝ,
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ lo, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ hi, χ t = 1 ∧ χ' t = 0) →
    ∃ A B₀ : ℝ × B → V,
      StronglyMeasurable A ∧ MemLp A 2 (Axial.prod μ) ∧
      StronglyMeasurable B₀ ∧ MemLp B₀ 2 (Axial.prod μ) ∧
      (∀ᵐ t ∂Axial, ∀ᵐ p ∂μ, A (t,p) = U t p ∧ B₀ (t,p) = W t p) ∧
      let V₂ := EuclideanSpace ℝ (Fin 6)
      let six : V → V → V₂ := fun u v =>
        WithLp.toLp 2 ![u 0, u 1, u 2, v 0, v 1, v 2]
      let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair
        (by intro i; fin_cases i <;> rfl)
      let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm
      let c := fun t => 1 - χ t
      let old := fun z => six (A z) (A z)
      let η := fun z : ℝ × B =>
        six (c z.1 • A z - (σ * χ' z.1) • B₀ z) (c z.1 • A z)
      let Q := fun z => inner ℝ (η z) (J (η z))
      MemLp old 2 (Axial.prod μ) ∧ MemLp η 2 (Axial.prod μ) ∧
      (∀ z, z.1 ≤ lo → η z = old z) ∧ (∀ z, hi ≤ z.1 → η z = 0) ∧
      Integrable Q (Axial.prod μ) ∧ Integrable (fun z => ‖old z‖ ^ 2) (Axial.prod μ) ∧
      let fresh := fun t => 2 * inner ℝ
        (c t • U t - (σ * χ' t) • W t) (c t • U t)
      (∫ z, Q z ∂(Axial.prod μ)) = (∫ t, fresh t ∂Axial) ∧
      (∫ z, ‖old z‖ ^ 2 ∂(Axial.prod μ)) = (∫ t, 2 * ‖U t‖ ^ 2 ∂Axial) ∧
      (∀ T : ℝ, (∫ z, Q z ∂((Axial.restrict (Ioc 1 T)).prod μ)) =
        ∫ t in Ioc 1 T, fresh t ∂Axial) := axial_cut_has_its_physical_six_coordinates

end KnotHolonomy.ProofExecution20261113.OriginalAxialCutHasItsPhysicalSixCoordinates
