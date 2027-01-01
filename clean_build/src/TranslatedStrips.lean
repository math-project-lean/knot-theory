import EndStrips

/-! Summable control from local estimates on the compact starting strip. -/
noncomputable section

namespace Knot036.EndStrips

open Set MeasureTheory
open scoped BigOperators
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

def shift (δ : ℝ) (b : Bool) (n : ℕ) : ℝ :=
  ((n : ℝ) + phase b) / δ

def translate (c : ℝ) (z : Model 2) : Model 2 :=
  WithLp.toLp 2 ![z 0, z 1 + c]

@[simp] theorem translate_apply_zero (c : ℝ) (z : Model 2) :
    translate c z 0 = z 0 :=
  rfl

@[simp] theorem translate_apply_one (c : ℝ) (z : Model 2) :
    translate c z 1 = z 1 + c :=
  rfl

@[simp] theorem translate_zero (z : Model 2) : translate 0 z = z := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp

theorem translate_translate (c e : ℝ) (z : Model 2) :
    translate c (translate e z) = translate (e + c) z := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [add_assoc]

theorem shift_nonneg (δ : ℝ) (hd : 0 < δ) (b : Bool) (n : ℕ) :
    0 ≤ shift δ b n := by
  have hPhase : 0 ≤ phase b := by cases b <;> norm_num [phase]
  exact div_nonneg (add_nonneg (Nat.cast_nonneg n) hPhase) hd.le

theorem mul_shift (δ : ℝ) (hd : 0 < δ) (b : Bool) (n : ℕ) :
    δ * shift δ b n = (n : ℝ) + phase b :=
  mul_div_cancel₀ _ hd.ne'

theorem one_lt_of_mem_base_strip (δ L : ℝ) (hd : 0 < δ) (hL : δ + 3 / 8 < L)
    {z : Model 2} (hz : z ∈ strip δ L false 0) : 1 < z 1 := by
  have hLower := (abs_le.mp hz.2).1
  simp only [Nat.cast_zero, add_zero, phase, Bool.false_eq_true, ite_false] at hLower
  by_contra! h
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr h)]

theorem translate_mem_strip_iff (δ L : ℝ) (hd : 0 < δ) (b : Bool) (n : ℕ)
    (y : Model 2) : translate (shift δ b n) y ∈ strip δ L b n ↔ y ∈ strip δ L false 0 := by
  simp only [strip, mem_ofPred_eq, translate_apply_zero, translate_apply_one, mul_add, mul_shift δ hd]
  have hShift : δ * y 1 + ((n : ℝ) + phase b) - (L + (n : ℝ) + phase b) =
      δ * y 1 - L := by ring
  rw [hShift]
  simp [phase]

theorem mem_strip_iff_exists_translate (δ L : ℝ) (hd : 0 < δ) (b : Bool) (n : ℕ) (z : Model 2) :
    z ∈ strip δ L b n ↔
      ∃ y ∈ strip δ L false 0, translate (shift δ b n) y = z := by
  constructor
  · intro hz
    let y := translate (-shift δ b n) z
    have hyz : translate (shift δ b n) y = z := by
      simp [y, translate_translate]
    refine ⟨y, (translate_mem_strip_iff δ L hd b n y).mp ?_, hyz⟩
    rwa [hyz]
  · rintro ⟨y, hy, rfl⟩
    exact (translate_mem_strip_iff δ L hd b n y).mpr hy

/-- A finite open subcover gives one summable bound for each staggered family. -/
theorem summable_bounds_of_local (δ L : ℝ) (hd : 0 < δ) (f : Model 2 → ℝ)
    (hloc : ∀ b, ∀ z ∈ strip δ L false 0,
      ∃ U : Set (Model 2), IsOpen U ∧ z ∈ U ∧
        ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ Summable a ∧
          ∀ y ∈ strip δ L false 0, y ∈ U →
            ∀ n, |f (translate (shift δ b n) y)| ≤ a n) :
    ∃ a : Bool → ℕ → ℝ, (∀ b n, 0 ≤ a b n) ∧ (∀ b, Summable (a b)) ∧
      ∀ b n, ∀ z ∈ strip δ L b n, |f z| ≤ a b n := by
  classical
  have hFamily (b : Bool) : ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ Summable a ∧
      ∀ n, ∀ z ∈ strip δ L b n, |f z| ≤ a n := by
    let B := strip δ L false 0
    have hChoices : ∀ z : B, ∃ (U : Set (Model 2)) (a : ℕ → ℝ),
        IsOpen U ∧ (z : Model 2) ∈ U ∧ (∀ n, 0 ≤ a n) ∧ Summable a ∧
          ∀ y ∈ B, y ∈ U → ∀ n, |f (translate (shift δ b n) y)| ≤ a n := by
      intro z
      obtain ⟨U, hU, hz, a, ha, hSum, hBound⟩ := hloc b z.val z.property
      exact ⟨U, a, hU, hz, ha, hSum, hBound⟩
    choose U a hOpen hMem hNonneg hSum hLocal using hChoices
    have hCover : B ⊆ ⋃ z : B, U z := fun z hz =>
      mem_iUnion.mpr ⟨⟨z, hz⟩, hMem ⟨z, hz⟩⟩
    obtain ⟨J, hJ⟩ := (compact δ L hd false 0).elim_finite_subcover U hOpen hCover
    refine ⟨fun n => ∑ j ∈ J, a j n, ?_, ?_, ?_⟩
    · intro n
      exact Finset.sum_nonneg fun j _ => hNonneg j n
    · exact summable_sum (fun j _ => hSum j)
    · intro n z hz
      obtain ⟨y, hy, rfl⟩ := (mem_strip_iff_exists_translate δ L hd b n z).mp hz
      obtain ⟨j, hj, hyU⟩ := mem_iUnion₂.mp (hJ hy)
      exact (hLocal j y hy hyU n).trans (Finset.single_le_sum (fun i _ => hNonneg i n) hj)
  choose a hNonneg hSum hBound using hFamily
  exact ⟨a, hNonneg, hSum, hBound⟩

/-- The existing end integral estimate with local summable bounds on the base strip. -/
theorem integrable_of_local_translated_strips (δ L : ℝ) (hd : 0 < δ) (hL : 1 / 4 < L)
    (f : Model 2 → ℝ) (hc : ContinuousOn f {z : Model 2 | 0 < z 1})
    (h0 : IntegrableOn f (endParameterRegion ∩ {z | z 1 ≤ L / δ}) volume)
    (hloc : ∀ b, ∀ z ∈ strip δ L false 0,
      ∃ U : Set (Model 2), IsOpen U ∧ z ∈ U ∧
        ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ Summable a ∧
          ∀ y ∈ strip δ L false 0, y ∈ U →
            ∀ n, |f (translate (shift δ b n) y)| ≤ a n) :
    IntegrableOn f endParameterRegion volume := by
  obtain ⟨a, _, hSum, hBound⟩ := summable_bounds_of_local δ L hd f hloc
  exact integrable_of_strips δ L hd hL f hc h0 a hSum hBound

#print axioms one_lt_of_mem_base_strip
#print axioms mem_strip_iff_exists_translate
#print axioms summable_bounds_of_local
#print axioms integrable_of_local_translated_strips

end Knot036.EndStrips
end
