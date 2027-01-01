import BandCutoff
import BandBlocks
import BandMul
import BandSums
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Sum the local L² norms using a coarse mesh fixed by the spectral gap.
The width is chosen once. The derivative cost is charged to three neighboring
intervals, then the conclusion is read back on the original mesh. -/
noncomputable section
open Set Function MeasureTheory
open scoped ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
namespace Knot036.Bands

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]

def Gap (μ : Measure α) (τ : α → ℝ) (W Q : α → E) (γ : ℝ) : Prop :=
  ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioi (1:ℝ) →
    γ * lpNorm (fun x => χ (τ x) • W x) 2 μ ≤
      lpNorm (fun x => χ (τ x) • Q x) 2 μ + lpNorm (fun x => deriv χ (τ x) • W x) 2 μ

theorem summable_of_gap (μ : Measure α) (τ : α → ℝ) (hτ : Measurable τ)
    (a l : ℝ) (ha : 1 < a) (hl : 0 < l)
    (W Q : α → E) (hW : MemLp W 2 μ) (hQ : MemLp Q 2 μ)
    (γ : ℝ) (hg : 0 < γ) (hgap : Gap μ τ W Q γ)
    (hs : Summable (fun n : ℕ => lpNorm Q 2 (μ.restrict (tile τ a l n)))) :
    Summable (fun n : ℕ => lpNorm W 2 (μ.restrict (tile τ a l n))) := by
  obtain ⟨K,hK,hχ⟩ := exists_scaled_cutoff
  obtain ⟨m,hm⟩ := exists_nat_gt (6*K/(γ*l))
  have hm0 : 0 < m := by exact_mod_cast (show (0:ℝ) < m from lt_trans (by positivity) hm)
  let L : ℝ := m*l
  have hL : 0 < L := by unfold L; positivity
  have hsmall : K/L ≤ γ/6 := by
    apply (div_le_iff₀ hL).mpr
    have hu := (div_lt_iff₀ (mul_pos hg hl)).mp hm
    unfold L
    nlinarith only [hu]
  let X := fun i => lpNorm W 2 (μ.restrict (tile τ a L i))
  let Y := fun i => lpNorm Q 2 (μ.restrict (tile τ a L i))
  have hx (i : ℕ) : 0 ≤ X i := lpNorm_nonneg
  have hb : ∃ B, ∀ i, X i ≤ B := by
    refine ⟨lpNorm W 2 μ, ?_⟩
    intro i
    exact ENNReal.toReal_mono hW.ne (eLpNorm_mono_measure W (Measure.restrict_le_self (μ := μ) (s := tile τ a L i)))
  have hy : Summable Y :=
    Summable.of_nonneg_of_le (fun _ => lpNorm_nonneg)
      (fun i => block_le τ hτ a l hl m i hm0 μ Q hQ)
      (summable_group (fun j => lpNorm Q 2 (μ.restrict (tile τ a l j))) m hm0 hs)
  refine summable_fine (fun i => lpNorm W 2 (μ.restrict (tile τ a l i))) X m hm0 (fun _ => lpNorm_nonneg) ?_ ?_
  · apply summable_by_neighbors X (fun i => (Y i + Y (i+1) + Y (i+2)) / γ) hx hb
      ((summable_neighbor Y hy).div_const γ)
    intro i
    let r := a + i*L
    let A := τ ⁻¹' Icc r (r + 3*L)
    have hA : MeasurableSet A := hτ measurableSet_Icc
    obtain ⟨χ,hχs,hχc,hχa,hχb,hχp,hχd⟩ := hχ r L hL
    have ht : tsupport χ ⊆ Ioi (1:ℝ) := fun t h =>
      ha.trans_le ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hL.le)).trans (hχa h).1)
    have hz (x : α) (h : x ∉ A) : τ x ∉ tsupport χ := fun he => h (hχa he)
    have hmid : X (i+1) ≤ lpNorm (fun x => χ (τ x) • W x) 2 μ := by
      refine restrict_le_mul μ W hW (fun x => χ (τ x)) (hχs.continuous.measurable.comp hτ)
        (fun x => hχb (τ x)) _ (measurable_tile τ hτ a L (i+1)) ?_
      intro x h
      apply hχp
      change a + ((i + 1 : ℕ) : ℝ)*L ≤ τ x ∧
        τ x ≤ a + (((i + 1 : ℕ) : ℝ)+1)*L at h
      push_cast at h
      unfold r
      constructor <;> linarith only [h.1,h.2]
    have hforce : lpNorm (fun x => χ (τ x) • Q x) 2 μ ≤ Y i + Y (i+1) + Y (i+2) := by
      have h := mul_restrict_le μ Q hQ (fun x => χ (τ x)) (hχs.continuous.measurable.comp hτ)
        A hA 1 zero_le_one (fun x hx => image_eq_zero_of_notMem_tsupport (hz x hx))
        (fun x => hχb (τ x))
      rw [one_mul] at h
      exact h.trans (triple_le τ hτ a L hL i μ Q hQ)
    have hcomm : lpNorm (fun x => deriv χ (τ x) • W x) 2 μ ≤
        γ/6 * (X i + X (i+1) + X (i+2)) := by
      have h := mul_restrict_le μ W hW (fun x => deriv χ (τ x))
        ((hχs.continuous_deriv (by simp)).measurable.comp hτ) A hA (K/L) (by positivity)
        (fun x hx => image_eq_zero_of_notMem_tsupport (fun ht => hz x hx (tsupport_deriv_subset ht)))
        (fun x => hχd (τ x))
      exact h.trans (mul_le_mul hsmall (triple_le τ hτ a L hL i μ W hW)
        lpNorm_nonneg (by positivity))
    have step := ((mul_le_mul_of_nonneg_left hmid hg.le).trans
        (hgap χ hχs hχc ht)).trans (add_le_add hforce hcomm)
    apply (mul_le_mul_iff_right₀ hg).mp
    refine step.trans_eq ?_
    field_simp
    <;> ring
  · intro i j hj
    exact restrict_le_of_subset μ W hW (sub_tile τ a l hl m i j hj)

#print axioms summable_of_gap
end Knot036.Bands
end
