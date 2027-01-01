import HilbertSumIndex
import Mathlib.Analysis.Normed.Operator.Compact.Basic

noncomputable section

open Set Filter
open scoped Topology ENNReal

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Knot036.Excision

private theorem pair_norm_mono {P Q R S : Type*}
    [NormedAddCommGroup P] [NormedAddCommGroup Q]
    [NormedAddCommGroup R] [NormedAddCommGroup S]
    (x : WithLp 2 (P × Q)) (y : WithLp 2 (R × S))
    (h₁ : ‖x.ofLp.1‖ ≤ ‖y.ofLp.1‖) (h₂ : ‖x.ofLp.2‖ ≤ ‖y.ofLp.2‖) :
    ‖x‖ ≤ ‖y‖ := by
  rw [WithLp.prod_norm_eq_of_L2 x, WithLp.prod_norm_eq_of_L2 y]
  exact Real.sqrt_le_sqrt
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (pow_le_pow_left₀ (norm_nonneg _) h₂ 2))

private theorem norm_real_pair {P Q : Type*} [NormedAddCommGroup P] [NormedAddCommGroup Q]
    (y : P) (z : Q) : ‖WithLp.toLp 2 (‖y‖, ‖z‖)‖ = ‖WithLp.toLp 2 (y, z)‖ := by
  rw [WithLp.prod_norm_eq_of_L2 (WithLp.toLp 2 (‖y‖, ‖z‖)),
    WithLp.prod_norm_eq_of_L2 (WithLp.toLp 2 (y, z))]
  change Real.sqrt (‖(‖y‖ : ℝ)‖ ^ 2 + ‖(‖z‖ : ℝ)‖ ^ 2) = Real.sqrt (‖y‖ ^ 2 + ‖z‖ ^ 2)
  rw [Real.norm_of_nonneg (norm_nonneg y), Real.norm_of_nonneg (norm_nonneg z)]

variable {X Y Z U H K : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

theorem block_compact (A : X →L[ℝ] Y) (B : Z →L[ℝ] U)
    (ha : IsCompactOperator A) (hb : IsCompactOperator B) : IsCompactOperator (block A B) := by
  obtain ⟨s, hs, hA⟩ := ha
  obtain ⟨t, ht, hB⟩ := hb
  refine ⟨WithLp.toLp 2 '' (s ×ˢ t),
    (hs.prod ht).image (WithLp.prod_continuous_toLp 2 Y U), ?_⟩
  have hFst : Tendsto (WithLp.fstL 2 ℝ X Z) (𝓝 (0 : WithLp 2 (X × Z))) (𝓝 (0 : X)) := by
    simpa only [map_zero] using (WithLp.fstL 2 ℝ X Z).continuous.tendsto (0 : WithLp 2 (X × Z))
  have hSnd : Tendsto (WithLp.sndL 2 ℝ X Z) (𝓝 (0 : WithLp 2 (X × Z))) (𝓝 (0 : Z)) := by
    simpa only [map_zero] using (WithLp.sndL 2 ℝ X Z).continuous.tendsto (0 : WithLp 2 (X × Z))
  change ∀ᶠ x in 𝓝 (0 : WithLp 2 (X × Z)), block A B x ∈ WithLp.toLp 2 '' (s ×ˢ t)
  filter_upwards [hFst.eventually hA, hSnd.eventually hB] with x hx hz
  rw [block_apply A B x]
  exact ⟨(A x.ofLp.1, B x.ofLp.2), ⟨hx, hz⟩, rfl⟩

theorem block_mono (A : X →L[ℝ] Y) (B : Z →L[ℝ] U)
    (C : X →L[ℝ] H) (D : Z →L[ℝ] K) (x : WithLp 2 (X × Z))
    (hx : ‖A x.ofLp.1‖ ≤ ‖C x.ofLp.1‖) (hz : ‖B x.ofLp.2‖ ≤ ‖D x.ofLp.2‖) :
    ‖block A B x‖ ≤ ‖block C D x‖ := by
  rw [block_apply A B x, block_apply C D x]
  exact pair_norm_mono _ _ hx hz

theorem block_graph (A : X →L[ℝ] Y) (B : Z →L[ℝ] U)
    (C : X →L[ℝ] H) (D : Z →L[ℝ] K) (x : WithLp 2 (X × Z))
    (hx : ‖x.ofLp.1‖ ≤ ‖A x.ofLp.1‖ + ‖C x.ofLp.1‖)
    (hz : ‖x.ofLp.2‖ ≤ ‖B x.ofLp.2‖ + ‖D x.ofLp.2‖) :
    ‖x‖ ≤ ‖block A B x‖ + ‖block C D x‖ := by
  let u : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (‖A x.ofLp.1‖, ‖B x.ofLp.2‖)
  let v : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (‖C x.ofLp.1‖, ‖D x.ofLp.2‖)
  have h₁ : ‖x.ofLp.1‖ ≤ ‖(u + v).ofLp.1‖ := by
    change ‖x.ofLp.1‖ ≤ ‖(‖A x.ofLp.1‖ + ‖C x.ofLp.1‖ : ℝ)‖
    exact hx.trans_eq (Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).symm
  have h₂ : ‖x.ofLp.2‖ ≤ ‖(u + v).ofLp.2‖ := by
    change ‖x.ofLp.2‖ ≤ ‖(‖B x.ofLp.2‖ + ‖D x.ofLp.2‖ : ℝ)‖
    exact hz.trans_eq (Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).symm
  have hu : ‖u‖ = ‖block A B x‖ := by
    rw [block_apply A B x]
    exact norm_real_pair _ _
  have hv : ‖v‖ = ‖block C D x‖ := by
    rw [block_apply C D x]
    exact norm_real_pair _ _
  calc
    ‖x‖ ≤ ‖u + v‖ := pair_norm_mono x (u + v) h₁ h₂
    _ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    _ = ‖block A B x‖ + ‖block C D x‖ := congrArg₂ (· + ·) hu hv

#print axioms block_compact
#print axioms block_mono
#print axioms block_graph

end Knot036.Excision

end
