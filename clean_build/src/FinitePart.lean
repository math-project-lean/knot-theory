import ColumnDiagonal

noncomputable section

open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace BigOperators InnerProductSpace

namespace Knot036.ShortIndex

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

theorem finite_part {I : Type*} {l : Filter I} [l.NeBot]
    (h : I → ℝ) (hh : Tendsto h l (𝓝 0)) (hne : ∀ᶠ i in l, h i ≠ 0)
    (F : I → ℝ) {L : ℝ} (hF : Tendsto F l (𝓝 L)) (a : ℕ → ℝ) (d : ℕ)
    (hres : Tendsto (fun i => F i - ∑ j ∈ Finset.range (d + 1), a j / (h i) ^ j) l (𝓝 0)) :
    a 0 = L ∧ ∀ j ∈ Icc 1 d, a j = 0 := by
  have hsum : Tendsto (fun i => ∑ j ∈ Finset.range (d + 1), a j / (h i) ^ j) l (𝓝 L) := by
    simpa only [sub_zero, sub_sub_cancel] using hF.sub hres
  clear hres hF F
  induction d with
  | zero =>
    have hconst : Tendsto (fun _ : I => a 0) l (𝓝 L) := by
      simpa only [Nat.zero_add, Finset.sum_range_one, pow_zero, div_one] using hsum
    refine ⟨tendsto_nhds_unique tendsto_const_nhds hconst, ?_⟩
    intro j hj
    exact ((by decide : ¬ (1 : ℕ) ≤ 0) (hj.1.trans hj.2)).elim
  | succ d ih =>
    have hp : Tendsto (fun i => (h i) ^ (d + 1)) l (𝓝 (0 : ℝ)) := by
      simpa only [zero_pow (Nat.succ_ne_zero d)] using hh.pow (d + 1)
    have hlowerTerm (j : ℕ) (hj : j ∈ Finset.range (d + 1)) :
        Tendsto (fun i => a j * (h i) ^ (d + 1 - j)) l (𝓝 0) := by
      have hn : d + 1 - j ≠ 0 := ne_of_gt (Nat.sub_pos_of_lt (Finset.mem_range.mp hj))
      have hpow : Tendsto (fun i => (h i) ^ (d + 1 - j)) l (𝓝 0) := by
        simpa only [zero_pow hn] using hh.pow (d + 1 - j)
      simpa only [mul_zero] using hpow.const_mul (a j)
    have hlower : Tendsto (fun i => ∑ j ∈ Finset.range (d + 1), a j * (h i) ^ (d + 1 - j))
        l (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range (d + 1)) hlowerTerm
    have htopLim : Tendsto
        (fun i => (∑ j ∈ Finset.range (d + 1), a j * (h i) ^ (d + 1 - j)) + a (d + 1))
        l (𝓝 (a (d + 1))) := by
      simpa only [zero_add] using hlower.add (tendsto_const_nhds (x := a (d + 1)))
    have hcancel :
        (fun i => (∑ j ∈ Finset.range (d + 1 + 1), a j / (h i) ^ j) * (h i) ^ (d + 1)) =ᶠ[l]
          (fun i => (∑ j ∈ Finset.range (d + 1), a j * (h i) ^ (d + 1 - j)) + a (d + 1)) := by
      filter_upwards [hne] with i hi
      have he (j : ℕ) (hj : j ≤ d + 1) :
          a j / (h i) ^ j * (h i) ^ (d + 1) = a j * (h i) ^ (d + 1 - j) := by
        have hpow : (h i) ^ j * (h i) ^ (d + 1 - j) = (h i) ^ (d + 1) := by
          rw [← pow_add, Nat.add_sub_of_le hj]
        rw [← hpow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero j hi)]
      rw [Finset.sum_mul, Finset.sum_range_succ, he (d + 1) le_rfl, Nat.sub_self, pow_zero, mul_one]
      exact congrArg (fun v => v + a (d + 1))
        (Finset.sum_congr rfl (fun j hj => he j (Nat.le_of_lt (Finset.mem_range.mp hj))))
    have hzeroLim : Tendsto
        (fun i => (∑ j ∈ Finset.range (d + 1), a j * (h i) ^ (d + 1 - j)) + a (d + 1))
        l (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using (hsum.mul hp).congr' hcancel
    have htop : a (d + 1) = 0 := tendsto_nhds_unique htopLim hzeroLim
    have hdrop : Tendsto (fun i => ∑ j ∈ Finset.range (d + 1), a j / (h i) ^ j) l (𝓝 L) := by
      refine hsum.congr' (Eventually.of_forall (fun i => ?_))
      rw [Finset.sum_range_succ, htop, zero_div, add_zero]
    obtain ⟨h0, hlo⟩ := ih hdrop
    refine ⟨h0, ?_⟩
    intro j hj
    by_cases he : j = d + 1
    · simpa only [he] using htop
    · exact hlo j ⟨hj.1, Nat.le_of_lt_succ (lt_of_le_of_ne hj.2 he)⟩

section Diagonal

variable {ι κ H K W : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {I : Type*} {l : Filter I} {t : I → ℝ} {T M : ℝ}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem diagonal_finite_part [Countable ι] [Countable κ]
    (J : W →L[ℝ] H) (hJ : Function.Injective J)
    (D : W →L[ℝ] K) (hD : D.IsFredholm)
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis κ ℝ K)
    {A : Approximation H} {B : Approximation K} (P : GreenPair A B)
    (hA : Bounds A e T M) (hB : Bounds B f T M) (hP : CrossBounds P e T M)
    (A₀ : ℝ → H →L[ℝ] W)
    (hU : ∀ s ∈ Ioc 0 T, J.comp (A₀ s) = A.U s)
    (hX : ∀ s ∈ Ioc 0 T, D.comp (A₀ s) = P.X s)
    (hdual : ∀ s ∈ Ioc 0 T, ∀ w y, ⟪D w, B.U s y⟫_ℝ = ⟪J w, P.Y s y⟫_ℝ)
    {μ : Measure α} {ν : Measure β} (C : Columns μ e A T) (F : Columns ν f B T)
    [l.NeBot] (ht : ∀ i, t i ∈ Ioc 0 T) (hlim : Tendsto t l (𝓝 0))
    (h : I → ℝ) (hh : Tendsto h l (𝓝 0)) (hne : ∀ᶠ i in l, h i ≠ 0)
    (a : ℕ → ℝ) (d : ℕ)
    (hres : Tendsto (fun i =>
      ((∫ p, C.d (2 * t i) p ∂μ) - ∫ q, F.d (2 * t i) q ∂ν) -
        ∑ j ∈ Finset.range (d + 1), a j / (h i) ^ j) l (𝓝 0)) :
    a 0 = (D.index : ℝ) := by
  have hd := diagonal_index J hJ D hD e f P hA hB hP A₀ hU hX hdual C F ht hlim
  exact (finite_part h hh hne _ hd a d hres).1

end Diagonal

#print axioms finite_part
#print axioms diagonal_finite_part

end Knot036.ShortIndex
end
