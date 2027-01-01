import KnotHolonomy.ContractRevision20261020.NativeLpFourierSynthesis

/-! A uniform bound for the literal difference of two frequency
coefficients bounds the operator difference of the SAME L2 Fourier
synthesis maps, without changing the input representative. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter MeasureTheory FourierTransform
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeRellich
open NativeFourierRegularity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem nativeLpHeterogeneous_sub_smul (a b : Lp ℂ ⊤ (volume : Measure V))
    (u : Lp ℂ 2 (volume : Measure V)) :
    (a - b) • u = (a • u : Lp ℂ 2 (volume : Measure V)) - b • u := by
  apply (eq_sub_iff_add_eq).mpr
  have h := Lp.smul_add (r := 2) (a-b) b u
  simpa only [sub_add_cancel] using h.symm

theorem nativeBoundedSymbol_toLp_sub (g h : V → ℂ)
    (hg : g.HasTemperateGrowth) (hh : h.HasTemperateGrowth)
    (Cg Ch D : ℝ) (bg : ∀ x, ‖g x‖ ≤ Cg) (bh : ∀ x, ‖h x‖ ≤ Ch)
    (bd : ∀ x, ‖(g-h) x‖ ≤ D) :
    (nativeBoundedSymbol_memLp g hg Cg bg).toLp g -
      (nativeBoundedSymbol_memLp h hh Ch bh).toLp h =
      (nativeBoundedSymbol_memLp (g-h) (hg.sub hh) D bd).toLp (g-h) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub
    ((nativeBoundedSymbol_memLp g hg Cg bg).toLp g)
    ((nativeBoundedSymbol_memLp h hh Ch bh).toLp h),
    (nativeBoundedSymbol_memLp g hg Cg bg).coeFn_toLp,
    (nativeBoundedSymbol_memLp h hh Ch bh).coeFn_toLp,
    (nativeBoundedSymbol_memLp (g-h) (hg.sub hh) D bd).coeFn_toLp]
    with x hs hgx hhx hdx
  rw [hs,hdx]
  simp only [Pi.sub_apply,hgx,hhx]

theorem nativeLpFourierSynthesis_difference (g h : V → ℂ)
    (hg : g.HasTemperateGrowth) (hh : h.HasTemperateGrowth)
    (Cg Ch D : ℝ) (bg : ∀ x, ‖g x‖ ≤ Cg) (bh : ∀ x, ‖h x‖ ≤ Ch)
    (bd : ∀ x, ‖(g-h) x‖ ≤ D) (u : Lp ℂ 2 (volume : Measure V)) :
    nativeLpFourierSynthesis g hg Cg bg u - nativeLpFourierSynthesis h hh Ch bh u =
      nativeLpFourierSynthesis (g-h) (hg.sub hh) D bd u := by
  change (Lp.fourierTransformₗᵢ V ℂ).symm
      ((nativeBoundedSymbol_memLp g hg Cg bg).toLp g • u) -
    (Lp.fourierTransformₗᵢ V ℂ).symm
      ((nativeBoundedSymbol_memLp h hh Ch bh).toLp h • u) = _
  rw [← map_sub,← nativeLpHeterogeneous_sub_smul,
    nativeBoundedSymbol_toLp_sub g h hg hh Cg Ch D bg bh bd]
  rfl

theorem nativeLpFourierSynthesis_difference_norm_le (g h : V → ℂ)
    (hg : g.HasTemperateGrowth) (hh : h.HasTemperateGrowth)
    (Cg Ch D : ℝ) (hD : 0 ≤ D) (bg : ∀ x, ‖g x‖ ≤ Cg) (bh : ∀ x, ‖h x‖ ≤ Ch)
    (bd : ∀ x, ‖(g-h) x‖ ≤ D) (u : Lp ℂ 2 (volume : Measure V)) :
    ‖nativeLpFourierSynthesis g hg Cg bg u - nativeLpFourierSynthesis h hh Ch bh u‖ ≤
      D * ‖u‖ := by
  rw [nativeLpFourierSynthesis_difference g h hg hh Cg Ch D bg bh bd]
  exact nativeLpFourierSynthesis_norm_le (g-h) (hg.sub hh) D hD bd u

end KnotHolonomy.ContractRevision20261020.NativeRellich
