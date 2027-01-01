import KnotHolonomy.ContractRevision20261117.SourceForward0306.Common.CommonSchema0
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Literal full Euclidean-chart L2. This is not an assertion identifying a
native-global Sobolev completion with ambient Lp. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeEuclideanL2

abbrev ChartL2 (d r : ℕ) := Lp (NativeE r) 2 (volume : Measure (NativeE d))

def translate (d r : ℕ) (y : NativeE d) : ChartL2 d r →ₗᵢ[ℝ] ChartL2 d r :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x => x+y) (measurePreserving_add_right volume y)

theorem translate_norm (d r : ℕ) (y : NativeE d) (u : ChartL2 d r) :
    ‖translate d r y u‖ = ‖u‖ := (translate d r y).norm_map u

theorem translate_difference_norm (d r : ℕ) (y : NativeE d) (u v : ChartL2 d r) :
    ‖translate d r y u - translate d r y v‖ = ‖u-v‖ := by
  rw [← map_sub]
  exact (translate d r y).norm_map _

theorem translate_readout (d r : ℕ) (y : NativeE d) (u : ChartL2 d r) :
    (translate d r y u : NativeE d → NativeE r) =ᵐ[volume] (fun x => u (x+y)) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume y)

theorem translate_zero (d r : ℕ) (u : ChartL2 d r) : translate d r 0 u = u := by
  apply Lp.ext
  simpa only [add_zero] using translate_readout d r 0 u

theorem translate_add (d r : ℕ) (y z : NativeE d) (u : ChartL2 d r) :
    translate d r z (translate d r y u) = translate d r (y+z) u := by
  have hh := Lp.compMeasurePreserving_comp_apply u
    (measurePreserving_add_right volume y) (measurePreserving_add_right volume z)
  have heq : (fun x : NativeE d => x+y) ∘ (fun x => x+z) = (fun x => x+(y+z)) := by
    funext x
    simp only [Function.comp_apply]
    abel
  change Lp.compMeasurePreserving (fun x => x+z) (measurePreserving_add_right volume z)
    (Lp.compMeasurePreserving (fun x => x+y) (measurePreserving_add_right volume y) u) =
      Lp.compMeasurePreserving (fun x => x+(y+z)) (measurePreserving_add_right volume (y+z)) u
  simpa only [heq] using hh.symm

theorem translate_inverse (d r : ℕ) (y : NativeE d) (u : ChartL2 d r) :
    translate d r (-y) (translate d r y u) = u := by
  rw [translate_add, add_neg_cancel, translate_zero]

/-- Genuine compact continuous density in the literal real L2 space. -/
theorem exists_compact_continuous_approximation (d r : ℕ) (u : ChartL2 d r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : NativeE d → NativeE r) (hg : MemLp g 2 volume),
      Continuous g ∧ HasCompactSupport g ∧ ‖u - hg.toLp g‖ ≤ ε := by
  have he : ENNReal.ofReal ε ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨g,hgc,happrox,hg,hgm⟩ := (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le (by simp) he
  refine ⟨g,hgm,hg,hgc,?_⟩
  have heq : (fun x => (u - hgm.toLp g : ChartL2 d r) x) =ᵐ[volume] (fun x => u x - g x) := by
    filter_upwards [Lp.coeFn_sub u (hgm.toLp g), hgm.coeFn_toLp] with x hx hxg
    change (u - hgm.toLp g : ChartL2 d r) x = u x - g x
    rw [hx]
    change u x - (hgm.toLp g) x = u x - g x
    rw [hxg]
  rw [Lp.norm_def, eLpNorm_congr_ae heq]
  exact (ENNReal.toReal_mono (by simp) happrox).trans_eq (ENNReal.toReal_ofReal (le_of_lt hε))

#print axioms translate
#print axioms translate_readout
#print axioms translate_add
#print axioms exists_compact_continuous_approximation
end NativeEuclideanL2
end KnotHolonomy.ContractRevision20261117.SourceForward0306
