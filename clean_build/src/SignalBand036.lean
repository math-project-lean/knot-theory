import GradientSquare036
import SixResidual036
import Signal036
import Band036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000

namespace Knot036.Tail

open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix RealInnerProductSpace
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry
open SC01 Manifold
open scoped Manifold

universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M] {ι : Type v}
variable (C : ι → Patch M) (ρ : ι → Plane → ℝ)
variable (R : ι → Plane → Frame4)

def test_signal {f : M → ℝ} (hf : ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ f)
    (a : NForm M 0) (c : ℂ) : NForm M 0 :=
  scale_form (hf.mul hf) (a - bias M c)

theorem test_signal_row {f : M → ℝ} (hf : ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ f)
    (a : NForm M 0) (c : ℂ) (i : ι) (z : Plane) (hz : z ∈ (C i).target) (j : Fin 4) :
    row C R (dForm (test_signal hf a c)) i z j =
      (f ((C i).symm z)) ^ 2 • row C R (dForm a) i z j +
        (2 * f ((C i).symm z) * gradient C R f i z j) • (signal a ((C i).symm z) - c) := by
  have hScalar : ContDiffOn ℝ ∞ (f ∘ (C i).symm) (C i).target :=
    (hf.comp_contMDiffOn (C i).symm.contMDiffOn).contDiffOn
  have hSignal : signal (test_signal hf a c) ∘ (C i).symm =
      fun y => ((f ∘ (C i).symm) y) ^ 2 • ((signal a ∘ (C i).symm) y - c) := by
    funext y
    change (scale_form (hf.mul hf) (a - bias M c)).val ((C i).symm y) 0 = _
    rw [scale_form_val]
    change (f ((C i).symm y) * f ((C i).symm y)) •
        signal (a - bias M c) ((C i).symm y) =
      (f ((C i).symm y)) ^ 2 • (signal a ((C i).symm y) - c)
    rw [signal_shift, pow_two]
  unfold row gradient
  rw [signal_deriv (test_signal hf a c) (C i) z hz, hSignal, signal_deriv a (C i) z hz]
  exact gradient_deriv (C i).open_target (f ∘ (C i).symm) (signal a ∘ (C i).symm)
    hScalar (signal_smooth a (C i)) c z hz (frameVector (R i z) j)

theorem signal_band (h : energy_book C ρ R) (r : M → ℝ) (t l B : ℝ) (hl : 0 < l)
    (hB : 0 ≤ B) (f : M → ℝ) (hf : ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ f)
    (hb : band C R r t l B f) (a : NForm M 0) (c : ℂ) (p : M) :
    {x | r x ≤ t}.indicator (field_pair C R (dForm a) (dForm a)) p ≤
      field_pair C R (dForm (test_signal hf a c)) (dForm a) p +
        (B / l ^ 2) * {x | t ≤ r x ∧ r x ≤ t + l}.indicator
          (fun q => ‖signal a q - c‖ ^ 2) p := by
  obtain ⟨i, z, hz, rfl⟩ := chart_cases C ρ h.1 p
  let p := (C i).symm z
  let test := test_signal hf a c
  let energy := field_pair C R (dForm a) (dForm a)
  let mixed := field_pair C R (dForm test) (dForm a)
  let deviation (q : M) := ‖signal a q - c‖ ^ 2
  let derivRow := gradient C R f i z
  let formRow := row C R (dForm a) i z
  let testRow := row C R (dForm test) i z
  let region : Set M := {x | t ≤ r x ∧ r x ≤ t + l}
  change {x | r x ≤ t}.indicator energy p ≤ mixed p + (B / l ^ 2) * region.indicator deviation p
  have hMixed : mixed p = ∑ j, inner ℝ (testRow j) (formRow j) :=
    field_pair_chart C ρ R h _ _ i z hz
  have hEnergy : energy p = ∑ j, inner ℝ (formRow j) (formRow j) :=
    field_pair_chart C ρ R h _ _ i z hz
  have hRow (j : Fin 4) :
      testRow j = (f p) ^ 2 • formRow j + (2 * f p * derivRow j) • (signal a p - c) :=
    test_signal_row C R hf a c i z hz j
  have hCorrection : 0 ≤ (B / l ^ 2) * region.indicator deviation p := by
    refine mul_nonneg (div_nonneg hB (pow_pos hl 2).le) ?_
    by_cases hp : p ∈ region
    · rw [indicator_of_mem hp]
      exact sq_nonneg _
    · rw [indicator_of_notMem hp]
  by_cases hInside : r p ≤ t
  · have hData := (hb i z hz).2.1 hInside
    have hSame (j : Fin 4) : testRow j = formRow j := by
      rw [hRow j]
      rw [show f p = 1 from hData.1, show derivRow = 0 from hData.2]
      simp
    have hEqual : mixed p = energy p := by
      simp only [hMixed, hEnergy, hSame]
    rw [indicator_of_mem (show p ∈ {x : M | r x ≤ t} from hInside), hEqual]
    exact le_add_of_nonneg_right hCorrection
  rw [indicator_of_notMem (show p ∉ {x : M | r x ≤ t} from hInside)]
  by_cases hOutside : t + l ≤ r p
  · have hData := (hb i z hz).2.2.1 hOutside
    have hZero (j : Fin 4) : testRow j = 0 := by
      rw [hRow j]
      rw [show f p = 0 from hData.1, show derivRow = 0 from hData.2]
      simp
    have hMixedZero : mixed p = 0 := by
      simp only [hMixed, hZero, inner_zero_left, Finset.sum_const_zero]
    rw [hMixedZero, zero_add]
    exact hCorrection
  have hBand : p ∈ region := ⟨(lt_of_not_ge hInside).le, (lt_of_not_ge hOutside).le⟩
  have hPositive : 0 ≤ mixed p + (∑ j, (derivRow j) ^ 2) * deviation p := by
    simp only [hMixed, hRow, deviation]
    exact gradient_square (f p) derivRow formRow (signal a p - c)
  rw [indicator_of_mem hBand]
  exact hPositive.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (hb i z hz).2.2.2 (sq_nonneg ‖signal a p - c‖)))

#print axioms test_signal
#print axioms test_signal_row
#print axioms signal_band

end Knot036.Tail
end
