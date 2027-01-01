import SixResidual036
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
open scoped ContDiff Topology BigOperators Matrix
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

theorem positive_band (h : energy_book C ρ R) (r : M → ℝ) (t B : ℝ)
    (ht : 1 ≤ t) (hB : 0 ≤ B) (f : M → ℝ) (hf : ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ f)
    (hb : band C R r t t B f) (a : NForm M 1) (ha : polar C R (dForm a) 1)
    (ε : ℝ) (hε : 0 < ε) (p : M) :
    {x | r x ≤ t}.indicator (cross C ρ (dForm a) (dForm a)) p ≤
      cross C ρ (dForm (scale_form hf a)) (dForm a) p +
        (ε * (B / t ^ 2)) * {x | r x ≤ 2 * t}.indicator (field_pair C R a a) p +
        ε⁻¹ * {x | t ≤ r x}.indicator (cross C ρ (dForm a) (dForm a)) p := by
  obtain ⟨i, z, hz, rfl⟩ := chart_cases C ρ h.1 p
  let p := (C i).symm z
  let energy := cross C ρ (dForm a) (dForm a)
  let scaledPair := cross C ρ (dForm (scale_form hf a)) (dForm a)
  let fieldEnergy := field_pair C R a a
  let base := blocks C R (dForm a) i z
  let scaled := blocks C R (dForm (scale_form hf a)) i z
  let derivRow := gradient C R f i z
  let formRow := row C R a i z
  change {x | r x ≤ t}.indicator energy p ≤ scaledPair p +
    (ε * (B / t ^ 2)) * {x | r x ≤ 2 * t}.indicator fieldEnergy p +
    ε⁻¹ * {x | t ≤ r x}.indicator energy p
  have hCross : scaledPair p = qSix scaled base := cross_chart C ρ R h _ _ i z hz
  have hSelf : energy p = ∑ k, ‖base k‖ ^ 2 := cross_polar C ρ R h _ ha i z hz
  have hField : fieldEnergy p = ∑ j, ‖formRow j‖ ^ 2 := field_sq_chart C ρ R h a i z hz
  have hSelf₀ : 0 ≤ energy p := by
    rw [hSelf]
    exact Finset.sum_nonneg (fun k _ => sq_nonneg ‖base k‖)
  have hIndicator (s : Set M) (g : M → ℝ) (hg : 0 ≤ g p) : 0 ≤ s.indicator g p := by
    by_cases hp : p ∈ s
    · rwa [indicator_of_mem hp]
    · rw [indicator_of_notMem hp]
  have hFieldTerm :
      0 ≤ (ε * (B / t ^ 2)) * {x | r x ≤ 2 * t}.indicator fieldEnergy p :=
    mul_nonneg (mul_nonneg hε.le (div_nonneg hB (pow_pos (zero_lt_one.trans_le ht) 2).le))
      (hIndicator _ _ (field_nonneg C ρ R h a p))
  have hTailTerm : 0 ≤ ε⁻¹ * {x | t ≤ r x}.indicator energy p :=
    mul_nonneg (inv_nonneg.mpr hε.le) (hIndicator _ _ hSelf₀)
  by_cases hInside : r p ≤ t
  · have hBlocks : scaled = base := band_inside C R hf hb a i z hz hInside
    have hEqual : scaledPair p = energy p := by
      rw [hCross, hBlocks]
      exact (cross_chart C ρ R h (dForm a) (dForm a) i z hz).symm
    rw [indicator_of_mem (show p ∈ {x : M | r x ≤ t} from hInside), hEqual]
    linarith only [hFieldTerm, hTailTerm]
  have hLeft : p ∉ {x : M | r x ≤ t} := hInside
  by_cases hOutside : 2 * t < r p
  · have hBlocks : scaled = 0 := band_outside C R hf hb a i z hz (by
      change t + t ≤ r p
      linarith only [hOutside])
    have hZero : scaledPair p = 0 := by
      rw [hCross, hBlocks]
      simp only [qSix, Pi.zero_apply, inner_zero_left, Finset.sum_const_zero]
    rw [indicator_of_notMem hLeft, hZero]
    linarith only [hFieldTerm, hTailTerm]
  have hMiddle : p ∈ {x : M | r x ≤ 2 * t} := le_of_not_gt hOutside
  have hRight : p ∈ {x : M | t ≤ r x} := (lt_of_not_ge hInside).le
  have hPolar (k : Fin 6) : base (complementaryPair k) = base k :=
    (ha i z hz k).trans (one_smul ℝ _)
  have hPositive := six_positive base scaled derivRow formRow (f p) (hb i z hz).1
    hPolar (blocks_multiply C R hf a i z hz) ε hε
  have hError : ε * (∑ j, (derivRow j) ^ 2) * (∑ j, ‖formRow j‖ ^ 2) ≤
      (ε * (B / t ^ 2)) * fieldEnergy p := by
    rw [hField]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb i z hz).2.2.2 hε.le)
      (Finset.sum_nonneg (fun j _ => sq_nonneg ‖formRow j‖))
  rw [indicator_of_notMem hLeft, indicator_of_mem hMiddle, indicator_of_mem hRight, hCross, hSelf]
  exact hPositive.trans (add_le_add (add_le_add le_rfl hError) le_rfl)

#print axioms positive_band

end Knot036.Tail
end
