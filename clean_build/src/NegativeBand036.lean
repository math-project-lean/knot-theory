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
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M] {ι : Type v}
variable (C : ι → Patch M) (ρ : ι → Plane → ℝ)

variable (R : ι → Plane → Frame4)

local notation "rm" => 𝓘(ℝ,ℝ)

theorem negative_band (h : energy_book C ρ R) (r : M → ℝ) (t B : ℝ)
    (ht : 1 ≤ t) (hB : 0 ≤ B) (f : M → ℝ) (hf : ContMDiff (eu) (rm) ∞ f)
    (hb : band C R r t t B f) (a : NForm M 1) (b : NForm M 2)
    (ha : polar C R (b - dForm a) (-1)) (hs : ∀ p ∈ supportF b, r p ≤ t) (p : M) :
    cross C ρ (b - dForm (scale_form hf a)) (b - dForm (scale_form hf a)) p +
      {x | r x ≤ t}.indicator (fun y => -cross C ρ (b-dForm a) (b-dForm a) y) p ≤
      (4*B/t^2) * {x | r x ≤ 2*t}.indicator (field_pair C R a a) p := by
  obtain ⟨i,z,hz,rfl⟩ := chart_cases C ρ h.1 p
  let p := (C i).symm z
  have dx := blocks_multiply C R hf a i z hz
  have hh := hb i z hz
  by_cases hi : r p ≤ t
  · rw [indicator_of_mem (show p ∈ {x | r x ≤ t} from hi),
        indicator_of_mem (show p ∈ {x | r x ≤ 2*t} from by change r p ≤ 2*t; linarith)]
    have ee : cross C ρ (b - dForm (scale_form hf a)) (b - dForm (scale_form hf a)) ((C i).symm z) =
        cross C ρ (b-dForm a) (b-dForm a) ((C i).symm z) := by
      rw [cross_chart C ρ R h _ _ i z hz,cross_chart C ρ R h _ _ i z hz,
        blocks_sub,blocks_sub,band_inside C R hf hb a i z hz hi]
    rw [ee,add_neg_cancel]
    exact mul_nonneg (by positivity) (field_nonneg C ρ R h a p)
  have bx := blocks_zero C R b i z (zero_outside b (fun hp => hi (hs p hp)))
  rw [indicator_of_notMem (show p ∉ {x | r x ≤ t} from hi),add_zero,
    cross_chart C ρ R h _ _ i z hz,blocks_sub]
  by_cases ho : r p ≤ 2*t
  · rw [indicator_of_mem (show p ∈ {x | r x ≤ 2*t} from ho),field_sq_chart C ρ R h a i z hz]
    have hh' : ∀ k, (blocks C R b i z - blocks C R (dForm a) i z) (complementaryPair k) =
        -(blocks C R b i z - blocks C R (dForm a) i z) k := by
      intro k
      have hv := ha i z hz k
      rw [blocks_sub,neg_one_smul] at hv
      exact hv
    refine (six_residual _ _ _ _ _ _ hh' (Or.inl bx) dx).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh.2.2.2 (by norm_num))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have ho' : t+t ≤ r p := by linarith
    rw [indicator_of_notMem (show p ∉ {x | r x ≤ 2*t} from ho),bx,
      band_outside C R hf hb a _ _ hz ho']
    simp [qSix]

#print axioms negative_band
end Knot036.Tail
end
