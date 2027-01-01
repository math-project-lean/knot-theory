import MovedWeak036
import MarchFlux036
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

variable [IsManifold (eu) ∞ M]
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}
local notation "tr" => 𝓘(ℝ,ℝ)

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
theorem flux_away (hb : energy_book C ρ R)
    (H : M → ℝ) (hH : ContMDiff (eu) (tr) ∞ H)
    (w η : ℝ → ℝ) (hη : ∀ t, HasDerivAt η (w t) t)
    (hw' : ContMDiff (eu) (tr) ∞ (w ∘ H)) (hη' : ContMDiff (eu) (tr) ∞ (η ∘ H))
    (A B : NForm M 1) (X : NForm M 0) (p : M) (hp : w (H p) = 0)
    (hx : p ∉ supportF (scale_form hw' X)) :
    flux C ρ R hw' hη' A B X p = -(η (H p) * cross C ρ (dForm B) (dForm A) p) := by
  unfold flux
  rw [field_vanish C R _ _ p (zero_outside _ (fun h => hx (d_support _ h))),zero_sub]
  obtain ⟨i,z,hz,rfl⟩ := chart_cases C ρ hb.1 p
  have hd : blocks C R (dForm (scale_form hη' B)) i z =
      η (H ((C i).symm z)) • blocks C R (dForm B) i z := by
    funext k
    let E := frameVector (R i z)
    have hf := form_blend H hH η w hη hη' B (C i) z hz (E (pairFirst k)) (E (pairSecond k))
    rw [hp,zero_mul,zero_mul,zero_smul,zero_smul,sub_zero,add_zero] at hf
    exact hf
  rw [cross_chart C ρ R hb _ _ i z hz,cross_chart C ρ R hb _ _ i z hz,hd]
  simp only [qSix,Pi.smul_apply,real_inner_smul_left,Finset.mul_sum]
#print axioms flux_away
end Knot036.Tail
end
