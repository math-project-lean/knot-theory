import FieldInt036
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

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]

theorem weak_global (h : energy_book C ρ R) (hv : volume_charts C ρ μ)
    (a : NForm M 1)
    (hl : ∀ i, ∀ b : NForm M 0, IsCompact (supportF b) → supportF b ⊆ (C i).source →
      (∫ z in (C i).target, ρ i z * ∑ j, inner ℝ
        (row C R (dForm b) i z j) (row C R a i z j)) = 0) :
    weak_div C R μ a := by
  classical
  intro u hu
  let P : (M → ℝ) → Prop := fun f => ∀ hf : ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ f,
    (∫ p, field_pair C R (dForm (scale_form hf u)) a p ∂μ) = 0
  have hcut {f : M → ℝ} (hf : ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ f) :
      IsCompact (supportF (scale_form hf u)) :=
    hu.of_isClosed_subset isClosed_closure ((cut_support hf u).trans inter_subset_right)
  have hint {f : M → ℝ} (hf : ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ f) :
      Integrable (field_pair C R (dForm (scale_form hf u)) a) μ :=
    field_int C ρ R μ h _ _ ((hcut hf).of_isClosed_subset isClosed_closure (d_support _))
  have hp : P (fun _ => 1) := by
    refine smooth_split (supportF u) hu (fun i => (C i).source) (fun i => (C i).open_source)
      (fun p _ => h.1.1 p) P ?_ ?_ ?_
    · intro f hf he _
      have he' : scale_form hf u = 0 := by
        apply Subtype.ext
        funext p
        rw [scale_form_val]
        apply ContinuousAlternatingMap.ext
        intro v
        change f p • u.val p v = (0 : ℂ)
        by_cases hmem : p ∈ supportF u
        · rw [he p hmem,zero_smul]
        · rw [zero_outside _ hmem]; exact smul_zero _
      rw [he',dForm,map_zero]
      have hzero : field_pair C R (0 : NForm M 1) a = fun _ => 0 :=
        funext fun p => field_vanish C R _ _ p rfl
      rw [hzero,integral_zero]
    · intro f g hf hg hp hq _
      rw [scale_form_add hf hg u,dForm,map_add,field_add C ρ R h]
      exact (integral_add (hint hf) (hint hg)).trans (by rw [hp hf,hq hg,add_zero])
    · intro i f hf hs _
      have hs' : supportF (scale_form hf u) ⊆ (C i).source :=
        (cut_support hf u).trans (inter_subset_left.trans hs)
      refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := (C i).source) (fun p hx => field_vanish C R _ _ p
          (zero_outside _ (fun hm => hx (hs' (d_support _ hm)))))).symm ?_
      rw [chart_integral C ρ μ hv i (h.1.2.1 i) (h.1.2.2.1 i) _ (field_cont C ρ R h _ _)]
      refine Eq.trans ?_ (hl i _ (hcut hf) hs')
      apply setIntegral_congr_fun (C i).open_target.measurableSet
      intro z hz
      exact congrArg (ρ i z * ·) (field_pair_chart C ρ R h (dForm (scale_form hf u)) a i z hz)
  have hh := hp contMDiff_const
  rwa [scale_form_one] at hh

#print axioms weak_global
end Knot036.Tail
end
