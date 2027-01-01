import SmoothSplit036
import EntryCharts036
import TopLocal036
import CoordinateSymbol
import CutChart036
import NativeStokes036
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

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
theorem global_stokes (h : positive_coords C ρ) (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (hv : volume_charts C ρ μ) (a : NForm M 3) (ha : IsCompact (supportF a)) :
    (∫ p, top_reading C ρ (dForm a).val p ∂μ) = 0 := by
  classical
  let P : (M → ℝ) → Prop := fun f => ∀ hf : ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ f,
    (∫ p, top_reading C ρ (dForm (scale_form hf a)).val p ∂μ) = 0
  have hcut {f : M → ℝ} (hf : ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ f) :
      IsCompact (supportF (scale_form hf a)) :=
    ha.of_isClosed_subset isClosed_closure ((cut_support hf a).trans inter_subset_right)
  have hint {f : M → ℝ} (hf : ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ f) :
      Integrable (top_reading C ρ (dForm (scale_form hf a)).val) μ :=
    (top_read_cont C ρ h _).integrable_of_hasCompactSupport
      (top_read_compact C ρ _ ((hcut hf).of_isClosed_subset isClosed_closure (d_support _)))
  have hp : P (fun _ => 1) := by
    refine smooth_split (supportF a) ha (fun i => (C i).source) (fun i => (C i).open_source)
      (fun p _ => h.1 p) P ?_ ?_ ?_
    · intro f hf he _
      have he' : scale_form hf a = 0 := by
        apply Subtype.ext
        funext p
        rw [scale_form_val]
        apply ContinuousAlternatingMap.ext
        intro u
        change f p • a.val p u = (0 : ℂ)
        by_cases hmem : p ∈ supportF a
        · rw [he p hmem,zero_smul]
        · rw [zero_outside _ hmem]; exact smul_zero _
      rw [he',dForm,map_zero]
      have hzero : top_reading C ρ (0 : NForm M 4).val = fun _ => 0 :=
        funext fun p => top_reading_zero C ρ _ _ rfl
      rw [hzero,integral_zero]
    · intro f g hf hg hp hq _
      rw [scale_form_add hf hg a,dForm,map_add,top_reading_add]
      exact (integral_add (hint hf) (hint hg)).trans (by rw [hp hf,hq hg,add_zero])
    · intro i f hf hs _
      have hs' : supportF (scale_form hf a) ⊆ (C i).source :=
        (cut_support hf a).trans (inter_subset_left.trans hs)
      refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := (C i).source) (fun p hx => top_reading_zero C ρ _ p
          (zero_outside _ (fun hm => hx (hs' (d_support _ hm)))))).symm ?_
      rw [top_chart_integral C ρ h μ hv,chart_stokes _ _ (hcut hf) hs']
  have hh := hp contMDiff_const
  rwa [scale_form_one] at hh

#print axioms global_stokes
end Knot036.Tail
end
