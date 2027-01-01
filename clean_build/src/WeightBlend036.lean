import Signal036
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
theorem gradient_comp (H : M → ℝ) (hH : ContMDiff (eu) (tr) ∞ H)
    (f : ℝ → ℝ) (df : ℝ → ℝ) (hd : ∀ t, HasDerivAt f (df t) t)
    (c : Patch M) (z : Plane) (hz : z ∈ c.target) (v : Plane) :
    fderiv ℝ ((f ∘ H) ∘ c.symm) z v =
      df (H (c.symm z)) * fderiv ℝ (H ∘ c.symm) z v := by
  have hh : ContDiffOn ℝ ∞ (H ∘ c.symm) c.target :=
    (hH.comp_contMDiffOn c.symm.contMDiffOn).contDiffOn
  have hh' := ((hh.contDiffAt (c.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun ((hd ((H ∘ c.symm) z)).comp_hasFDerivAt z hh').fderiv v

theorem scalar_blend (H : M → ℝ) (hH : ContMDiff (eu) (tr) ∞ H)
    (f : ℝ → ℝ) (df : ℝ → ℝ) (hd : ∀ t, HasDerivAt f (df t) t)
    (hf : ContMDiff (eu) (tr) ∞ (f ∘ H)) (a : NForm M 0) (c : Patch M)
    (z : Plane) (hz : z ∈ c.target) (v : Plane) :
    coord c (dForm (scale_form hf a)).val z ![v] =
      f (H (c.symm z)) • coord c (dForm a).val z ![v] +
        (df (H (c.symm z)) * fderiv ℝ (H ∘ c.symm) z v) • signal a (c.symm z) := by
  have h1 : ContDiffOn ℝ ∞ ((f ∘ H) ∘ c.symm) c.target :=
    (hf.comp_contMDiffOn c.symm.contMDiffOn).contDiffOn
  have h2 := signal_smooth a c
  have h3 := ((h1.contDiffAt (c.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h4 := ((h2.contDiffAt (c.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have he : signal (scale_form hf a) ∘ c.symm =
      (((f ∘ H) ∘ c.symm) • (signal a ∘ c.symm)) := rfl
  rw [signal_deriv _ c z hz,he,signal_deriv _ c z hz,
    ← gradient_comp H hH f df hd c z hz v]
  exact DFunLike.congr_fun (h3.smul h4).fderiv v

theorem form_blend (H : M → ℝ) (hH : ContMDiff (eu) (tr) ∞ H)
    (f : ℝ → ℝ) (df : ℝ → ℝ) (hd : ∀ t, HasDerivAt f (df t) t)
    (hf : ContMDiff (eu) (tr) ∞ (f ∘ H)) (a : NForm M 1) (c : Patch M)
    (z : Plane) (hz : z ∈ c.target) (v w : Plane) :
    coord c (dForm (scale_form hf a)).val z ![v,w] =
      f (H (c.symm z)) • coord c (dForm a).val z ![v,w] +
        ((df (H (c.symm z)) * fderiv ℝ (H ∘ c.symm) z v) • coord c a.val z ![w] -
          (df (H (c.symm z)) * fderiv ℝ (H ∘ c.symm) z w) • coord c a.val z ![v]) := by
  have h1 : ContDiffOn ℝ ∞ ((f ∘ H) ∘ c.symm) c.target :=
    (hf.comp_contMDiffOn c.symm.contMDiffOn).contDiffOn
  rw [coord_d _ c z hz,scale_form_coord hf a c,coord_d a c z hz,
    ← gradient_comp H hH f df hd c z hz v,← gradient_comp H hH f df hd c z hz w]
  exact diff_multiply c.open_target _ _ h1 (coord_smooth a c) z hz v w
#print axioms gradient_comp
#print axioms scalar_blend
#print axioms form_blend
end Knot036.Tail
end
