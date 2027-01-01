import FormPoint036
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
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus


open SC01
open Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PS" => (Plane × ℝ)
local notation "euS" => 𝓘(ℝ,Plane × ℝ)
local notation "piH" => (eu).prod 𝓘(ℝ,ℝ)
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

theorem form_chart_test (a : NRaw M k) (h : ∀ c : Patch M, ContDiffOn ℝ ∞ (coord c a) c.target) :
    a ∈ NativeSmooth (M:=M) (eu) k :=
  form_of_cover mainPatch (fun p => ⟨p,mem_chart_source Plane p⟩) a (fun p => h (mainPatch p))

def scale_form {f : M → ℝ} (hf : ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ f) (a : NForm M k) :
    NForm M k := by
  refine ⟨fun p => f p • a.val p,form_chart_test _ (fun c => ?_)⟩
  have h : ContDiffOn ℝ ∞ (f ∘ c.symm) c.target := (hf.comp_contMDiffOn c.symm.contMDiffOn).contDiffOn
  exact (h.smul (coord_smooth a c)).congr (fun z _ => ContinuousAlternatingMap.ext fun _ => rfl)

theorem scale_form_val {f : M → ℝ} (hf : ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ f)
    (a : NForm M k) (p : M) : (scale_form hf a).val p = f p • a.val p := rfl

theorem scale_form_coord {f : M → ℝ} (hf : ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ f)
    (a : NForm M k) (c : Patch M) :
    coord c (scale_form hf a).val = (f ∘ c.symm) • coord c a.val :=
  funext fun _ => ContinuousAlternatingMap.ext fun _ => rfl

theorem scale_form_add {f g : M → ℝ} (hf : ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ f)
    (hg : ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ g) (a : NForm M k) :
    scale_form (hf.add hg) a = scale_form hf a + scale_form hg a := by
  apply Subtype.ext
  funext p
  change (f p + g p) • a.val p = f p • a.val p + g p • a.val p
  apply ContinuousAlternatingMap.ext
  intro v
  change (f p + g p) • a.val p v = f p • a.val p v + g p • a.val p v
  exact add_smul (f p) (g p) (a.val p v)

theorem scale_form_one (a : NForm M k) :
    scale_form (contMDiff_const (c := (1:ℝ))) a = a := by
  apply Subtype.ext
  funext p
  rw [scale_form_val,one_smul]

def supportF (a : NForm M k) : Set M := closure {p | a.val p ≠ 0}

theorem zero_outside (a : NForm M k) {p : M} (hp : p ∉ supportF a) : a.val p = 0 :=
  Classical.byContradiction fun h => hp (subset_closure h)

theorem cut_support {f : M → ℝ} (hf : ContMDiff (eu) 𝓘(ℝ,ℝ) ∞ f)
    (a : NForm M k) : supportF (scale_form hf a) ⊆ tsupport f ∩ supportF a := by
  apply closure_minimal _ ((isClosed_tsupport _).inter isClosed_closure)
  intro p hp
  change (scale_form hf a).val p ≠ 0 at hp
  rw [scale_form_val] at hp
  exact ⟨subset_closure (show f p ≠ 0 from fun h => hp (by rw [h]; exact ContinuousAlternatingMap.ext (fun v => zero_smul ℝ (a.val p v)))),
    subset_closure (show a.val p ≠ 0 from fun h => hp (by rw [h]; exact ContinuousAlternatingMap.ext (fun v => (show f p • (0:ℂ) = 0 from smul_zero _))))⟩

theorem d_support (a : NForm M k) : supportF (dForm a) ⊆ supportF a :=
  closure_minimal (fun p hp => Classical.byContradiction fun h =>
    hp (d_away (S := supportF a) isClosed_closure (fun _ => zero_outside a) _ h)) isClosed_closure

#print axioms form_chart_test
#print axioms scale_form
#print axioms scale_form_val
#print axioms scale_form_coord
#print axioms scale_form_add
#print axioms scale_form_one
#print axioms supportF
#print axioms zero_outside
#print axioms cut_support
#print axioms d_support
end Knot036.Tail
end
