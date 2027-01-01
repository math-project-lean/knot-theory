import CollarClosed036
import CollarTime036
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import LocalPair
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
open Knot036.Chart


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

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}
local notation "yv" => 𝓘(ℝ,V)
local notation "tr" => 𝓘(ℝ,ℝ)
local notation "yvP" => (yv).prod (tr)
local notation "Dr" => PartialDiffeomorph (yvP) (eu) (Y × ℝ) M ∞

def collarHom (e : Dr) (γ : ℝ) (z : M × ℝ) : M := by
  classical
  exact if z.1 ∈ e.target then
    e ((e.symm z.1).1,collarTime γ (e.symm z.1).2 z.2) else z.1

theorem collarHom_mem (e : Dr) (γ : ℝ) (q : M) (hq : q ∈ e.target) (s : ℝ) :
    collarHom e γ (q,s) = e ((e.symm q).1,collarTime γ (e.symm q).2 s) := by
  simp only [collarHom,ite_eq_left hq]

theorem collarHom_out (e : Dr) (γ : ℝ) (q : M) (hq : q ∉ e.target) (s : ℝ) :
    collarHom e γ (q,s) = q := by simp only [collarHom,ite_eq_right hq]

theorem collarHom_value (e : Dr) (γ : ℝ) (q : Y × ℝ) (hq : q ∈ e.source) (s : ℝ) :
    collarHom e γ (e q,s) = e (q.1,collarTime γ q.2 s) := by
  rw [collarHom_mem e γ _ (e.toPartialEquiv.map_source hq), show e.symm (e q) = q from e.toPartialEquiv.left_inv hq]

theorem collarHom_one (e : Dr) (γ : ℝ) (p : M) : collarHom e γ (p,1) = p := by
  by_cases hp : p ∈ e.target
  · rw [collarHom_mem e γ p hp,collarTime_one]
    exact e.toPartialEquiv.right_inv hp
  exact collarHom_out e γ p hp 1

theorem collarHom_smooth (e : Dr) (hg : 0 < γ)
    (hs : e.source = {q | -γ < q.2})
    (hcl : IsClosed (e '' {q | -3*γ/4 ≤ q.2})) :
    ContMDiff (piH) (eu) ∞ (collarHom e γ) := by
  intro z
  have hx : ContMDiffAt (piH) (eu) ∞ (@Prod.fst M ℝ) z := contMDiff_fst.contMDiffAt
  have ht : ContMDiffAt (piH) (tr) ∞ (@Prod.snd M ℝ) z := contMDiff_snd.contMDiffAt
  by_cases hz : z.1 ∈ e.target
  · have ha : ContMDiffAt (piH) (yvP) ∞ (fun w : M × ℝ => e.symm w.1) z :=
      (e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds hz)).comp z hx
    have hb : ContMDiffAt (piH) 𝓘(ℝ,ℝ × ℝ) ∞
        (fun w : M × ℝ => ((e.symm w.1).2,w.2)) z :=
      (contMDiffAt_prod_module_iff _).mpr ⟨ha.snd,ht⟩
    let F := fun w : M × ℝ => ((e.symm w.1).1,collarTime γ (e.symm w.1).2 w.2)
    have hF : ContMDiffAt (piH) (yvP) ∞ F z :=
      ha.fst.prodMk ((collarTime_smooth γ).contMDiff.contMDiffAt.comp z hb)
    have h0 := e.toPartialEquiv.map_target hz
    rw [hs] at h0
    have hp : F z ∈ e.source := by
      rw [hs]
      exact collarTime_gt hg h0 z.2
    apply ((e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hp)).comp z hF).congr_of_eventuallyEq
    filter_upwards [hx.continuousAt (e.open_target.mem_nhds hz)] with w hw
    exact collarHom_mem e γ w.1 hw w.2
  · have hn : z.1 ∉ e '' {q | -3*γ/4 ≤ q.2} := by
      rintro ⟨q,hq,heq⟩
      apply hz
      rw [← heq]
      apply e.toPartialEquiv.map_source
      rw [hs]
      change -3*γ/4 ≤ q.2 at hq
      change -γ < q.2
      linarith
    apply hx.congr_of_eventuallyEq
    filter_upwards [hx.continuousAt (hcl.isOpen_compl.mem_nhds hn)] with w hw
    by_cases hw' : w.1 ∈ e.target
    · have he := e.toPartialEquiv.right_inv hw'
      have hlo : (e.symm w.1).2 ≤ -3*γ/4 := by
        by_contra! hu
        exact hw ⟨_,hu.le,he⟩
      rw [show collarHom e γ w = _ from collarHom_mem e γ w.1 hw' w.2,collarTime_left hg hlo]
      exact he
    exact collarHom_out e γ w.1 hw' w.2

#print axioms collarHom
#print axioms collarHom_mem
#print axioms collarHom_out
#print axioms collarHom_value
#print axioms collarHom_one
#print axioms collarHom_smooth
end Knot036.Tail
end
