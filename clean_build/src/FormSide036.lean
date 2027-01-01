import GlueRaw036
import FormExterior036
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

def side (f : PS → M) (a : NRaw M k) (z : PS) : PSC k :=
  (a (f z)).compContinuousLinearMap
    ((mfderiv (euS) (eu) f z).comp (NormedSpace.fromTangentSpace z).symm.toContinuousLinearMap)

theorem side_at (f : PS → M) (a : NRaw M k) (z : PS) (v : Fin k → PS) :
    side f a z v = a (f z) (fun j => mfderiv (euS) (eu) f z
      ((NormedSpace.fromTangentSpace z).symm (v j))) := rfl

theorem side_germ {f g : PS → M} {z : PS}
    (h : f =ᶠ[𝓝 z] g) (a : NRaw M k) : side f a z = side g a z := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [side_at,side_at,h.mfderiv_eq]
  generalize ht : mfderiv (euS) (eu) g z = T
  have he := h.eq_of_nhds
  generalize g z = q at T he ⊢
  subst q
  rfl

theorem side_comp (f : Plane → M) (g : PS → Plane) (a : NRaw M k)
    (x : PS) (hf : MDifferentiableAt (eu) (eu) f (g x)) (hg : DifferentiableAt ℝ g x) :
    side (f ∘ g) a x = (face f a (g x)).compContinuousLinearMap (fderiv ℝ g x) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [side_at,mfderiv_comp x hf (mdifferentiableAt_iff_differentiableAt.mpr hg),mfderiv_eq_fderiv]
  rfl

theorem side_pull (c : Patch M) (f : PS → M) (a : NRaw M k)
    (x : PS) (hf : ContMDiffAt (euS) (eu) ∞ f x) (hx : f x ∈ c.source) :
    side f a x = (coord c a (c (f x))).compContinuousLinearMap
      (fderiv ℝ (fun y => c (f y)) x) := by
  have ht : (c.symm ∘ (c ∘ f) : PS → M) =ᶠ[𝓝 x] f := by
    filter_upwards [hf.continuousAt (c.open_source.mem_nhds hx)] with y hy
    exact c.toPartialEquiv.left_inv hy
  refine (side_germ ht a).symm.trans ?_
  exact side_comp c.symm (c ∘ f) a x
    (c.symm.mdifferentiableAt (by simp) (c.toPartialEquiv.map_source hx))
    ((contMDiffAt_iff_contDiffAt.mp
      ((c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hx)).comp x hf)).differentiableAt
      (by simp))

theorem side_moving (c : Patch M) (f : PS → M) (a : NRaw M k)
    (U : Set PS) (hu : IsOpen U) (hf : ContMDiffOn (euS) (eu) ∞ f U)
    (h : ContDiffOn ℝ ∞ (coord c a) c.target) :
    ContDiffOn ℝ ∞ (side f a) (U ∩ f ⁻¹' c.source) := by
  let V := U ∩ f ⁻¹' c.source
  have hv : IsOpen V := hf.continuousOn.isOpen_inter_preimage hu c.open_source
  let g : PS → Plane := c ∘ f
  have hg : ContDiffOn ℝ ∞ g V :=
    (c.contMDiffOn.comp (hf.mono inter_subset_left) (fun _ hz => hz.2)).contDiffOn
  have hm : MapsTo g V c.target := fun _ hz => c.toPartialEquiv.map_source hz.2
  apply (contDiffOn_alternatingPullback (h.comp hg hm)
    (hg.fderiv_of_isOpen hv (by simp))).congr
  exact fun z hz => side_pull c f a z (hf.contMDiffAt (hu.mem_nhds hz.1)) hz.2

theorem side_d (a : NForm M k) (f : PS → M) (z : PS)
    (hfoo : ∀ᶠ x in 𝓝 z, ContMDiffAt (euS) (eu) ∞ f x) :
    side f (dForm a).val z = extDeriv (side f a.val) z := by
  have hf := hfoo.self_of_nhds
  let c := mainPatch (f z)
  have hx : f z ∈ c.source := mem_chart_source _ _
  let g : PS → Plane := c ∘ f
  have hg : ContDiffAt ℝ ∞ g z := contMDiffAt_iff_contDiffAt.mp
    ((c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hx)).comp z hf)
  have hd : DifferentiableAt ℝ (coord c a.val) (g z) := ((coord_smooth a c).contDiffAt
    (c.open_target.mem_nhds (c.toPartialEquiv.map_source hx))).differentiableAt (by simp)
  have he : side f a.val =ᶠ[𝓝 z] (fun x => (coord c a.val (g x)).compContinuousLinearMap
      (fderiv ℝ g x)) := by
    filter_upwards [hfoo, hf.continuousAt (c.open_source.mem_nhds hx)] with x hfx hx'
    exact side_pull c f a.val x hfx hx'
  rw [he.extDeriv_eq, extDeriv_pullback hd hg (by simp),side_pull c f _ z hf hx,
    ext_main a (f z) _ (c.toPartialEquiv.map_source hx)]
  rfl


theorem side_smooth (a : NForm M k) (f : PS → M) (hf : ContMDiff (euS) (eu) ∞ f) :
    ContDiff ℝ ∞ (side f a.val) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let c := mainPatch (f z)
  have hh := side_moving c f a.val univ isOpen_univ hf.contMDiffOn (coord_smooth a c)
  exact hh.contDiffAt (inter_mem univ_mem (hf.continuous.continuousAt
    (c.open_source.mem_nhds (mem_chart_source Plane (f z)))))

#print axioms side
#print axioms side_at
#print axioms side_germ
#print axioms side_comp
#print axioms side_pull
#print axioms side_moving
#print axioms side_d
#print axioms side_smooth
end Knot036.Tail
end
